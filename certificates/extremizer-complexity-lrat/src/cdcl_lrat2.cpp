// Same as cdcl_lrat2.cpp but with configurable restart/phase/db params via flags:
// --luby N (default 100, or 0 for Glucose EMA) --lbd-keep K (default 5) --pos-phase (default -1)
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

struct ClauseMeta {
    uint64_t id;
    uint32_t offset;
    uint32_t size;
    uint32_t lbd;
    bool learned;
    bool deleted;
};

struct Watch {
    uint32_t cidx;
    int blocker;
};

class MaxHeap {
public:
    std::vector<int> heap;
    std::vector<int> pos;
    const std::vector<double>* act = nullptr;

    void init(int nvars, const std::vector<double>* activity_ptr) {
        act = activity_ptr;
        heap.clear();
        pos.assign(nvars + 1, -1);
        for (int v = 1; v <= nvars; ++v) {
            pos[v] = (int)heap.size();
            heap.push_back(v);
        }
        for (int i = (int)heap.size() / 2 - 1; i >= 0; --i) sift_down(i);
    }

    bool empty() const { return heap.empty(); }
    void insert(int v) {
        if (pos[v] >= 0) return;
        pos[v] = (int)heap.size();
        heap.push_back(v);
        sift_up(pos[v]);
    }
    void update(int v) { if (pos[v] >= 0) sift_up(pos[v]); }
    int pop_max() {
        int res = heap[0];
        pos[res] = -1;
        if (heap.size() > 1) {
            int last = heap.back();
            heap[0] = last;
            pos[last] = 0;
            heap.pop_back();
            sift_down(0);
        } else {
            heap.pop_back();
        }
        return res;
    }

private:
    void sift_up(int i) {
        int v = heap[i];
        double av = (*act)[v];
        while (i > 0) {
            int p = (i - 1) >> 1;
            int pv = heap[p];
            if ((*act)[pv] >= av) break;
            heap[i] = pv; pos[pv] = i; i = p;
        }
        heap[i] = v; pos[v] = i;
    }
    void sift_down(int i) {
        int n = (int)heap.size();
        int v = heap[i];
        double av = (*act)[v];
        while (true) {
            int l = (i << 1) + 1;
            if (l >= n) break;
            int r = l + 1;
            int best = l;
            if (r < n && (*act)[heap[r]] > (*act)[heap[l]]) best = r;
            if (av >= (*act)[heap[best]]) break;
            heap[i] = heap[best]; pos[heap[best]] = i; i = best;
        }
        heap[i] = v; pos[v] = i;
    }
};

class FastOut {
public:
    FILE* fp = nullptr;
    std::vector<char> buf;
    size_t pos = 0;
    FastOut() : buf(1 << 20) {}
    ~FastOut() { flush(); }
    void flush() {
        if (fp && pos > 0) { std::fwrite(buf.data(), 1, pos, fp); pos = 0; }
    }
    inline void putc_fast(char c) { if (pos == buf.size()) flush(); buf[pos++] = c; }
    inline void put_int(int64_t x) { if (x < 0) { putc_fast('-'); x = -x; } put_u64((uint64_t)x); }
    inline void put_u64(uint64_t x) {
        if (pos + 32 > buf.size()) flush();
        if (x == 0) { buf[pos++] = '0'; return; }
        char tmp[24]; int k = 0;
        while (x) { tmp[k++] = char('0' + (x % 10)); x /= 10; }
        while (k--) buf[pos++] = tmp[k];
    }
    inline void put_str(const char* s) { while (*s) putc_fast(*s++); }
};

class Solver {
public:
    int nvars = 0;
    uint64_t num_orig = 0;
    uint64_t next_id = 1;
    uint64_t last_emitted_id = 0;

    int luby_mult = 0;   // 0 = Glucose EMA, >0 = luby*mult
    uint32_t lbd_keep = 4;
    int8_t init_phase = -1;
    size_t db_cap = 8000;
    bool bump_core = false;
    bool use_probe = false;

    std::vector<int> lit_pool;
    std::vector<ClauseMeta> clauses;
    std::vector<uint32_t> clause_by_id;
    std::vector<std::vector<Watch>> bin_watches;
    std::vector<std::vector<Watch>> watches;

    std::vector<int8_t> val, saved_phase;
    std::vector<int> level, trail_pos, trail, trail_lim;
    std::vector<uint64_t> reason;
    int qhead = 0;

    std::vector<double> activity;
    double var_inc = 1.0;
    double var_decay = 0.95;
    MaxHeap order_heap;

    std::vector<uint8_t> seen;
    std::vector<uint32_t> hint_stamp, lbd_stamp;
    uint32_t cur_hint_stamp = 0, cur_stamp = 0;

    // Scratch reused across conflicts to eliminate heap allocations!
    std::vector<int> sc_used, sc_min_clear, sc_stack, sc_kept, sc_removed;
    std::vector<std::pair<int, uint64_t>> sc_hint_pairs;

    double fast_lbd = 0.0, slow_lbd = 0.0;
    uint64_t lbd_count = 0;

    FastOut lrat_out;
    bool has_lrat = false;
    bool unsat = false;
    uint64_t conflicts = 0, decisions = 0, propagations = 0, learned_count = 0, deleted_count = 0;

    static inline int var_of(int l) { return l > 0 ? l : -l; }
    static inline int lit_idx(int l) { return (var_of(l) - 1) * 2 + (l < 0 ? 1 : 0); }
    inline int8_t lit_val(int l) const { return l > 0 ? val[l] : (int8_t)(-val[-l]); }
    inline int cur_level() const { return (int)trail_lim.size(); }

    void bump_var(int v) {
        activity[v] += var_inc;
        if (activity[v] > 1e100) {
            for (int i = 1; i <= nvars; ++i) activity[i] *= 1e-100;
            var_inc *= 1e-100;
        }
        order_heap.update(v);
    }
    inline void decay_act() { var_inc /= var_decay; }

    inline void enqueue(int l, uint64_t rcid) {
        int v = var_of(l);
        val[v] = (l > 0) ? 1 : -1;
        saved_phase[v] = val[v];
        level[v] = cur_level();
        trail_pos[v] = (int)trail.size();
        reason[v] = rcid;
        trail.push_back(l);
    }

    void backtrack(int target_lvl) {
        while (cur_level() > target_lvl) {
            int lim = trail_lim.back();
            trail_lim.pop_back();
            while ((int)trail.size() > lim) {
                int l = trail.back();
                trail.pop_back();
                int v = var_of(l);
                val[v] = 0;
                reason[v] = 0;
                order_heap.insert(v);
            }
        }
        qhead = (int)trail.size();
    }

    uint32_t compute_lbd(const std::vector<int>& lits) {
        cur_stamp++;
        uint32_t cnt = 0;
        for (int l : lits) {
            int lv = level[var_of(l)];
            if (lv > 0 && lbd_stamp[lv] != cur_stamp) { lbd_stamp[lv] = cur_stamp; cnt++; }
        }
        return cnt;
    }

    void emit_lrat_add(uint64_t id, const std::vector<int>& lits, const std::vector<uint64_t>& hints) {
        last_emitted_id = id;
        if (!has_lrat) return;
        lrat_out.put_u64(id);
        for (int l : lits) { lrat_out.putc_fast(' '); lrat_out.put_int(l); }
        lrat_out.put_str(" 0");
        for (uint64_t h : hints) { lrat_out.putc_fast(' '); lrat_out.put_u64(h); }
        lrat_out.put_str(" 0\n");
    }

    void emit_lrat_del(const std::vector<uint64_t>& del_ids) {
        if (!has_lrat || del_ids.empty()) return;
        lrat_out.put_u64(last_emitted_id);
        lrat_out.put_str(" d");
        for (uint64_t d : del_ids) { lrat_out.putc_fast(' '); lrat_out.put_u64(d); }
        lrat_out.put_str(" 0\n");
    }

    uint32_t add_clause_to_pool(uint64_t id, const std::vector<int>& lits, uint32_t lbd, bool learned, bool deleted) {
        uint32_t offset = (uint32_t)lit_pool.size();
        lit_pool.insert(lit_pool.end(), lits.begin(), lits.end());
        uint32_t cidx = (uint32_t)clauses.size();
        clauses.push_back(ClauseMeta{id, offset, (uint32_t)lits.size(), lbd, learned, deleted});
        clause_by_id.push_back(cidx);
        return cidx;
    }

    bool load_cnf(const std::string& path) {
        std::ifstream in(path);
        if (!in) return false;
        std::string line;
        bool header = false;
        std::vector<int> cur;
        std::vector<std::vector<int>> raw_clauses;
        uint64_t expected_clauses = 0;
        while (std::getline(in, line)) {
            if (line.empty() || line[0] == 'c') continue;
            if (line[0] == 'p') {
                std::istringstream iss(line);
                std::string p, cnf;
                iss >> p >> cnf >> nvars >> expected_clauses;
                header = true;
                continue;
            }
            std::istringstream iss(line);
            int tok;
            while (iss >> tok) {
                if (tok == 0) { raw_clauses.push_back(std::move(cur)); cur.clear(); }
                else cur.push_back(tok);
            }
        }
        if (!header) return false;
        num_orig = raw_clauses.size();
        next_id = num_orig + 1;
        last_emitted_id = num_orig;

        bin_watches.assign(2 * nvars, {});
        watches.assign(2 * nvars, {});
        val.assign(nvars + 1, 0);
        saved_phase.assign(nvars + 1, init_phase);
        level.assign(nvars + 1, 0);
        trail_pos.assign(nvars + 1, 0);
        reason.assign(nvars + 1, 0);
        activity.assign(nvars + 1, 0.0);
        if (bump_core) {
            for (int v = 1; v <= std::min(nvars, 810); ++v) activity[v] = 1.0;
        }
        seen.assign(nvars + 1, 0);
        hint_stamp.assign(nvars + 1, 0);
        lbd_stamp.assign(nvars + 2, 0);
        order_heap.init(nvars, &activity);

        lit_pool.reserve(num_orig * 4 + 200000);
        clauses.reserve(num_orig + 50000);
        clause_by_id.reserve(num_orig + 50000);

        for (uint64_t i = 0; i < num_orig; ++i) {
            uint64_t cid = i + 1;
            auto lits = std::move(raw_clauses[i]);
            std::sort(lits.begin(), lits.end(), [](int a, int b) {
                if (var_of(a) != var_of(b)) return var_of(a) < var_of(b);
                return a < b;
            });
            lits.erase(std::unique(lits.begin(), lits.end()), lits.end());
            bool taut = false;
            for (size_t k = 1; k < lits.size(); ++k) {
                if (lits[k] == -lits[k - 1]) { taut = true; break; }
            }
            add_clause_to_pool(cid, lits, 0, false, taut);
        }

        for (uint32_t cidx = 0; cidx < num_orig; ++cidx) {
            const ClauseMeta& C = clauses[cidx];
            if (C.deleted) continue;
            if (C.size == 0) {
                emit_lrat_add(next_id++, {}, {C.id}); unsat = true; return true;
            }
            if (C.size == 1) {
                int u = lit_pool[C.offset];
                int8_t uv = lit_val(u);
                if (uv == -1) { prove_level0_conflict(C.id); unsat = true; return true; }
                else if (uv == 0) enqueue(u, C.id);
            } else if (C.size == 2) {
                int l0 = lit_pool[C.offset], l1 = lit_pool[C.offset + 1];
                bin_watches[lit_idx(l0)].push_back(Watch{cidx, l1});
                bin_watches[lit_idx(l1)].push_back(Watch{cidx, l0});
            } else {
                int l0 = lit_pool[C.offset], l1 = lit_pool[C.offset + 1];
                watches[lit_idx(l0)].push_back(Watch{cidx, l1});
                watches[lit_idx(l1)].push_back(Watch{cidx, l0});
            }
        }
        uint64_t confl = propagate();
        if (confl != 0) { prove_level0_conflict(confl); unsat = true; }
        return true;
    }

    uint64_t propagate() {
        uint64_t confl = 0;
        while (qhead < (int)trail.size()) {
            int p = trail[qhead++];
            propagations++;
            int f_idx = lit_idx(-p);
            const auto& bws = bin_watches[f_idx];
            for (const Watch& bw : bws) {
                int other = bw.blocker;
                int8_t ov = lit_val(other);
                if (ov == 1) continue;
                if (ov == -1) {
                    confl = clauses[bw.cidx].id;
                    qhead = (int)trail.size();
                    return confl;
                }
                enqueue(other, clauses[bw.cidx].id);
            }
            auto& ws = watches[f_idx];
            size_t i = 0, j = 0, sz = ws.size();
            while (i < sz) {
                Watch w = ws[i];
                if (lit_val(w.blocker) == 1) { ws[j++] = w; i++; continue; }
                ClauseMeta& C = clauses[w.cidx];
                if (C.deleted) { i++; continue; }
                int* cl = &lit_pool[C.offset];
                if (cl[0] == -p) { cl[0] = cl[1]; cl[1] = -p; }
                int first = cl[0];
                int8_t fv = lit_val(first);
                if (fv == 1) { ws[j++] = Watch{w.cidx, first}; i++; continue; }
                bool found = false;
                uint32_t csz = C.size;
                for (uint32_t k = 2; k < csz; ++k) {
                    if (lit_val(cl[k]) != -1) {
                        cl[1] = cl[k]; cl[k] = -p;
                        watches[lit_idx(cl[1])].push_back(Watch{w.cidx, first});
                        found = true; break;
                    }
                }
                if (found) { i++; continue; }
                ws[j++] = w; i++;
                if (fv == -1) {
                    confl = C.id; qhead = (int)trail.size();
                    while (i < sz) ws[j++] = ws[i++];
                    break;
                } else {
                    enqueue(first, C.id);
                }
            }
            ws.resize(j);
            if (confl != 0) break;
        }
        return confl;
    }

    void prove_level0_conflict(uint64_t confl_id) {
        sc_used.clear();
        const ClauseMeta& cc = clauses[clause_by_id[confl_id - 1]];
        for (uint32_t k = 0; k < cc.size; ++k) {
            int v = var_of(lit_pool[cc.offset + k]);
            if (!seen[v]) { seen[v] = 1; sc_used.push_back(v); }
        }
        std::vector<uint64_t> rev_hints;
        for (int idx = (int)trail.size() - 1; idx >= 0; --idx) {
            int v = var_of(trail[idx]);
            if (seen[v]) {
                seen[v] = 0;
                uint64_t rcid = reason[v];
                rev_hints.push_back(rcid);
                const ClauseMeta& R = clauses[clause_by_id[rcid - 1]];
                for (uint32_t k = 0; k < R.size; ++k) {
                    int lv = var_of(lit_pool[R.offset + k]);
                    if (lv != v && !seen[lv]) { seen[lv] = 1; sc_used.push_back(lv); }
                }
            }
        }
        for (int v : sc_used) seen[v] = 0;
        std::vector<uint64_t> hints(rev_hints.rbegin(), rev_hints.rend());
        hints.push_back(confl_id);
        emit_lrat_add(next_id++, {}, hints);
    }

    bool lit_redundant(int p_lit, uint64_t abstract_levels) {
        sc_stack.clear();
        sc_stack.push_back(var_of(p_lit));
        size_t top_clear = sc_min_clear.size();
        while (!sc_stack.empty()) {
            int v = sc_stack.back(); sc_stack.pop_back();
            uint64_t rcid = reason[v];
            if (rcid == 0) {
                for (size_t i = top_clear; i < sc_min_clear.size(); ++i) seen[sc_min_clear[i]] = 3;
                return false;
            }
            const ClauseMeta& R = clauses[clause_by_id[rcid - 1]];
            for (uint32_t k = 0; k < R.size; ++k) {
                int wv = var_of(lit_pool[R.offset + k]);
                if (wv == v || level[wv] == 0) continue;
                uint8_t st = seen[wv];
                if (st == 1 || st == 2) continue;
                if (st == 3 || reason[wv] == 0 || ((1ULL << (level[wv] & 63)) & abstract_levels) == 0) {
                    for (size_t i = top_clear; i < sc_min_clear.size(); ++i) seen[sc_min_clear[i]] = 3;
                    return false;
                }
                seen[wv] = 2;
                sc_min_clear.push_back(wv);
                sc_stack.push_back(wv);
            }
        }
        return true;
    }

    void analyze(uint64_t confl_id, std::vector<int>& learnt, int& out_btlevel,
                 std::vector<uint64_t>& out_hints) {
        learnt.clear();
        learnt.push_back(0);
        out_hints.clear();
        sc_used.clear();
        sc_hint_pairs.clear();
        cur_hint_stamp++;
        auto add_hint_var = [&](int v, uint64_t rcid) {
            if (hint_stamp[v] != cur_hint_stamp) {
                hint_stamp[v] = cur_hint_stamp;
                sc_hint_pairs.emplace_back(trail_pos[v], rcid);
            }
        };

        int dl = cur_level(), pathC = 0;
        const ClauseMeta& cc = clauses[clause_by_id[confl_id - 1]];
        for (uint32_t k = 0; k < cc.size; ++k) {
            int l = lit_pool[cc.offset + k];
            int v = var_of(l);
            if (!seen[v]) {
                seen[v] = 1; sc_used.push_back(v); bump_var(v);
                if (level[v] == dl) pathC++;
                else if (level[v] > 0) learnt.push_back(l);
            }
        }

        int index = (int)trail.size() - 1;
        while (pathC > 1) {
            while (!seen[var_of(trail[index])]) index--;
            int v = var_of(trail[index--]);
            seen[v] = 0; pathC--;
            uint64_t rcid = reason[v];
            add_hint_var(v, rcid);
            const ClauseMeta& R = clauses[clause_by_id[rcid - 1]];
            for (uint32_t k = 0; k < R.size; ++k) {
                int l = lit_pool[R.offset + k];
                int lv = var_of(l);
                if (lv == v) continue;
                if (!seen[lv]) {
                    seen[lv] = 1; sc_used.push_back(lv); bump_var(lv);
                    if (level[lv] == dl) pathC++;
                    else if (level[lv] > 0) learnt.push_back(l);
                }
            }
        }
        while (!seen[var_of(trail[index])]) index--;
        int uip_tlit = trail[index];
        learnt[0] = -uip_tlit;
        seen[var_of(uip_tlit)] = 0;

        if (learnt.size() > 2) {
            uint64_t abstract_levels = 0;
            for (size_t i = 1; i < learnt.size(); ++i) abstract_levels |= (1ULL << (level[var_of(learnt[i])] & 63));
            sc_min_clear.clear();
            sc_kept.clear(); sc_removed.clear();
            sc_kept.push_back(learnt[0]);
            for (size_t i = 1; i < learnt.size(); ++i) {
                int l = learnt[i], v = var_of(l);
                if (reason[v] != 0 && lit_redundant(l, abstract_levels)) sc_removed.push_back(v);
                else sc_kept.push_back(l);
            }
            for (int v : sc_min_clear) seen[v] = 0;
            for (int v : sc_removed) seen[v] = 0;
            sc_stack.swap(sc_removed);
            while (!sc_stack.empty()) {
                int v = sc_stack.back(); sc_stack.pop_back();
                uint64_t rcid = reason[v];
                if (hint_stamp[v] == cur_hint_stamp) continue;
                add_hint_var(v, rcid);
                const ClauseMeta& R = clauses[clause_by_id[rcid - 1]];
                for (uint32_t k = 0; k < R.size; ++k) {
                    int wv = var_of(lit_pool[R.offset + k]);
                    if (wv == v) continue;
                    if (level[wv] == 0) {
                        if (!seen[wv]) { seen[wv] = 1; sc_used.push_back(wv); }
                    } else if (seen[wv] != 1 && hint_stamp[wv] != cur_hint_stamp) {
                        sc_stack.push_back(wv);
                    }
                }
            }
            learnt.swap(sc_kept);
        }

        int lvl0_end = trail_lim.empty() ? (int)trail.size() : trail_lim[0];
        for (int j = lvl0_end - 1; j >= 0; --j) {
            int v = var_of(trail[j]);
            if (seen[v]) {
                seen[v] = 0;
                uint64_t rcid = reason[v];
                add_hint_var(v, rcid);
                const ClauseMeta& R = clauses[clause_by_id[rcid - 1]];
                for (uint32_t k = 0; k < R.size; ++k) {
                    int lv = var_of(lit_pool[R.offset + k]);
                    if (lv != v && !seen[lv]) { seen[lv] = 1; sc_used.push_back(lv); }
                }
            }
        }
        for (int v : sc_used) seen[v] = 0;

        std::sort(sc_hint_pairs.begin(), sc_hint_pairs.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        out_hints.reserve(sc_hint_pairs.size() + 1);
        for (const auto& hp : sc_hint_pairs) out_hints.push_back(hp.second);
        out_hints.push_back(confl_id);

        if (learnt.size() == 1) out_btlevel = 0;
        else {
            size_t max_i = 1;
            int max_l = level[var_of(learnt[1])];
            for (size_t i = 2; i < learnt.size(); ++i) {
                int lv = level[var_of(learnt[i])];
                if (lv > max_l) { max_l = lv; max_i = i; }
            }
            std::swap(learnt[1], learnt[max_i]);
            out_btlevel = max_l;
        }
    }

    void reduce_db() {
        assert(cur_level() == 0);
        std::vector<uint8_t> locked(clauses.size(), 0);
        for (int l : trail) {
            uint64_t rcid = reason[var_of(l)];
            if (rcid != 0) locked[clause_by_id[rcid - 1]] = 1;
        }
        std::vector<uint32_t> candidates;
        for (uint32_t cidx = (uint32_t)num_orig; cidx < clauses.size(); ++cidx) {
            const ClauseMeta& C = clauses[cidx];
            if (!C.deleted && C.learned && !locked[cidx] && C.size > 2 && C.lbd > lbd_keep) {
                candidates.push_back(cidx);
            }
        }
        if (candidates.empty()) return;
        std::sort(candidates.begin(), candidates.end(), [&](uint32_t a, uint32_t b) {
            if (clauses[a].lbd != clauses[b].lbd) return clauses[a].lbd > clauses[b].lbd;
            return clauses[a].size > clauses[b].size;
        });
        size_t to_del = candidates.size() / 2;
        std::vector<uint64_t> del_ids;
        del_ids.reserve(to_del);
        for (size_t i = 0; i < to_del; ++i) {
            uint32_t cidx = candidates[i];
            clauses[cidx].deleted = true;
            del_ids.push_back(clauses[cidx].id);
            deleted_count++;
        }
        emit_lrat_del(del_ids);
    }

    static uint64_t luby(uint64_t y, uint64_t x) {
        uint64_t size = 1, seq = 0;
        while (size < x + 1) { seq++; size = 2 * size + 1; }
        while (size - 1 != x) { size = (size - 1) >> 1; seq--; x %= size; }
        uint64_t res = 1;
        while (seq--) res *= y;
        return res;
    }

    bool probe_level0() {
        // Exhaustive failed-literal probing at level 0 to fixpoint with exact LRAT unit certificates.
        assert(cur_level() == 0);
        std::vector<int> learnt;
        std::vector<uint64_t> hints;
        uint64_t probed_units = 0;
        bool progress = true;
        while (progress) {
            progress = false;
            for (int v = 1; v <= nvars; ++v) {
                if (val[v] != 0) continue;
                for (int sgn : {1, -1}) {
                    if (val[v] != 0) break;
                    int lit = (sgn > 0) ? v : -v;
                    trail_lim.push_back((int)trail.size());
                    enqueue(lit, 0);
                    uint64_t confl = propagate();
                    if (confl != 0) {
                        int btlevel = 0;
                        analyze(confl, learnt, btlevel, hints);
                        uint64_t new_id = next_id++;
                        emit_lrat_add(new_id, learnt, hints);
                        backtrack(0);
                        uint32_t new_cidx = add_clause_to_pool(new_id, learnt, 0, true, false);
                        learned_count++;
                        probed_units++;
                        progress = true;
                        if (learnt.empty()) {
                            unsat = true;
                            return false;
                        }
                        assert(learnt.size() == 1);
                        int8_t uv = lit_val(learnt[0]);
                        if (uv == -1) {
                            prove_level0_conflict(new_id);
                            unsat = true;
                            return false;
                        } else if (uv == 0) {
                            enqueue(learnt[0], new_id);
                        }
                        uint64_t c0 = propagate();
                        if (c0 != 0) {
                            prove_level0_conflict(c0);
                            unsat = true;
                            return false;
                        }
                    } else {
                        backtrack(0);
                    }
                }
            }
        }
        return true;
    }

    bool solve() {
        if (unsat) return false;
        if (use_probe) {
            if (!probe_level0()) return false;
        }
        uint64_t restart_idx = 0;
        uint64_t conflict_limit = (luby_mult > 0) ? luby(2, 0) * luby_mult : 50;
        uint64_t conflicts_since_restart = 0;
        uint64_t conflicts_since_reduce = 0;
        size_t cur_cap = db_cap;

        std::vector<int> learnt;
        std::vector<uint64_t> hints;
        while (true) {
            uint64_t confl = propagate();
            if (confl != 0) {
                conflicts++; conflicts_since_restart++; conflicts_since_reduce++;
                if (cur_level() == 0) { prove_level0_conflict(confl); return false; }
                int btlevel = 0;
                analyze(confl, learnt, btlevel, hints);
                decay_act();
                uint32_t lbd = compute_lbd(learnt);
                lbd_count++;
                if (lbd_count == 1) fast_lbd = slow_lbd = (double)lbd;
                else {
                    fast_lbd += (lbd - fast_lbd) / 33.0;
                    slow_lbd += (lbd - slow_lbd) / 10000.0;
                }
                uint64_t new_id = next_id++;
                emit_lrat_add(new_id, learnt, hints);
                backtrack(btlevel);
                uint32_t new_cidx = add_clause_to_pool(new_id, learnt, lbd, true, false);
                learned_count++;
                if (learnt.size() == 1) enqueue(learnt[0], new_id);
                else if (learnt.size() == 2) {
                    bin_watches[lit_idx(learnt[0])].push_back(Watch{new_cidx, learnt[1]});
                    bin_watches[lit_idx(learnt[1])].push_back(Watch{new_cidx, learnt[0]});
                    enqueue(learnt[0], new_id);
                } else {
                    watches[lit_idx(learnt[0])].push_back(Watch{new_cidx, learnt[1]});
                    watches[lit_idx(learnt[1])].push_back(Watch{new_cidx, learnt[0]});
                    enqueue(learnt[0], new_id);
                }
            } else {
                bool do_restart = false;
                if (luby_mult > 0) {
                    do_restart = (conflicts_since_restart >= conflict_limit);
                } else {
                    do_restart = (conflicts_since_restart >= 50 && lbd_count >= 100 && fast_lbd * 0.8 > slow_lbd);
                }
                if (do_restart) {
                    backtrack(0);
                    conflicts_since_restart = 0;
                    if (luby_mult > 0) {
                        restart_idx++;
                        conflict_limit = luby(2, restart_idx) * luby_mult;
                    }
                    if (learned_count - deleted_count > cur_cap) {
                        reduce_db();
                        cur_cap = (size_t)(cur_cap * 1.15);
                    }
                    continue;
                }
                int next_v = 0;
                while (!order_heap.empty()) {
                    int v = order_heap.pop_max();
                    if (val[v] == 0) { next_v = v; break; }
                }
                if (next_v == 0) return true;
                decisions++;
                trail_lim.push_back((int)trail.size());
                int dec_lit = (saved_phase[next_v] > 0) ? next_v : -next_v;
                enqueue(dec_lit, 0);
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    std::string cnf_path = argv[1], lrat_path, model_path;
    Solver S;
    for (int i = 2; i < argc; ++i) {
        if (std::strcmp(argv[i], "--lrat") == 0 && i + 1 < argc) lrat_path = argv[++i];
        else if (std::strcmp(argv[i], "--model") == 0 && i + 1 < argc) model_path = argv[++i];
        else if (std::strcmp(argv[i], "--luby") == 0 && i + 1 < argc) S.luby_mult = std::atoi(argv[++i]);
        else if (std::strcmp(argv[i], "--lbd-keep") == 0 && i + 1 < argc) S.lbd_keep = std::atoi(argv[++i]);
        else if (std::strcmp(argv[i], "--pos-phase") == 0) S.init_phase = 1;
        else if (std::strcmp(argv[i], "--db-cap") == 0 && i + 1 < argc) S.db_cap = std::stoul(argv[++i]);
        else if (std::strcmp(argv[i], "--bump-core") == 0) S.bump_core = true;
        else if (std::strcmp(argv[i], "--probe") == 0) S.use_probe = true;
    }
    auto t0 = std::chrono::steady_clock::now();
    if (!lrat_path.empty()) {
        S.lrat_out.fp = std::fopen(lrat_path.c_str(), "w");
        if (!S.lrat_out.fp) return 2;
        S.has_lrat = true;
    }
    if (!S.load_cnf(cnf_path)) return 2;
    bool sat = S.solve();
    if (S.has_lrat) { S.lrat_out.flush(); std::fclose(S.lrat_out.fp); S.lrat_out.fp = nullptr; }
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    if (sat) {
        if (!model_path.empty()) {
            std::ofstream mout(model_path);
            for (int v = 1; v <= S.nvars; ++v) mout << (S.val[v] >= 0 ? v : -v) << (v == S.nvars ? " 0\n" : " ");
        }
        std::cout << "SAT conflicts=" << S.conflicts << " decisions=" << S.decisions << " propagations=" << S.propagations << " time=" << sec << "s\n";
        return 10;
    } else {
        std::cout << "UNSAT conflicts=" << S.conflicts << " decisions=" << S.decisions << " propagations=" << S.propagations << " learned=" << S.learned_count << " deleted=" << S.deleted_count << " time=" << sec << "s\n";
        return 20;
    }
}
