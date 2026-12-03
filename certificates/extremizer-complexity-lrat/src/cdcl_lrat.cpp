// Fast 2-watched-literal CDCL SAT solver with VSIDS, LBD, Luby restarts,
// and exact native LRAT proof output.
// Usage: cdcl_lrat <input.cnf> [--lrat <proof.lrat>] [--model <model.txt>]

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

struct Clause {
    uint64_t id;
    std::vector<int> lits;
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
    const std::vector<double>* act;

    void init(int nvars, const std::vector<double>* activity_ptr) {
        act = activity_ptr;
        heap.clear();
        pos.assign(nvars + 1, -1);
        for (int v = 1; v <= nvars; ++v) {
            pos[v] = (int)heap.size();
            heap.push_back(v);
        }
        for (int i = (int)heap.size() / 2 - 1; i >= 0; --i) {
            sift_down(i);
        }
    }

    bool empty() const { return heap.empty(); }

    bool in_heap(int v) const { return pos[v] >= 0; }

    void insert(int v) {
        if (pos[v] >= 0) return;
        pos[v] = (int)heap.size();
        heap.push_back(v);
        sift_up(pos[v]);
    }

    void update(int v) {
        if (pos[v] >= 0) sift_up(pos[v]);
    }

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
            heap[i] = pv;
            pos[pv] = i;
            i = p;
        }
        heap[i] = v;
        pos[v] = i;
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
            heap[i] = heap[best];
            pos[heap[best]] = i;
            i = best;
        }
        heap[i] = v;
        pos[v] = i;
    }
};

class Solver {
public:
    int nvars = 0;
    uint64_t num_orig = 0;
    uint64_t next_id = 1;
    uint64_t last_emitted_id = 0;

    std::vector<Clause> clauses;
    // Map LRAT clause ID -> index in `clauses`. Since IDs are strictly sequential 1, 2, 3, ...,
    // clause_by_id[id - 1] == cidx!
    std::vector<uint32_t> clause_by_id;

    std::vector<std::vector<Watch>> watches; // indexed by lit_idx(l)
    std::vector<int8_t> val;                 // 0 unassigned, +1 true, -1 false
    std::vector<int8_t> saved_phase;         // +1 or -1
    std::vector<int> level;
    std::vector<int> trail_pos;
    std::vector<uint64_t> reason;            // clause ID (0 for decision)
    std::vector<int> trail;
    std::vector<int> trail_lim;
    int qhead = 0;

    std::vector<double> activity;
    double var_inc = 1.0;
    MaxHeap order_heap;

    std::vector<uint8_t> seen;
    std::vector<uint32_t> lbd_stamp;
    uint32_t cur_stamp = 0;

    FILE* lrat_fp = nullptr;
    bool unsat = false;

    uint64_t conflicts = 0;
    uint64_t decisions = 0;
    uint64_t propagations = 0;
    uint64_t learned_count = 0;
    uint64_t deleted_count = 0;

    static inline int var_of(int l) { return l > 0 ? l : -l; }
    static inline int lit_idx(int l) { return (var_of(l) - 1) * 2 + (l < 0 ? 1 : 0); }

    inline int8_t lit_val(int l) const {
        return l > 0 ? val[l] : (int8_t)(-val[-l]);
    }

    inline int cur_level() const { return (int)trail_lim.size(); }

    void bump_var(int v) {
        activity[v] += var_inc;
        if (activity[v] > 1e100) {
            for (int i = 1; i <= nvars; ++i) activity[i] *= 1e-100;
            var_inc *= 1e-100;
        }
        order_heap.update(v);
    }

    void decay_act() { var_inc *= (1.0 / 0.95); }

    void enqueue(int l, uint64_t rcid) {
        int v = var_of(l);
        assert(val[v] == 0);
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
            if (lv > 0 && lbd_stamp[lv] != cur_stamp) {
                lbd_stamp[lv] = cur_stamp;
                cnt++;
            }
        }
        return cnt;
    }

    void emit_lrat_add(uint64_t id, const std::vector<int>& lits, const std::vector<uint64_t>& hints) {
        last_emitted_id = id;
        if (!lrat_fp) return;
        std::fprintf(lrat_fp, "%llu", (unsigned long long)id);
        for (int l : lits) std::fprintf(lrat_fp, " %d", l);
        std::fprintf(lrat_fp, " 0");
        for (uint64_t h : hints) std::fprintf(lrat_fp, " %llu", (unsigned long long)h);
        std::fprintf(lrat_fp, " 0\n");
    }

    void emit_lrat_del(const std::vector<uint64_t>& del_ids) {
        if (!lrat_fp || del_ids.empty()) return;
        std::fprintf(lrat_fp, "%llu d", (unsigned long long)last_emitted_id);
        for (uint64_t d : del_ids) std::fprintf(lrat_fp, " %llu", (unsigned long long)d);
        std::fprintf(lrat_fp, " 0\n");
    }

    bool load_cnf(const std::string& path) {
        std::ifstream in(path);
        if (!in) {
            std::cerr << "Failed to open CNF: " << path << "\n";
            return false;
        }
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
                if (tok == 0) {
                    raw_clauses.push_back(std::move(cur));
                    cur.clear();
                } else {
                    cur.push_back(tok);
                }
            }
        }
        if (!header) {
            std::cerr << "Missing DIMACS p cnf header\n";
            return false;
        }
        num_orig = raw_clauses.size();
        next_id = num_orig + 1;
        last_emitted_id = num_orig;

        watches.assign(2 * nvars, {});
        val.assign(nvars + 1, 0);
        saved_phase.assign(nvars + 1, -1);
        level.assign(nvars + 1, 0);
        trail_pos.assign(nvars + 1, 0);
        reason.assign(nvars + 1, 0);
        activity.assign(nvars + 1, 0.0);
        seen.assign(nvars + 1, 0);
        lbd_stamp.assign(nvars + 2, 0);
        order_heap.init(nvars, &activity);

        clauses.reserve(num_orig + 10000);
        clause_by_id.reserve(num_orig + 10000);

        for (uint64_t i = 0; i < num_orig; ++i) {
            uint64_t cid = i + 1;
            auto lits = raw_clauses[i];
            std::sort(lits.begin(), lits.end(), [](int a, int b) {
                if (var_of(a) != var_of(b)) return var_of(a) < var_of(b);
                return a < b;
            });
            lits.erase(std::unique(lits.begin(), lits.end()), lits.end());
            bool taut = false;
            for (size_t k = 1; k < lits.size(); ++k) {
                if (lits[k] == -lits[k - 1]) {
                    taut = true;
                    break;
                }
            }
            uint32_t cidx = (uint32_t)clauses.size();
            clauses.push_back(Clause{cid, std::move(lits), 0, false, taut});
            clause_by_id.push_back(cidx);
        }

        // Handle empty and unit original clauses at level 0
        for (uint32_t cidx = 0; cidx < num_orig; ++cidx) {
            Clause& C = clauses[cidx];
            if (C.deleted) continue;
            if (C.lits.empty()) {
                uint64_t empty_id = next_id++;
                emit_lrat_add(empty_id, {}, {C.id});
                unsat = true;
                return true;
            }
            if (C.lits.size() == 1) {
                int u = C.lits[0];
                int8_t uv = lit_val(u);
                if (uv == -1) {
                    prove_level0_conflict(C.id);
                    unsat = true;
                    return true;
                } else if (uv == 0) {
                    enqueue(u, C.id);
                }
            } else {
                watches[lit_idx(C.lits[0])].push_back(Watch{cidx, C.lits[1]});
                watches[lit_idx(C.lits[1])].push_back(Watch{cidx, C.lits[0]});
            }
        }

        uint64_t confl = propagate();
        if (confl != 0) {
            prove_level0_conflict(confl);
            unsat = true;
        }
        return true;
    }

    uint64_t propagate() {
        uint64_t confl = 0;
        while (qhead < (int)trail.size()) {
            int p = trail[qhead++];
            propagations++;
            int f_idx = lit_idx(-p);
            auto& ws = watches[f_idx];
            size_t i = 0, j = 0;
            size_t sz = ws.size();
            while (i < sz) {
                Watch w = ws[i];
                if (lit_val(w.blocker) == 1) {
                    ws[j++] = w;
                    i++;
                    continue;
                }
                Clause& C = clauses[w.cidx];
                if (C.deleted) {
                    i++;
                    continue;
                }
                if (C.lits[0] == -p) {
                    C.lits[0] = C.lits[1];
                    C.lits[1] = -p;
                }
                int first = C.lits[0];
                int8_t fv = lit_val(first);
                if (fv == 1) {
                    ws[j++] = Watch{w.cidx, first};
                    i++;
                    continue;
                }
                bool found = false;
                for (size_t k = 2; k < C.lits.size(); ++k) {
                    if (lit_val(C.lits[k]) != -1) {
                        C.lits[1] = C.lits[k];
                        C.lits[k] = -p;
                        watches[lit_idx(C.lits[1])].push_back(Watch{w.cidx, first});
                        found = true;
                        break;
                    }
                }
                if (found) {
                    i++;
                    continue;
                }
                ws[j++] = w;
                i++;
                if (fv == -1) {
                    confl = C.id;
                    qhead = (int)trail.size();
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
        std::vector<int> used;
        const Clause& confl_cl = clauses[clause_by_id[confl_id - 1]];
        for (int l : confl_cl.lits) {
            int v = var_of(l);
            if (!seen[v]) {
                seen[v] = 1;
                used.push_back(v);
            }
        }
        std::vector<uint64_t> rev_hints;
        for (int idx = (int)trail.size() - 1; idx >= 0; --idx) {
            int v = var_of(trail[idx]);
            if (seen[v]) {
                seen[v] = 0;
                uint64_t rcid = reason[v];
                assert(rcid != 0);
                rev_hints.push_back(rcid);
                const Clause& R = clauses[clause_by_id[rcid - 1]];
                for (int l : R.lits) {
                    int lv = var_of(l);
                    if (lv != v && !seen[lv]) {
                        seen[lv] = 1;
                        used.push_back(lv);
                    }
                }
            }
        }
        for (int v : used) seen[v] = 0;
        std::vector<uint64_t> hints(rev_hints.rbegin(), rev_hints.rend());
        hints.push_back(confl_id);
        uint64_t empty_id = next_id++;
        emit_lrat_add(empty_id, {}, hints);
    }

    void analyze(uint64_t confl_id, std::vector<int>& learnt, int& out_btlevel,
                 std::vector<uint64_t>& out_hints) {
        learnt.clear();
        learnt.push_back(0); // slot for 1-UIP literal
        out_hints.clear();

        int dl = cur_level();
        int pathC = 0;
        bool has_lvl0 = false;
        std::vector<int> used;
        std::vector<std::pair<int, uint64_t>> hint_pairs;

        const Clause& confl_cl = clauses[clause_by_id[confl_id - 1]];
        for (int l : confl_cl.lits) {
            int v = var_of(l);
            if (!seen[v]) {
                seen[v] = 1;
                used.push_back(v);
                bump_var(v);
                if (level[v] == dl) {
                    pathC++;
                } else if (level[v] > 0) {
                    learnt.push_back(l);
                } else {
                    has_lvl0 = true;
                }
            }
        }

        int index = (int)trail.size() - 1;
        while (pathC > 1) {
            while (!seen[var_of(trail[index])]) index--;
            int pos = index;
            int tlit = trail[index--];
            int v = var_of(tlit);
            seen[v] = 0;
            pathC--;
            uint64_t rcid = reason[v];
            assert(rcid != 0);
            hint_pairs.emplace_back(pos, rcid);
            const Clause& R = clauses[clause_by_id[rcid - 1]];
            for (int l : R.lits) {
                int lv = var_of(l);
                if (lv == v) continue;
                if (!seen[lv]) {
                    seen[lv] = 1;
                    used.push_back(lv);
                    bump_var(lv);
                    if (level[lv] == dl) {
                        pathC++;
                    } else if (level[lv] > 0) {
                        learnt.push_back(l);
                    } else {
                        has_lvl0 = true;
                    }
                }
            }
        }

        while (!seen[var_of(trail[index])]) index--;
        int uip_tlit = trail[index];
        learnt[0] = -uip_tlit;
        seen[var_of(uip_tlit)] = 0;

        // Local 1-UIP clause minimization (process in decreasing trail_pos order)
        if (learnt.size() > 2) {
            std::sort(learnt.begin() + 1, learnt.end(), [&](int a, int b) {
                return trail_pos[var_of(a)] > trail_pos[var_of(b)];
            });
            std::vector<int> kept;
            kept.reserve(learnt.size());
            kept.push_back(learnt[0]);
            for (size_t i = 1; i < learnt.size(); ++i) {
                int l = learnt[i];
                int v = var_of(l);
                uint64_t rcid = reason[v];
                bool redundant = (rcid != 0);
                if (redundant) {
                    const Clause& R = clauses[clause_by_id[rcid - 1]];
                    for (int w : R.lits) {
                        int wv = var_of(w);
                        if (wv == v) continue;
                        if (level[wv] > 0 && !seen[wv]) {
                            redundant = false;
                            break;
                        }
                    }
                    if (redundant) {
                        seen[v] = 0;
                        hint_pairs.emplace_back(trail_pos[v], rcid);
                        for (int w : R.lits) {
                            int wv = var_of(w);
                            if (wv != v && level[wv] == 0 && !seen[wv]) {
                                seen[wv] = 1;
                                used.push_back(wv);
                                has_lvl0 = true;
                            }
                        }
                    }
                }
                if (!redundant) kept.push_back(l);
            }
            learnt.swap(kept);
        }

        if (has_lvl0) {
            int lvl0_end = trail_lim.empty() ? (int)trail.size() : trail_lim[0];
            for (int j = lvl0_end - 1; j >= 0; --j) {
                int v = var_of(trail[j]);
                if (seen[v]) {
                    seen[v] = 0;
                    uint64_t rcid = reason[v];
                    assert(rcid != 0);
                    hint_pairs.emplace_back(j, rcid);
                    const Clause& R = clauses[clause_by_id[rcid - 1]];
                    for (int l : R.lits) {
                        int lv = var_of(l);
                        if (lv != v && !seen[lv]) {
                            seen[lv] = 1;
                            used.push_back(lv);
                        }
                    }
                }
            }
        }

        for (int v : used) seen[v] = 0;

        std::sort(hint_pairs.begin(), hint_pairs.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        out_hints.reserve(hint_pairs.size() + 1);
        for (const auto& hp : hint_pairs) out_hints.push_back(hp.second);
        out_hints.push_back(confl_id);

        if (learnt.size() == 1) {
            out_btlevel = 0;
        } else {
            size_t max_i = 1;
            int max_l = level[var_of(learnt[1])];
            for (size_t i = 2; i < learnt.size(); ++i) {
                int lv = level[var_of(learnt[i])];
                if (lv > max_l) {
                    max_l = lv;
                    max_i = i;
                }
            }
            std::swap(learnt[1], learnt[max_i]);
            out_btlevel = max_l;
        }
    }

    void reduce_db() {
        // Must be called at decision level 0!
        assert(cur_level() == 0);
        std::vector<uint8_t> locked(clauses.size(), 0);
        for (int l : trail) {
            uint64_t rcid = reason[var_of(l)];
            if (rcid != 0) locked[clause_by_id[rcid - 1]] = 1;
        }
        std::vector<uint32_t> candidates;
        for (uint32_t cidx = (uint32_t)num_orig; cidx < clauses.size(); ++cidx) {
            const Clause& C = clauses[cidx];
            if (!C.deleted && C.learned && !locked[cidx] && C.lits.size() > 2 && C.lbd > 2) {
                candidates.push_back(cidx);
            }
        }
        if (candidates.empty()) return;
        std::sort(candidates.begin(), candidates.end(), [&](uint32_t a, uint32_t b) {
            if (clauses[a].lbd != clauses[b].lbd) return clauses[a].lbd > clauses[b].lbd;
            return clauses[a].lits.size() > clauses[b].lits.size();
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
        while (size < x + 1) {
            seq++;
            size = 2 * size + 1;
        }
        while (size - 1 != x) {
            size = (size - 1) >> 1;
            seq--;
            x %= size;
        }
        uint64_t res = 1;
        while (seq--) res *= y;
        return res;
    }

    bool solve() {
        if (unsat) return false;

        uint64_t restart_idx = 0;
        uint64_t conflict_limit = luby(2, restart_idx) * 100;
        uint64_t conflicts_since_restart = 0;
        size_t max_learnts = std::max<size_t>(20000, num_orig / 2);

        std::vector<int> learnt;
        std::vector<uint64_t> hints;

        while (true) {
            uint64_t confl = propagate();
            if (confl != 0) {
                conflicts++;
                conflicts_since_restart++;
                if (cur_level() == 0) {
                    prove_level0_conflict(confl);
                    return false;
                }
                int btlevel = 0;
                analyze(confl, learnt, btlevel, hints);
                decay_act();

                uint32_t lbd = compute_lbd(learnt);
                uint64_t new_id = next_id++;
                emit_lrat_add(new_id, learnt, hints);

                backtrack(btlevel);

                uint32_t new_cidx = (uint32_t)clauses.size();
                clauses.push_back(Clause{new_id, learnt, lbd, true, false});
                clause_by_id.push_back(new_cidx);
                learned_count++;

                if (learnt.size() == 1) {
                    enqueue(learnt[0], new_id);
                } else {
                    watches[lit_idx(learnt[0])].push_back(Watch{new_cidx, learnt[1]});
                    watches[lit_idx(learnt[1])].push_back(Watch{new_cidx, learnt[0]});
                    enqueue(learnt[0], new_id);
                }
            } else {
                if (conflicts_since_restart >= conflict_limit) {
                    backtrack(0);
                    if (learned_count - deleted_count > max_learnts) {
                        reduce_db();
                        max_learnts = (size_t)(max_learnts * 1.15);
                    }
                    restart_idx++;
                    conflict_limit = luby(2, restart_idx) * 100;
                    conflicts_since_restart = 0;
                    continue;
                }

                // Pick next branching variable
                int next_v = 0;
                while (!order_heap.empty()) {
                    int v = order_heap.pop_max();
                    if (val[v] == 0) {
                        next_v = v;
                        break;
                    }
                }
                if (next_v == 0) {
                    // SAT!
                    return true;
                }
                decisions++;
                trail_lim.push_back((int)trail.size());
                int dec_lit = (saved_phase[next_v] > 0) ? next_v : -next_v;
                enqueue(dec_lit, 0);
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: cdcl_lrat <input.cnf> [--lrat <proof.lrat>] [--model <model.txt>]\n";
        return 2;
    }
    std::string cnf_path = argv[1];
    std::string lrat_path;
    std::string model_path;
    for (int i = 2; i < argc; ++i) {
        if (std::strcmp(argv[i], "--lrat") == 0 && i + 1 < argc) {
            lrat_path = argv[++i];
        } else if (std::strcmp(argv[i], "--model") == 0 && i + 1 < argc) {
            model_path = argv[++i];
        }
    }

    auto t0 = std::chrono::steady_clock::now();
    Solver S;
    if (!lrat_path.empty()) {
        S.lrat_fp = std::fopen(lrat_path.c_str(), "w");
        if (!S.lrat_fp) {
            std::cerr << "Failed to open LRAT output: " << lrat_path << "\n";
            return 2;
        }
        static char buf[1 << 20];
        std::setvbuf(S.lrat_fp, buf, _IOFBF, sizeof(buf));
    }

    if (!S.load_cnf(cnf_path)) return 2;
    bool sat = S.solve();
    if (S.lrat_fp) {
        std::fclose(S.lrat_fp);
        S.lrat_fp = nullptr;
    }
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();

    if (sat) {
        if (!model_path.empty()) {
            std::ofstream mout(model_path);
            for (int v = 1; v <= S.nvars; ++v) {
                mout << (S.val[v] >= 0 ? v : -v) << (v == S.nvars ? " 0\n" : " ");
            }
        }
        std::cout << "SAT conflicts=" << S.conflicts
                  << " decisions=" << S.decisions
                  << " propagations=" << S.propagations
                  << " time=" << sec << "s\n";
        return 10;
    } else {
        std::cout << "UNSAT conflicts=" << S.conflicts
                  << " decisions=" << S.decisions
                  << " propagations=" << S.propagations
                  << " learned=" << S.learned_count
                  << " deleted=" << S.deleted_count
                  << " time=" << sec << "s\n";
        return 20;
    }
}
