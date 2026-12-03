#!/usr/bin/env python3
"""Independent, exact-arithmetic pure-Python LRAT proof checker.

Verifies an LRAT proof against a DIMACS CNF file with zero solver assumptions:
- Reads original clauses 1..M in exact DIMACS order.
- Verifies every addition line `id lit_1 ... lit_k 0 hint_1 ... hint_m 0`
  by strict Reverse Unit Propagation (RUP) along the explicit hint sequence:
  assuming ~C, every hint clause before the last must become unit (forcing its
  remaining literal true) or falsified, and the final hint must become falsified.
- Processes deletion lines `<id> d del_1 ... del_k 0`.
- Confirms the empty clause (C = []) is derived before exit.
"""
import sys
import time


def parse_dimacs(cnf_path: str):
    num_vars = 0
    num_clauses = 0
    clauses = {}
    cid = 0
    cur = []
    header_seen = False
    with open(cnf_path, "r") as f:
        for raw in f:
            line = raw.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("p "):
                parts = line.split()
                assert parts[1] == "cnf"
                num_vars = int(parts[2])
                num_clauses = int(parts[3])
                header_seen = True
                continue
            for tok in line.split():
                v = int(tok)
                if v == 0:
                    cid += 1
                    # Deduplicate literals preserving order; check tautology
                    seen = set()
                    dedup = []
                    taut = False
                    for l in cur:
                        if -l in seen:
                            taut = True
                        if l not in seen:
                            seen.add(l)
                            dedup.append(l)
                    clauses[cid] = None if taut else dedup
                    cur = []
                else:
                    assert abs(v) <= num_vars, f"Literal {v} exceeds num_vars={num_vars}"
                    cur.append(v)
    assert not cur, "Unterminated clause at EOF"
    assert header_seen and cid == num_clauses, f"Expected {num_clauses} clauses, got {cid}"
    return num_vars, clauses


def verify_lrat(cnf_path: str, lrat_path: str):
    t0 = time.perf_counter()
    num_vars, active = parse_dimacs(cnf_path)
    num_orig = len(active)
    # State array for fast O(|C| + sum|hint|) RUP verification:
    # assign[v] = 0 (unassigned), +1 (v=True), -1 (v=False)
    assign = [0] * (num_vars + 1)
    assigned_vars = []

    def lit_val(lit: int) -> int:
        v = assign[abs(lit)]
        return v if lit > 0 else -v

    def set_lit_true(lit: int):
        v = abs(lit)
        sgn = 1 if lit > 0 else -1
        if assign[v] == 0:
            assign[v] = sgn
            assigned_vars.append(v)
            return True
        return assign[v] == sgn

    def reset_assign():
        for v in assigned_vars:
            assign[v] = 0
        assigned_vars.clear()

    last_id = num_orig
    proved_empty = False
    add_steps = 0
    del_steps = 0
    total_hints = 0

    with open(lrat_path, "r") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.strip()
            if not line or line.startswith("c"):
                continue
            toks = line.split()
            step_id = int(toks[0])
            if len(toks) >= 2 and toks[1] == "d":
                assert step_id >= last_id, f"Line {lineno}: deletion id {step_id} < last_id {last_id}"
                assert toks[-1] == "0", f"Line {lineno}: deletion missing trailing 0"
                for dtok in toks[2:-1]:
                    did = int(dtok)
                    assert did in active, f"Line {lineno}: deleting non-active clause {did}"
                    del active[did]
                del_steps += 1
                continue

            # Clause addition: id <lits> 0 <hints> 0
            assert step_id > last_id, f"Line {lineno}: step_id {step_id} <= last_id {last_id}"
            last_id = step_id
            ints = [int(x) for x in toks[1:]]
            try:
                z1 = ints.index(0)
            except ValueError:
                raise AssertionError(f"Line {lineno}: missing separator 0 after clause literals")
            assert ints[-1] == 0, f"Line {lineno}: missing trailing 0 after hints"
            clause_lits = ints[:z1]
            hints = ints[z1 + 1 : -1]
            assert len(hints) >= 1, f"Line {lineno}: empty hint list for clause {step_id}"

            # Assume negation of clause_lits
            reset_assign()
            seen_lits = set()
            for l in clause_lits:
                assert 1 <= abs(l) <= num_vars, f"Line {lineno}: out-of-range literal {l}"
                assert l not in seen_lits, f"Line {lineno}: duplicate literal {l}"
                assert -l not in seen_lits, f"Line {lineno}: tautological learned clause {step_id}"
                seen_lits.add(l)
                ok = set_lit_true(-l)
                assert ok

            contradiction = False
            for h_idx, hid in enumerate(hints):
                assert hid in active, f"Line {lineno} step {step_id}: hint {hid} is not active"
                hcl = active[hid]
                assert hcl is not None, f"Line {lineno} step {step_id}: hint {hid} is a tautology"
                total_hints += 1
                unassigned = 0
                unit_lit = 0
                satisfied = False
                for l in hcl:
                    lv = lit_val(l)
                    if lv == 1:
                        satisfied = True
                        break
                    elif lv == 0:
                        unassigned += 1
                        unit_lit = l
                        if unassigned > 1:
                            break
                if satisfied:
                    raise AssertionError(
                        f"Line {lineno} step {step_id}: hint {hid} is already satisfied"
                    )
                if unassigned == 0:
                    contradiction = True
                    # Strict LRAT: contradiction must conclude the hint chain
                    assert h_idx == len(hints) - 1, (
                        f"Line {lineno} step {step_id}: early contradiction at hint {h_idx+1}/{len(hints)}"
                    )
                    break
                elif unassigned == 1:
                    ok = set_lit_true(unit_lit)
                    assert ok
                else:
                    raise AssertionError(
                        f"Line {lineno} step {step_id}: hint {hid} is NOT unit ({unassigned} unassigned)"
                    )

            assert contradiction, f"Line {lineno} step {step_id}: hints did not reach contradiction"
            reset_assign()
            active[step_id] = clause_lits
            add_steps += 1
            if len(clause_lits) == 0:
                proved_empty = True
                break

    elapsed = time.perf_counter() - t0
    assert proved_empty, "LRAT proof finished without deriving empty clause!"
    return {
        "num_vars": num_vars,
        "num_orig": num_orig,
        "add_steps": add_steps,
        "del_steps": del_steps,
        "total_hints": total_hints,
        "check_sec": elapsed,
    }


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("Usage: lrat_verify.py <input.cnf> <proof.lrat>", file=sys.stderr)
        sys.exit(2)
    stats = verify_lrat(sys.argv[1], sys.argv[2])
    print(
        f"VERIFIED LRAT: vars={stats['num_vars']} orig_clauses={stats['num_orig']} "
        f"add_steps={stats['add_steps']} del_steps={stats['del_steps']} "
        f"hints={stats['total_hints']} check_sec={stats['check_sec']:.4f}s"
    )
