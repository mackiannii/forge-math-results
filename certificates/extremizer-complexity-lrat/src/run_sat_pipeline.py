#!/usr/bin/env python3
"""Pipeline to generate exact SAT CNF, solve via cdcl_lrat, and verify
every SAT witness by exact Fraction minimal-transversal enumeration
and every UNSAT certificate by independent pure-Python LRAT verification.
"""
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from lrat_verify import verify_lrat
from sat_encoder import (
    decode_family,
    encode_exact_equality,
    encode_exact_equality_branch,
    exact_verify_family,
    valid_q_range,
)

WORK_DIR = os.environ.get("EXTREMIZER_WORK_DIR", os.getcwd())
SOLVER = os.environ.get("CDCL_LRAT_BIN", os.path.join(SRC_DIR, "cdcl_lrat"))


def parse_model(model_path: str):
    model = {}
    with open(model_path, "r") as f:
        for tok in f.read().split():
            v = int(tok)
            if v == 0:
                break
            model[abs(v)] = v > 0
    return model


def format_lists(lists, n_E: int, d: int):
    labels = [str(i) if i < 10 else chr(ord("a") + i - 10) for i in range(n_E)]
    d_labels = [f"c{j}" for j in range(d)]
    out = []
    for L in lists:
        pts = [labels[i] for i in range(n_E) if (L >> i) & 1]
        cols = [d_labels[j] for j in range(d) if (L >> (n_E + j)) & 1]
        out.append("".join(pts) + ("" if not cols else "+" + "".join(cols)))
    return out


def run_case(s: int, d: int, n_E: int, timeout_s: int = 300, work_dir: str = None, solver_bin: str = None):
    out_dir = work_dir or WORK_DIR
    solver = solver_bin or os.environ.get("CDCL_LRAT_BIN", SOLVER)
    os.makedirs(out_dir, exist_ok=True)

    t_enc0 = time.perf_counter()
    cnf, free_var, pet_var, avoid_B, max_free = encode_exact_equality(s, d, n_E)
    cnf_path = os.path.join(out_dir, f"case_{s}_{d}_{n_E}.cnf")
    lrat_path = os.path.join(out_dir, f"case_{s}_{d}_{n_E}.lrat")
    model_path = os.path.join(out_dir, f"case_{s}_{d}_{n_E}.model")
    with open(cnf_path, "w") as f:
        f.write(cnf.to_dimacs())
    t_enc = time.perf_counter() - t_enc0

    t_sol0 = time.perf_counter()
    proc = subprocess.run(
        [solver, cnf_path, "--lrat", lrat_path, "--model", model_path],
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    t_sol = time.perf_counter() - t_sol0
    sol_line = proc.stdout.strip()

    if proc.returncode == 10:
        if os.path.exists(lrat_path):
            os.remove(lrat_path)
        model = parse_model(model_path)
        A0, A1 = decode_family(model, s, d, n_E, free_var, pet_var)
        old_mins, new_mins, W_old, W_new, ratio = exact_verify_family(A0, A1, s, d, n_E)
        target = Fraction(d, s + d - 1)
        assert ratio == target, f"Ratio mismatch: {ratio} != {target}"
        print(
            f"[SAT] ({s},{d},{n_E}) vars={cnf.num_vars} orig_cl={len(cnf.clauses)} "
            f"enc={t_enc:.3f}s solve={t_sol:.3f}s ({sol_line}) | "
            f"|A0|={len(A0)} |A1|={len(A1)} |A|={len(A0)+len(A1)} "
            f"old_mins={len(old_mins)} new_mins={len(new_mins)} "
            f"W_old={W_old} W_new={W_new} ratio={ratio}"
        )
        return ("SAT", A0, A1, old_mins, new_mins, W_old, W_new, ratio)
    elif proc.returncode == 20:
        stats = verify_lrat(cnf_path, lrat_path)
        print(
            f"[UNSAT+LRAT] ({s},{d},{n_E}) vars={cnf.num_vars} orig_cl={len(cnf.clauses)} "
            f"enc={t_enc:.3f}s solve={t_sol:.3f}s ({sol_line}) | "
            f"LRAT VERIFIED: add={stats['add_steps']} del={stats['del_steps']} "
            f"hints={stats['total_hints']} check={stats['check_sec']:.4f}s"
        )
        return ("UNSAT", stats)
    else:
        raise RuntimeError(f"Solver failed rc={proc.returncode}: {proc.stderr} {proc.stdout}")


def run_branched_case(
    s: int,
    d: int,
    n_E: int,
    use_k1: bool = False,
    timeout_s: int = 120,
    work_dir: str = None,
    solver_bin: str = None,
):
    out_dir = work_dir or WORK_DIR
    solver = solver_bin or os.environ.get("CDCL_LRAT_BIN", SOLVER)
    os.makedirs(out_dir, exist_ok=True)

    qs = valid_q_range(s, d, n_E)
    total_add = 0
    total_del = 0
    total_hints = 0
    total_solve = 0.0
    total_check = 0.0
    branch_results = []

    for q in qs:
        k1_list = [None]
        if use_k1:
            min_k1 = max(0, 2 * (s - 2) - (n_E - q))
            max_k1 = s - 2
            k1_list = list(range(min_k1, max_k1 + 1))
        for k1 in k1_list:
            tag = f"{s}_{d}_{n_E}_q{q}" + ("" if k1 is None else f"_k{k1}")
            cnf, free_var, pet_var, avoid_B, max_free = encode_exact_equality_branch(
                s, d, n_E, q, pin_color1=k1
            )
            cnf_path = os.path.join(out_dir, f"case_{tag}.cnf")
            lrat_path = os.path.join(out_dir, f"case_{tag}.lrat")
            model_path = os.path.join(out_dir, f"case_{tag}.model")
            with open(cnf_path, "w") as f:
                f.write(cnf.to_dimacs())

            t_sol0 = time.perf_counter()
            proc = subprocess.run(
                [solver, cnf_path, "--lrat", lrat_path, "--model", model_path],
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
            t_sol = time.perf_counter() - t_sol0
            total_solve += t_sol
            sol_line = proc.stdout.strip()

            if proc.returncode == 10:
                if os.path.exists(lrat_path):
                    os.remove(lrat_path)
                model = parse_model(model_path)
                A0, A1 = decode_family(model, s, d, n_E, free_var, pet_var)
                old_mins, new_mins, W_old, W_new, ratio = exact_verify_family(A0, A1, s, d, n_E)
                target = Fraction(d, s + d - 1)
                assert ratio == target, f"Ratio mismatch: {ratio} != {target}"
                print(
                    f"[SAT branch {tag}] solve={t_sol:.3f}s ({sol_line}) | "
                    f"|A0|={len(A0)} |A1|={len(A1)} |A|={len(A0)+len(A1)} "
                    f"old_mins={len(old_mins)} new_mins={len(new_mins)} ratio={ratio}",
                    flush=True,
                )
                return ("SAT", tag, A0, A1, old_mins, new_mins, W_old, W_new, ratio)
            elif proc.returncode == 20:
                stats = verify_lrat(cnf_path, lrat_path)
                total_add += stats["add_steps"]
                total_del += stats["del_steps"]
                total_hints += stats["total_hints"]
                total_check += stats["check_sec"]
                branch_results.append((tag, sol_line, stats))
                print(
                    f"  [UNSAT+LRAT branch {tag}] solve={t_sol:.3f}s ({sol_line}) | "
                    f"add={stats['add_steps']} del={stats['del_steps']} "
                    f"hints={stats['total_hints']} check={stats['check_sec']:.4f}s",
                    flush=True,
                )
            else:
                raise RuntimeError(f"Solver failed rc={proc.returncode} on {tag}: {proc.stderr}")

    print(
        f"[UNSAT ALL BRANCHES VERIFIED] ({s},{d},{n_E}) branches={len(branch_results)} "
        f"total_solve={total_solve:.3f}s total_add={total_add} total_del={total_del} "
        f"total_hints={total_hints} total_check={total_check:.4f}s",
        flush=True,
    )
    return ("UNSAT", branch_results)


def test_negative_controls(cnf_path: str = None, lrat_path: str = None):
    """Verify planted-failure negative controls on lrat_verify.py."""
    cnf_path = cnf_path or os.path.join(WORK_DIR, "case_3_2_4.cnf")
    lrat_path = lrat_path or os.path.join(WORK_DIR, "case_3_2_4.lrat")
    assert os.path.exists(cnf_path) and os.path.exists(lrat_path), (cnf_path, lrat_path)
    # First confirm the uncorrupted proof passes!
    verify_lrat(cnf_path, lrat_path)
    with open(lrat_path, "r") as f:
        lines = [l for l in f if l.strip()]
    assert len(lines) >= 2

    with tempfile.TemporaryDirectory(prefix="lrat_neg_ctrl_") as tmpdir:
        # Control 1: drop last line (no empty clause derived)
        bad1 = os.path.join(tmpdir, "bad_no_empty.lrat")
        with open(bad1, "w") as f:
            f.writelines(lines[:-1])
        try:
            verify_lrat(cnf_path, bad1)
            raise RuntimeError("Negative control 1 unexpectedly passed!")
        except AssertionError:
            pass

        # Control 2: drop a hint from an addition line
        bad2 = os.path.join(tmpdir, "bad_drop_hint.lrat")
        modified = False
        with open(bad2, "w") as f:
            for l in lines:
                toks = l.split()
                if not modified and toks[1] != "d":
                    z1 = toks.index("0")
                    hints = toks[z1 + 1 : -1]
                    if len(hints) >= 2:
                        f.write(" ".join(toks[: z1 + 1] + hints[1:] + ["0"]) + "\n")
                        modified = True
                        continue
                f.write(l)
        assert modified
        try:
            verify_lrat(cnf_path, bad2)
            raise RuntimeError("Negative control 2 unexpectedly passed!")
        except AssertionError:
            pass

        # Control 3: corrupt a literal in a learned clause
        bad3 = os.path.join(tmpdir, "bad_flip_lit.lrat")
        modified = False
        with open(bad3, "w") as f:
            for l in lines:
                toks = l.split()
                if not modified and toks[1] != "d" and toks[1] != "0":
                    toks[1] = str(-int(toks[1]))
                    f.write(" ".join(toks) + "\n")
                    modified = True
                    continue
                f.write(l)
        assert modified, "Could not locate a non-empty addition line for negative control 3"
        try:
            verify_lrat(cnf_path, bad3)
            raise RuntimeError("Negative control 3 unexpectedly passed!")
        except AssertionError:
            pass

    print("[NEGATIVE CONTROLS PASSED] All 3 planted LRAT corruptions rejected (dropped empty clause, dropped hint, flipped literal).")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--negative-controls":
        test_negative_controls(sys.argv[2], sys.argv[3])
        sys.exit(0)

    # Positive controls
    res222 = run_case(2, 2, 2)
    print("  (2,2,2) lists:", format_lists(res222[1] + res222[2], 2, 2))
    res334 = run_case(3, 3, 4)
    print("  (3,3,4) A_10 lists:", format_lists(res334[1] + res334[2], 4, 3))

    # Small UNSAT controls
    run_case(3, 2, 4)
    test_negative_controls()
    run_case(3, 2, 5)
    run_case(3, 2, 6)
    run_case(4, 4, 6)
    run_case(4, 4, 7)
