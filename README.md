# Primitive k-full sums in five real quadratic PIDs beyond norm-Euclidean division

This repository holds the paper, the exact verification scripts and a standalone Lean 4.36.0 development. They concern primitive signed sums of three nonzero algebraic integers with sum zero, in the five real quadratic rings of fundamental discriminant

$$D \in \{53, 56, 61, 69, 77\}, \qquad \mathcal{O}_D = \mathbb{Z}\!\left[\frac{t + \sqrt{D}}{2}\right], \quad t = D \bmod 2,$$

whose squarefree radicands are $53, 14, 61, 69, 77$. All five rings have class number one, but none is norm-Euclidean: each exact Euclidean minimum exceeds one. The companion studies [ARR-2026-1WV0KZE3TQ8E2907](https://airr.science/papers/ARR-2026-1WV0KZE3TQ8E2907/), [ARR-2026-0CGM0HQA1S89FVGQ](https://airr.science/papers/ARR-2026-0CGM0HQA1S89FVGQ/) and [ARR-2026-2E48S78BPW8359WY](https://airr.science/papers/ARR-2026-2E48S78BPW8359WY/) cover all sixteen norm-Euclidean real quadratic fields. This study replaces norm division with Minkowski's bound, Bezout reduction and unit balancing.

* Manuscript: [paper/main.pdf](paper/main.pdf) ([LaTeX source](paper/main.tex))
* Statement concordance and verification boundary: [STATEMENT_CONCORDANCE.md](STATEMENT_CONCORDANCE.md)

## Main results

Write $(a, b) = a + b\,\theta$ with $\theta = (t + \sqrt{D})/2$. A triple $(X_1, X_2, X_3)$ of nonzero elements of $\mathcal{O}_D$ with $X_1 + X_2 + X_3 = 0$ and $(X_i) + (X_j) = \mathcal{O}_D$ for $i \ne j$ is $k$-full if every positive prime ideal order $\operatorname{ord}_{\mathfrak{p}}(X_i)$ is at least $k$. Triples are identified modulo permutations and a single common unit. Galois conjugation is not quotiented out. The multiplicative height is $M = \sqrt{M_1 M_2}$, where $M_i = \max_j |\sigma_i(X_j)|$.

* **Unconditional finite classification ($M \le 2^{41}$, $k \ge 5$).** Exactly two classes occur at order five, and neither survives at order six. Conjugation fixes both.

  | D | First entry | Second entry | Third entry | Norms | $M^2$ |
  | :-: | :- | :- | :- | :- | :- |
  | 56 | $(-15, 4)$ | $(-1, 0)$ | $(16, -4)$ | $1, 1, 32$ | $(32, 0)$ |
  | 69 | $(-23, 14)$ | $(-9, -14)$ | $(32, 0)$ | $-3125, -3125, 1024$ | $(3413, 448)$ |

  The class at $D = 56$, in $\mathbb{Q}(\sqrt{14})$, has two unit entries. The class at $D = 69$ has none. No class occurs at $D \in \{53, 61, 77\}$.
* **No all-unit triple (unconditional, all heights).** Triples with three unit entries are excluded at every height in all five rings.
* **Conditional all-height classification.** Assume hypothesis (S). Appendix A derives it line by line from Theorems 2.1 and 3.3 and Lemma 2.2 of the unrefereed external preprint [E]. Then no class exists for any $k \ge 6$ at any height. Among triples with at least two unit entries, only the $D = 56$ class occurs at order five.
* **Open intervals at order five.** Order-five triples with at most one unit entry remain open in the five explicit intervals $2^{41} < M < \exp(\mathcal{H}_D(5))$, even under (S). The outer binary caps are $2^{73}, 2^{72}, 2^{75}, 2^{76}, 2^{77}$ for $D = 53, 56, 61, 69, 77$.
* **Exact Euclidean minima.** In discriminant order the minima are $9/7$, $5/4$, $1611/1525$, $25/23$ and $19/11$. Each is proved in Lean by a rational cover with the action of the fundamental unit (upper bound) and an explicit lower witness.

## Verification boundary

Section 11 of [paper/main.pdf](paper/main.pdf) and [STATEMENT_CONCORDANCE.md](STATEMENT_CONCORDANCE.md) record which parts are proved in the text, which are exact computation outside the kernel, and which are checked by the Lean 4 kernel.

* **Single conditional input.** The all-height results for $k \ge 6$ and the two-unit case at $k = 5$ depend on hypothesis (S) from [E]. The finite classification through $M \le 2^{41}$ and the exclusion of all-unit triples are unconditional.
* **Lean 4.36.0 library (Init only, no Mathlib, no `grind`).** The library proves the five exact Euclidean minima, including the upper covers and the lower witnesses. It proves that every prime ideal above 2 and 3 is principal, using predicates on integer pairs. It also checks the exact rational arithmetic for the analytic constants, the eighteen calibration inequalities, the cap and order implications, the fundamental-unit boxes, the finite exponent sieve, ring identities and explicit catalog witnesses. All 106 audited theorems use at most the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
* **Class number one takes premises.** The class-number implication takes as premises the existence of a small representative in each class and the class of nonzero principal ideals. Minkowski's argument and ideal factorization are proved in the paper.
* **`classified` is formal bookkeeping over two explicit premises.** The premise `spectral` maps the certified numerical inequality below the search cutoff to the height predicate `inside` ($M^2 \le 2^{82}$). The premise `search` maps `inside` and order-five fullness to membership in the catalog. The Lean kernel proves neither premise, so `classified` alone establishes nothing without those mathematical and computational inputs.
* **Computer-assisted search outside the kernel.** The exhaustive search at $M \le 2^{41}$ is a C++20 join with signed 128-bit arithmetic. It scans 31,927,705,083 pairs from 3,489,733 anchors and finds 2,807,294 exact equalities, three primitive hits and two classes. Python independently validates coordinate content, embedding range and norm multiplicities for every anchor, normalizes every primitive hit, and repeats a direct signed join through $2^{10}$.
* **Independent recomputation.** `checks/check_independent_sympy.py` imports no verifier code. It uses SymPy exact rationals and mpmath high-precision arithmetic to recompute the spectral fee, the eighteen calibration gains, all local budgets, the directed endpoints, the cap cells, the unit sieve, the small primes, the lower witnesses and the catalog.
* **Mathematical arguments in the text.** The paper contains the number field arguments, the real and local analysis, the derivation of (S), and the completeness proofs for the enumeration and the sieve.

## Layout

| Path | Contents |
| :- | :- |
| `RealKFull/`, `RealKFull.lean` | Lean 4.36.0 library (Init only, zero `grind`) |
| `Audit.lean`, `verify/axioms.txt` | Axiom report for all 106 theorems and expected output |
| `Report.lean`, `verify/endpoints.txt` | Computed integer endpoints and expected output |
| `verify/verify_zero_float.py` | Exact integer verifier and driver for the C++20 joins |
| `verify/arithmetic.py`, `verify/bounds.py`, `verify/cover.py` | Exact quadratic arithmetic, unit sieve, comparison caps and division covers |
| `verify/join.cpp` | Signed 128-bit pair join |
| `verify/test_verify.py` | pytest suite (59 tests) |
| `verify/results.txt` | Expected output of the full replay at $2^{41}$ |
| `verify/foundations.sha256` | SHA-256 fingerprints of the cited source texts |
| `verify/replay.sh` | Full offline replay, including a byte-identical PDF rebuild |
| `checks/check_independent_sympy.py` | Independent SymPy and mpmath recomputation |
| `checks/check_quotations.py` | Digest check of the Appendix A quotations of [E] |
| `checks/ci_fast_replay.py` | Fast replay used by continuous integration |
| `paper/` | LaTeX source and compiled PDF |

## Reproduce

You need Lean 4.36.0 via `elan` (pinned in `lean-toolchain`), Python 3.12 with `pytest`, `sympy` and `mpmath`, and GNU C++20 (`g++`) with `__int128` support.

```sh
sha256sum --strict --check SHA256SUMS
lake build --wfail
lake env lean Audit.lean | diff -u verify/axioms.txt -
lake env lean Report.lean | diff -u verify/endpoints.txt -
pytest -W error -p no:cacheprovider -q verify
python3 -W error verify/verify_zero_float.py | diff -u verify/results.txt -
python3 -W error checks/check_independent_sympy.py
```

The full join at $2^{41}$ takes a few minutes on multiple cores. Set `JOIN_WORKERS=1` to reduce peak memory. `bash verify/replay.sh` runs the full pipeline in a clean temporary directory. It also rebuilds the PDF with three pdfLaTeX passes; a byte-identical PDF requires TeX Live 2023.

## Continuous integration

GitHub Actions runs on every push and tag. The Lean job:

* verifies `SHA256SUMS`;
* builds the library with `lake build --wfail`;
* rejects forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `partial`, `csimp`, `grind` and `Mathlib`);
* diffs the axiom audit and the endpoint report against `verify/axioms.txt` and `verify/endpoints.txt`;
* confirms that all 106 theorems use only standard axioms.

The Python job:

* runs the zero-float AST audit;
* compiles `verify/join.cpp` with `-Wall -Wextra -Werror -ftrapv`;
* runs the 59 pytest tests and checks the Appendix A quotation digest;
* runs `checks/ci_fast_replay.py`, which reproduces `verify/results.txt`, verifies the Euler columns at $2^{41}$, and runs the real C++20 join for all five fields at $2^{34}$ with full anchor validation;
* runs `checks/check_independent_sympy.py`.

## References

* [E] OpenAI, *Absolute spectral height inequalities on the projective line*, preprint, 14 December 2026, Theorems 2.1 and 3.3 and Lemma 2.2.
* [F] L. Eriksson, *Primitive k-full sums in five real quadratic Euclidean rings*, AIRR.SCIENCE `ARR-2026-1WV0KZE3TQ8E2907`.
* [G] L. Eriksson, *Primitive k-full sums in five further real quadratic Euclidean rings*, AIRR.SCIENCE `ARR-2026-0CGM0HQA1S89FVGQ`.
* [J] L. Eriksson, *Primitive k-full sums in the last six norm-Euclidean real quadratic rings*, AIRR.SCIENCE `ARR-2026-2E48S78BPW8359WY`.
* [H] M. Harper, *Z[sqrt 14] is Euclidean*, Canadian Journal of Mathematics 56 (2004), 55 to 70.
* [L] F. Lemmermeyer, *The Euclidean algorithm in algebraic number fields*, Sections 4 and 12.

## License

The code, Lean sources and verification scripts are released under the [MIT License](LICENSE). Copyright (c) 2026 Lluis Eriksson.
