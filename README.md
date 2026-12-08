# Singmaster's Conjecture Fixed-Shift Classification, Diagonal Runge Barrier, Curve Smoothness, and Multiplicity Cap

Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) formalization for `singmaster-multiplicity` (`SingmasterMultiplicity`).

> **Disclosure:** Unrefereed. Generated and checked by AI systems. No human mathematician has yet refereed the proof. General Singmaster's Conjecture (`N(t) = O(1)`) remains open.

## Scope & Compared Results (`55` Compared Theorems)

`Challenge.lean` and `Solution.lean` (`comparator.json`) expose **55 compared theorems**; `Solution.lean` and the audited library contain zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only, while `Challenge.lean` holds the 55 intentional Palomar Comparator `sorry` placeholders against which Palomar Comparator checks `Solution.lean`:

1. **Multiplicity `N(t)`, Exact Small Values, & `(1, 1)` Infinite Family:** Unconditional finiteness of `binomSolutions t`, exact values `N(3003) = 8`, `N(120) = 6`, `N(210) = 6`, fixed-shift polynomial equivalence, Pell hyperbola characterization of `(1, 1)`, and the Lind–Singmaster–Tovey Fibonacci–Pell family yielding infinitely many integers with `N(t) ≥ 6`.
2. **Shift Monotonicity, Smoothness at Infinity, Zero `ℂ`-Lines & Polynomial Parametrizations, & Slope Degree Dichotomy:** Strict monotonicity of the binomial shift ratio on `[d + e - 1, ∞)` for all `d ≥ 0, e ≥ 1, k > 0`, absence of vertical `ℂ`-lines on `C_{d,e}` (`d ≥ 0, e ≥ 1`), and for all positive integers `d, e ≥ 1`: simplicity of all complex roots of `z^(d+e) - (z + 1)^d`, unique positive irrational slope root `θ_{d,e} > 1`, complete absence of sloped `ℂ`-lines and non-constant complex polynomial parametrizations `(m(u), k(u))` on `C_{d,e}`, and `[ℚ(θ_{d,e}) : ℚ] ≤ 2` if and only if `d = e` (with `θ_{g,g} = (1 + √5)/2` and `[ℚ(θ_{d,e}) : ℚ] ≥ 3` for distinct positive integers `d ≠ e`).
3. **Explicit Siegel-Free Diagonal Runge Invariant & `2 ≤ g ≤ 10` Emptiness:** `W_g(m, k) = 2(m^2 - mk - k^2) - (5g - 1)m - 2k`, universal `1/4` fractional gap, explicit all-`g ≥ 2` cutoff (`k < 5 g^3`, `m < 16 g^3`) and finiteness, uniqueness of `(1, 1)` among all quadratic-slope infinite shifts, complete zero-solution emptiness for `2 ≤ g ≤ 10`, and all-`g ≥ 2` degree-jump exclusions of columns `k = 1, 2`.
4. **Affine Smoothness of `X_{k,2}` (`k ≥ 3`), `X_{k,3}` (`k ≥ 4`), Growth Barrier, & Lucas Exclusions:** Rolle critical-point localization in `(j, j + 1)` (`k ≥ 2, 0 ≤ j ≤ k - 2`) and `|P_k(x)| < (k - 1)! / 4` for `k ≥ 3, 0 ≤ j ≤ k - 2, x ∈ (j, j + 1)`, affine smoothness of `X_{k,2}` (`k ≥ 3`) and `X_{k,3}` (`k ≥ 4`) in `𝔸²(ℂ)`, doubly-exponential non-holonomic growth barrier against fixed-column hits of the `(1, 1)` family, and carry-first Lucas exclusions for `2 ≤ i ≤ 10`, `2 ≤ r ≤ 6`.
5. **`ℤ[√3]` Descent to `10^{100}`, `N(t) ≤ 6` Cap, & All-`t` Archimedean Rigidity:** Exact integer tests for columns `2, 3, 4`, `10^{30} < C(104, 52)`, complete `ℤ[√3]` descent proving `(x, z, t) = (21, 10, 210)` unique for left-half `C(x, 2) = C(z, 4)` with `x ≥ 4, z ≥ 8, t ≤ 10^{100}` and excluding left-half `(2, 3, 4)` triples with `x ≥ 4, y ≥ 6, z ≥ 8, t ≤ 10^{100}` (note: Avanesov's 1966/67 complete determination of `C(x, 2) = C(y, 3)`, combined with elementary column-4 checks, already implies the global absence of left-half `(2, 3, 4)` triples without the `10^{100}` cutoff; the formalization here provides a self-contained elementary `ℤ[√3]` descent in Lean 4 for the finite range `t ≤ 10^{100}`), unconditional pure-kernel `N(t) ≤ 6` on `[2, 10^6] \ {3003}`, full `10^{30}` cap (`N(t) ≤ 6` on `[2, 10^{30}] \ {3003}`) parameterized strictly by the atomic `k ≥ 5` box census `HighColCensus10Pow30`, and all-`t` archimedean shift sandwich and superlinear row blow-up inequalities.

## Honest Barriers & Trust Boundary

- Fifty-three of the 55 compared theorems are proved unconditionally inside the Lean 4 kernel; `binomMult_le_six_to_10_pow_30` and `unique_mult_ge_seven_to_10_pow_30` parameterize only the finite `3,014,786`-pair `k ≥ 5` box census `HighColCensus10Pow30` (reported in companion materials as an external zero-float Python computation not included in or independently verifiable from this standalone package).
- Remaining irreducible barriers outside pure-kernel Lean 4 (Siegel 1929 off-diagonal integral finiteness for distinct positive integers `d, e ≥ 1` in Corollary 10(2), Riemann–Hurwitz geometric genus of `X̃_{k,2}` (`k ≥ 3`) / `X̃_{k,3}` (`k ≥ 4`), and `11 ≤ i ≤ 75` Lucas witness primes up to `344,251`) are documented in `BARRIERS.md` and the companion archive at `https://mathdiscoveries.org/results/singmaster-multiplicity`.

## Layout

- `Challenge.lean` / `Solution.lean` / `comparator.json` — Palomar Comparator specification (`15` primary definitions, `55` compared theorems) and solution re-export.
- `SingmasterMultiplicity.lean` — Root library importing `Defs`, `FibonacciAndSlope`, `DiagonalRunge`, `ExclusionsAndCap`, `Hardening`, and `Sanity`.
- `SingmasterMultiplicity/Defs.lean` — Unified specification definitions extracted verbatim from `Challenge.lean` (`15` primary definitions).
- `SingmasterMultiplicity/Sanity.lean` — Affirmative and negative tests for all 14 non-`Prop` public definitions plus canonical non-vacuity witnesses for all 49 binder-bearing compared theorems.
- `SingmasterMultiplicity/Verify.lean` — `#print axioms` audit across the `323` public theorems and lemmas explicitly listed in `Verify.lean`.
- `BARRIERS.md` & `https://mathdiscoveries.org/results/singmaster-multiplicity` — Irreducible barrier disclosures and companion claim ledger.

Companion page: https://mathdiscoveries.org/results/singmaster-multiplicity

## Prior Work and Antecedents

- **D. A. Lind**, *"The quadratic field Q(sqrt(5)) and a certain Diophantine equation"* (The Fibonacci Quarterly 6 (1968), no. 3, 86-93) — Classical (1, 1) Fibonacci-Pell binomial collision family giving infinitely many integers with multiplicity at least 6, independently proved in Lean 4 (infinitely_many_binomMult_ge_six).
- **David Singmaster**, *"Repeated binomial coefficients and Fibonacci numbers"* (The Fibonacci Quarterly 13 (1975), no. 4, 295-298) — Classical proof of infinitely many integers with Pascal's triangle multiplicity at least 6 via the (1, 1) Fibonacci family, independently proved in Lean 4 (infinitely_many_binomMult_ge_six).
- **C. L. Siegel**, *"Über einige Anwendungen diophantischer Approximationen"* (Abh. Preuss. Akad. Wiss. Phys.-Math. Kl. 1929, no. 1, 1-70) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Finiteness of integral points on affine geometrically irreducible curves with at least three places at infinity (Sec. 1, Sec. 2 / Barrier B1).
- **E. T. Avanesov**, *"Solution of a problem on figurate numbers"* (Acta Arithmetica 12 (1966/67), 409-420) — Classical complete determination of all positive-integer solutions to `C(x, 2) = C(y, 3)` (`t ∈ {1, 10, 120, 1540, 7140}`), which combined with elementary column-4 checks already implies the global absence of left-half `(2, 3, 4)` binomial triples without the `10^{100}` cutoff (distinguishing the stronger classical literature result from the self-contained finite-range `ℤ[√3]` descent formalized here in `col2_eq_col4_unique_le_10_pow_100` and `no_col234_triple_up_to_10_pow_100`).

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
