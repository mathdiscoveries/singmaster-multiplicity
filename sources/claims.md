# Canonical Claim Ledger: `singmaster-multiplicity`

Exact scope of all mathematical results formalized and exposed in `Challenge.lean` / `Solution.lean` / `comparator.json` (`SingmasterMultiplicity`, `55` compared theorems, `323` audited declarations in `Verify.lean`, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) and all irreducible results outside the pure Lean 4 kernel (`BARRIERS.md`).

Source documents synthesized:
- `findings/singmaster-multiplicity/finding.json` & `findings/singmaster-multiplicity/README.md`
- Companion mathematical write-up and zero-float integer verification receipts for fixed-shift classification, explicit diagonal Runge bounds, affine smoothness of `X_{k,2}` and `X_{k,3}`, carry-first Lucas exclusions, `ℤ[√3]` descent, and the `N(t) ≤ 6` cap

Generated and checked by AI systems. No human mathematician has yet refereed the proof. General Singmaster's Conjecture (`N(t) = O(1)`) remains open.

---

## Notation (`Challenge.lean` Primary Definitions)

- `binomSolutions t := {p : ℕ × ℕ | 1 ≤ p.2 ∧ p.2 ≤ p.1 - 1 ∧ p.1.choose p.2 = t}` — unrestricted set of nontrivial interior Pascal's-triangle occurrences `(n, k)` of `t`.
- `binomMult t := (binomSolutions t).ncard` — Singmaster's binomial multiplicity `N(t)`.
- `IsShiftSolution d e m k := 1 ≤ k ∧ d + e ≤ m ∧ (m + k).choose k = (m + k - d).choose (k + e)` — fixed-shift binomial collision predicate (`n = m + k`).
- `shiftPolyZ d e m k` (over `ℤ`) and `shiftPolyC d e m k` (over `ℂ`): `(∏ i ∈ range d, (m + k - i)) * (∏ j ∈ range e, (k + j + 1)) - (∏ r ∈ range (d + e), (m - r))`.
- `pellM j := Nat.fib (2 * j + 1) * Nat.fib (2 * j + 3)` and `pellK j := Nat.fib (2 * j) * Nat.fib (2 * j + 3)` — Lind–Singmaster–Tovey Fibonacci–Pell coordinates.
- `W g m k := 2 * (m^2 - m * k - k^2) - (5 * g - 1) * m - 2 * k` — integer quadratic diagonal Runge invariant on `(g, g)`.
- `numLg g := -(g - 1) * (25 * g + 1)`, `wLo g := numLg g / 12` (Lean Euclidean integer floor `⌊L_g⌋`), `wHi g := wLo g + 1`.
- `fallingPoly R k := ∏ r ∈ range k, (X - C (r : R))` over a commutative ring `R`, and `fallingEvalR k x := ∏ r ∈ range k, (x - (r : ℝ))` over `ℝ`.
- `pell24Pair : ℕ → ℕ × ℕ` — recursive Pell sequence starting at `pell24Pair 0 = (1, 1)` with `pell24Pair (m + 1) = (2u + 3s, u + 2s)` solving `u^2 - 3s^2 = -2`.
- `HighColCensus10Pow30 : Prop` — atomic `external_compute_scale` census predicate asserting that no integer `t ≤ 10^30` with `t ≠ 3003` admits three distinct left-half representations `2 ≤ k₁ < k₂ < k₃`, `5 ≤ k₃`, `2k_i ≤ n_i`, `C(n_i, k_i) = t`.

---

## Pure-Kernel Lean 4 Compared Claims (`55` Theorems in `Challenge.lean`)

### Section 1: Unrestricted Singmaster Multiplicity `N(t)`, Exact Small Values, & `(1, 1)` Infinite Family (`C01`–`C10`)

- **C01 (`binomSolutions_finite`):** For every natural number `t : ℕ`, the unrestricted interior Pascal solution set `binomSolutions t` is unconditionally finite.
- **C02 (`binomMult_3003`):** The exact Singmaster multiplicity of `3003` is `binomMult 3003 = 8`.
- **C03 (`binomMult_120`):** The exact Singmaster multiplicity of `120` is `binomMult 120 = 6`.
- **C04 (`binomMult_210`):** The exact Singmaster multiplicity of `210` is `binomMult 210 = 6`.
- **C05 (`isShiftSolution_iff_shiftPolyZ`):** Exact polynomial equivalence for fixed-shift collisions: for all `d, e, m, k : ℕ`, `IsShiftSolution d e m k` holds if and only if `1 ≤ k`, `d + e ≤ m`, and `shiftPolyZ d e (m : ℤ) (k : ℤ) = 0`.
- **C06 (`shift_1_1_iff_pell`):** Exact Pell hyperbola equivalence for shift `(1, 1)`: for all `m, k : ℕ`, `IsShiftSolution 1 1 m k` holds if and only if `1 ≤ k`, `2 ≤ m`, and `5 * (2 * m - k - 2)^2 - (5 * k + 4)^2 = 4` in `ℤ`.
- **C07 (`pell_isShiftSolution_1_1`):** For every `j : ℕ` with `1 ≤ j`, the Lind–Singmaster–Tovey pair `(pellM j, pellK j)` satisfies `IsShiftSolution 1 1 (pellM j) (pellK j)`.
- **C08 (`shift_1_1_infinite`):** The set `{p : ℕ × ℕ | IsShiftSolution 1 1 p.1 p.2}` of positive-integer solutions to shift `(1, 1)` is infinite.
- **C09 (`six_le_binomMult_pell`):** For every `j : ℕ` with `1 ≤ j`, the Fibonacci–Pell binomial value satisfies `6 ≤ binomMult ((pellM j + pellK j).choose (pellK j))`.
- **C10 (`infinitely_many_binomMult_ge_six`):** The set `{t : ℕ | 6 ≤ binomMult t}` of natural numbers with Singmaster multiplicity at least `6` is infinite (Lind 1968 / Singmaster 1975).

### Section 2: Shift Monotonicity, Smoothness at Infinity, Zero `ℂ`-Lines & Polynomial Parametrizations, & Slope Degree Dichotomy (`C11`–`C23`)

- **C11 (`shiftRatio_strictMono`):** Universal strict monotonicity of the binomial shift ratio (generalized to all `d : ℕ, e ≥ 1`): for all `d, e : ℕ` with `1 ≤ e`, every real `k > 0`, and reals `m₁ < m₂` with `(d + e : ℝ) - 1 ≤ m₁`, the shift ratio `(∏ r ∈ range (d + e), (m - r)) / (∏ i ∈ range d, (m + k - i))` is strictly larger at `m₂` than at `m₁`.
- **C12 (`slope_complex_roots_simple`):** Simplicity of complex slope roots: for all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e`, and every complex root `z : ℂ` of `z^(d + e) = (z + 1)^d`, the derivative satisfies `(d + e : ℂ) * z^(d + e - 1) ≠ (d : ℂ) * (z + 1)^(d - 1)`, so every complex root of `g_{d,e}` is simple.
- **C13 (`exists_unique_gt_one_slope`):** For all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e`, there exists a unique real `θ > 1` satisfying `θ^(d + e) = (θ + 1)^d`.
- **C14 (`exists_unique_pos_slope`):** For all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e`, there exists a unique positive real `θ > 0` satisfying `θ^(d + e) = (θ + 1)^d`.
- **C15 (`slope_no_rational_root_rat`):** For all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e`, and every rational `q : ℚ`, `q^(d + e) ≠ (q + 1)^d`.
- **C16 (`slope_root_irrational`):** For all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e`, every positive real `θ > 0` satisfying `θ^(d + e) = (θ + 1)^d` is irrational (`Irrational θ`).
- **C17 (`shift_curve_no_vertical_line`):** For all `d, e : ℕ` with `1 ≤ e` and every `c : ℂ`, `shiftPolyC d e m c = 0` does not hold for all `m : ℂ` (no vertical complex line lies on `C_{d,e}`).
- **C18 (`shift_curve_no_sloped_line`):** For all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e`, and all `θ, α : ℂ`, `shiftPolyC d e (θ * k + α) k = 0` does not hold for all `k : ℂ` (no sloped complex line lies on `C_{d,e}`).
- **C19 (`shift_curve_no_polynomial_parametrization`):** Corollary 10(1) — absence of non-constant complex polynomial parametrizations: for all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e`, and all complex polynomials `m, k : ℂ[X]` with `m.natDegree ≠ 0 ∨ k.natDegree ≠ 0`, `shiftPolyC d e (eval u m) (eval u k) = 0` does not hold for all `u : ℂ`.
- **C20 (`slope_root_diag_eq_goldenRatio`):** On every diagonal shift `d = e = g ≥ 1` and every positive real `θ > 0` satisfying `θ^(g + g) = (θ + 1)^g`, `θ = (1 + √5) / 2`.
- **C21 (`slope_root_quadratic_iff_diag`):** For all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e` and every positive real `θ > 0` satisfying `θ^(d + e) = (θ + 1)^d`, `[ℚ(θ) : ℚ] ≤ 2` (`Module.finrank ℚ ℚ⟮θ⟯ ≤ 2`) if and only if `d = e`.
- **C22 (`slope_root_quadratic_iff_eq`):** For all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e` and every positive real `θ > 0` satisfying `θ^(d + e) = (θ + 1)^d`, there exist integers `b, c : ℤ` with `θ^2 + b * θ + c = 0` if and only if `d = e`.
- **C23 (`slope_root_three_le_finrank_of_ne`):** For all `d, e : ℕ` with `1 ≤ d`, `1 ≤ e`, `d ≠ e`, and every positive real `θ > 0` satisfying `θ^(d + e) = (θ + 1)^d`, `3 ≤ [ℚ(θ) : ℚ]` (`3 ≤ Module.finrank ℚ ℚ⟮θ⟯`).

### Section 3: Explicit Siegel-Free Diagonal Runge Invariant, Finiteness, & `2 ≤ g ≤ 10` Emptiness (`C24`–`C33`)

- **C24 (`W_one_eq_zero_iff_shift_1_1`):** Exact `g = 1` Pell equivalence: for all `m, k : ℕ` with `1 ≤ k` and `2 ≤ m`, `W 1 (m : ℤ) (k : ℤ) = 0` if and only if `IsShiftSolution 1 1 m k`.
- **C25 (`twelve_mul_wLo_le_and_wHi_gap`):** Universal `1/4` fractional gap: for every `g : ℕ`, `12 * wLo g ≤ numLg g` and `numLg g + 3 ≤ 12 * wHi g`.
- **C26 (`diagonal_runge_no_solution_above_cutoff`):** Siegel-free explicit diagonal Runge cutoff: for all `g, m, k : ℕ` with `2 ≤ g`, if `5 * g^3 ≤ k` or `16 * g^3 ≤ m`, then `¬ IsShiftSolution g g m k`.
- **C27 (`diagonal_runge_finite_all_g`):** Unconditional Siegel-free diagonal finiteness: for every `g : ℕ` with `2 ≤ g`, the solution set `{p : ℕ × ℕ | IsShiftSolution g g p.1 p.2}` is finite.
- **C28 (`diagonal_shift_infinite_iff_eq_one`):** For every `g : ℕ` with `1 ≤ g`, `{p : ℕ × ℕ | IsShiftSolution g g p.1 p.2}` is infinite if and only if `g = 1`.
- **C29 (`unique_quadratic_slope_infinite_shift_root`):** For all `d, e : ℕ` with `1 ≤ d` and `1 ≤ e`, `(d, e)` simultaneously admits a positive real slope root `θ > 0` with `θ^(d + e) = (θ + 1)^d` and `[ℚ(θ) : ℚ] ≤ 2` AND infinitely many positive-integer solutions `IsShiftSolution d e p.1 p.2` if and only if `d = 1 ∧ e = 1`.
- **C30 (`diagonal_shift_empty_2_to_10`):** For all `g, m, k : ℕ` with `2 ≤ g` and `g ≤ 10`, `¬ IsShiftSolution g g m k` (complete zero-solution emptiness on diagonal shifts `2 ≤ g ≤ 10`).
- **C31 (`diagonal_col_empty_of_degree_jump`):** All-`g` degree-jump column exclusion: for all `g, k, m : ℕ` with `1 ≤ k` and `(k + 1) * 2^k - k ≤ g`, `¬ IsShiftSolution g g m k`.
- **C32 (`diagonal_col1_empty_all_g`):** For all `g, m : ℕ` with `2 ≤ g`, `¬ IsShiftSolution g g m 1` (column `k = 1` is empty on every diagonal shift `g ≥ 2`).
- **C33 (`diagonal_col2_empty_all_g`):** For all `g, m : ℕ` with `2 ≤ g`, `¬ IsShiftSolution g g m 2` (column `k = 2` is empty on every diagonal shift `g ≥ 2`).

### Section 4: Curve Smoothness `X_{k,2}`, `X_{k,3}`, Non-Holonomic Growth Barrier, & Lucas Exclusions (`C34`–`C40`)

- **C34 (`complex_crit_fallingPoly_real_interval`):** Rolle localization: for every `k : ℕ` with `2 ≤ k` and every `z : ℂ` with `eval z (derivative (fallingPoly ℂ k)) = 0`, there exist `j : ℕ` with `j + 1 < k` and `ξ : ℝ` with `(j : ℝ) < ξ < (j : ℝ) + 1` such that `z = (ξ : ℂ)`.
- **C35 (`fallingEvalR_abs_lt_of_mem_Ioo`):** Strict Rolle critical-value bound: for all `k, j : ℕ` with `3 ≤ k` and `j + 1 < k`, and every real `x` with `(j : ℝ) < x < (j : ℝ) + 1`, `|fallingEvalR k x| < ((k - 1)! : ℝ) / 4`.
- **C36 (`X_k_2_affine_smooth`):** For every `k : ℕ` with `3 ≤ k` and every `(x, n) ∈ ℂ²` on the affine curve `(2x - 1)^2 * k! = 8 * eval n (fallingPoly ℂ k) + k!`, at least one partial derivative is nonzero (`4 * (2x - 1) * k! ≠ 0 ∨ -8 * eval n (derivative (fallingPoly ℂ k)) ≠ 0`), proving `X_{k,2}` is smooth in `𝔸²(ℂ)`.
- **C37 (`X_k_3_affine_smooth`):** For every `k : ℕ` with `4 ≤ k` and every `(x, n) ∈ ℂ²` on the affine curve `((x - 1)^3 - (x - 1)) * k! = 6 * eval n (fallingPoly ℂ k)`, at least one partial derivative is nonzero (`(3 * (x - 1)^2 - 1) * k! ≠ 0 ∨ -6 * eval n (derivative (fallingPoly ℂ k)) ≠ 0`), proving `X_{k,3}` is smooth in `𝔸²(ℂ)`.
- **C38 (`two_pow_lt_pell_binom`):** For every `j : ℕ` with `1 ≤ j`, `2^(pellK j) < (pellM j + pellK j).choose (pellK j)`.
- **C39 (`no_exp_bounded_col_hit_pell`):** Doubly-exponential non-holonomic barrier: for every fixed column `r : ℕ`, sequence `x : ℕ → ℕ`, and `C, A : ℕ` satisfying `∀ j, x j ≤ C * A^j`, the set `{j : ℕ | 1 ≤ j ∧ (x j).choose r = (pellM j + pellK j).choose (pellK j)}` is finite.
- **C40 (`pell_binom_not_col2_to_col6_le_10`):** Carry-first Lucas in-kernel prefix (`45` pairs): for all `i, r : ℕ` with `2 ≤ i ≤ 10`, `2 ≤ r ≤ 6`, and every `x : ℕ`, `(pellM i + pellK i).choose (pellK i) ≠ x.choose r`.

### Section 5: `ℤ[√3]` Descent to `10^{100}`, `N(t) ≤ 6` Multiplicity Cap, & Archimedean Rigidity (`C41`–`C55`)

- **C41 (`col2_iff_sq`):** Exact integer square test for column `k = 2`: for all `n, t : ℕ` with `2 ≤ n`, `n.choose 2 = t` if and only if `(2 * n - 1)^2 = 8 * t + 1`.
- **C42 (`col3_iff_falling`):** Exact falling-cubic test for column `k = 3`: for all `n, t : ℕ` with `3 ≤ n`, `n.choose 3 = t` if and only if `n * (n - 1) * (n - 2) = 6 * t`.
- **C43 (`col4_iff_double_sq`):** Exact double-square test for column `k = 4`: for all `n, t : ℕ` with `4 ≤ n`, `n.choose 4 = t` if and only if `∃ u : ℕ, u^2 = 24 * t + 1 ∧ (2 * n - 3)^2 = 4 * u + 5`.
- **C44 (`centralBinom_52_gt_10_pow_30`):** Central binomial lower bound `10^30 < Nat.choose 104 52`.
- **C45 (`col_le_51_of_choose_le_10_pow_30`):** For all `n, k : ℕ` with `2 * k ≤ n` and `n.choose k ≤ 10^30`, `k ≤ 51`.
- **C46 (`three_left_cols_of_binomMult_ge_seven`):** Pigeonhole left-half reduction: for every `t : ℕ` with `7 ≤ binomMult t`, there exist `k₁, k₂, k₃, n₁, n₂, n₃ : ℕ` with `2 ≤ k₁ < k₂ < k₃`, `2 * k_i ≤ n_i`, and `n_i.choose k_i = t` for `i = 1, 2, 3`.
- **C47 (`pell24_complete`):** Complete elementary `ℤ[√3]` descent: for all `u, s : ℕ` with `1 ≤ u`, `1 ≤ s`, and `(u : ℤ)^2 - 3 * (s : ℤ)^2 = -2`, there exists `m : ℕ` such that `pell24Pair m = (u, s)`.
- **C48 (`col2_eq_col4_unique_le_10_pow_100`):** For all `x, z, t : ℕ` with `4 ≤ x`, `8 ≤ z`, `x.choose 2 = t`, `z.choose 4 = t`, and `t ≤ 10^100`, we have `x = 21 ∧ z = 10 ∧ t = 210`.
- **C49 (`no_col234_triple_up_to_10_pow_100`):** For all `x, y, z, t : ℕ` with `4 ≤ x`, `6 ≤ y`, `8 ≤ z`, and `t ≤ 10^100`, `¬(x.choose 2 = t ∧ y.choose 3 = t ∧ z.choose 4 = t)`.
- **C50 (`binomMult_le_six_of_le_million`):** Unconditional in-kernel multiplicity cap: for every `t : ℕ` with `2 ≤ t`, `t ≠ 3003`, and `t ≤ 10^6`, `binomMult t ≤ 6`.
- **C51 (`unique_mult_ge_seven_le_million`):** Unconditional in-kernel uniqueness: for every `t : ℕ` with `2 ≤ t` and `t ≤ 10^6`, `7 ≤ binomMult t ↔ t = 3003`.
- **C52 (`binomMult_le_six_to_10_pow_30`):** Full `10^30` multiplicity cap (conditional on `HighColCensus10Pow30`): assuming the atomic external `k ≥ 5` box census `HighColCensus10Pow30`, for every `t : ℕ` with `2 ≤ t`, `t ≠ 3003`, and `t ≤ 10^30`, `binomMult t ≤ 6`.
- **C53 (`unique_mult_ge_seven_to_10_pow_30`):** Full `10^30` uniqueness (conditional on `HighColCensus10Pow30`): assuming the atomic external `k ≥ 5` box census `HighColCensus10Pow30`, for every `t : ℕ` with `2 ≤ t` and `t ≤ 10^30`, `7 ≤ binomMult t ↔ t = 3003`.
- **C54 (`prong3_archimedean_shift_sandwich`):** For all `n₁, k₁, n₂, k₂ : ℕ` with `1 ≤ k₁`, `k₁ < k₂`, `2 * k₂ ≤ n₂`, and `n₁.choose k₁ = n₂.choose k₂`, we have `n₂ < n₁`, `(n₂ - k₂ + 1)^(n₁ - n₂ + (k₂ - k₁)) ≤ n₁^(n₁ - n₂) * k₂^(k₂ - k₁)`, and `(n₂ + 1)^(n₁ - n₂) * (k₁ + 1)^(k₂ - k₁) ≤ (n₁ - k₁)^(n₁ - n₂ + (k₂ - k₁))`.
- **C55 (`prong3_superlinear_row_blowup`):** For all `n₁, k₁, n₂, k₂ : ℕ` with `2 ≤ k₁`, `k₁ < k₂`, `2 * k₂ ≤ n₂`, and `n₁.choose k₁ = n₂.choose k₂`, the cleared-power superlinear row blow-up inequality `((2^k₁ * k₁.factorial : ℕ) : ℤ)^2 * (n₂ : ℤ)^(2 * k₂) < 2^k₂ * (k₂.factorial : ℤ)^2 * (2 * (n₁ : ℤ) - ((k₁ : ℤ) - 1))^(2 * k₁)` holds in `ℤ`.

---

## Claims Outside the Pure Lean 4 Kernel (Irreducible Barriers; see `BARRIERS.md`)

- **B1 (`external_literature_not_in_mathlib` — Off-Diagonal Positive-Shift `d ≠ e` Non-Parametric Integral Finiteness via Siegel's Theorem):** Corollary 10(2) non-parametric integral finiteness `|C_{d,e}(ℤ_{>0})| < ∞` for distinct positive integers `d, e ≥ 1` (`d ≠ e`) (and the associated general `ℚ̄[u, u⁻¹]` curve-morphism barrier), which invoke Siegel's 1929 theorem on integral points on affine curves with `≥ 3` places at infinity plus projective curve normalization and Zariski-closure geometric irreducibility over `ℚ̄` (not in Mathlib `v4.35.0`). The polynomial-parametrization corollary (Corollary 10(1)) is now formalized unconditionally in Lean (`C19`).
- **B2 (`external_literature_not_in_mathlib` — Smooth Projective Normalization & Riemann–Hurwitz Geometric Genus of `X̃_{k,2}`, `X̃_{k,3}`):** Exact geometric genus formulas `g(X̃_{k,2}) = ⌊(k - 1)/2⌋` (`k ≥ 3`) and `g(X̃_{k,3}) = k - 1 - 1_{3 ∣ k}` (`k ≥ 4`), which invoke smooth projective normalization of singular plane curves at infinity and the Riemann–Hurwitz ramification formula (not in Mathlib `v4.35.0`).
- **B3 (`external_compute_scale` — Extended Carry-First Lucas Witness Table for `11 ≤ i ≤ 75`, `2 ≤ r ≤ 6`):** Remaining `325` carry-first Lucas + `𝔽_p[x]`-GCD witness certificates (`median p = 8,747`, `max p = 344,251`, cumulative `∑ p = 8,575,899`, `~1,909×` the in-kernel `2 ≤ i ≤ 10` residue-scan work `∑ p = 4,491`, on `64`-digit `n_{75}` and `~3.18 × 10^{62}`-digit binomials) verified independently in `~13 s` in zero-float Python across `m1_verify.py`, `verify_singmaster.py`, and `blind_verify_singmaster.py` (`m1_receipt.json` internal `receipt_sha256` `94f9617de77ca2a4b7a1ac2e48f944ad295e1735920534931d99bca4e49beadf`), beyond practical pure-kernel `decide` scale without `native_decide`.
- **B4 (`external_compute_scale` — Exhaustive `k ≥ 5` Left-Half Box Census up to `10^{30}` Discharging `HighColCensus10Pow30`):** Exhaustive zero-float scan across all `3,014,786` left-half pairs `(n, k)` with `5 ≤ k ≤ 51`, `2k ≤ n`, and `C(n, k) ≤ 10^{30}` (`~34,259×` the `88`-pair `10^6` kernel census) discharging the atomic predicate `HighColCensus10Pow30` independently in `~11 s` across three zero-float Python verifiers (`m1_verify.py`, `verify_singmaster.py`, `blind_verify_singmaster.py`; `m1_receipt.json` internal `receipt_sha256` `94f9617de77ca2a4b7a1ac2e48f944ad295e1735920534931d99bca4e49beadf`, `blind_receipt.json` internal `receipt_sha256` `15f12a287c43f3f3d4a679dc52234b99834c87599587d923c38009b33abdc3ef`), beyond practical pure-kernel `decide` scale without `native_decide`.

---

## Scope Boundary Summary

Claims `C01`–`C51`, `C54`, and `C55` (`53` of `55` compared theorems) are proved unconditionally inside the pure Lean 4 kernel (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard 3 axioms `{propext, Classical.choice, Quot.sound}`). Claims `C52` and `C53` (`binomMult_le_six_to_10_pow_30` and `unique_mult_ge_seven_to_10_pow_30`) are proved in pure-kernel Lean 4 parameterized strictly by the single atomic `external_compute_scale` predicate `HighColCensus10Pow30` (discharged externally in `B4`). Irreducible outside-Lean barriers `B1`–`B4` are not counted as Lean-verified.
