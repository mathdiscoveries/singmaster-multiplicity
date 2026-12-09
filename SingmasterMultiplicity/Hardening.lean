/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SingmasterMultiplicity.Defs
public import SingmasterMultiplicity.ExclusionsAndCap

import Mathlib.Tactic

/-!
# Singmaster Multiplicity Hardening & Complete Compared Surface (`Hardening`)

Closes the remaining elementary results for `SingmasterMultiplicity` in pure-kernel Lean 4
(`0 sorry`, `0 native_decide`, standard axioms only) and exposes clean `slopeRoot`-free and
non-vacuous theorem interfaces for `Challenge.lean` / Palomar Comparator:

1. **Simple Complex Slope Roots (`slope_complex_roots_simple`):** Every complex root `z ∈ ℂ` of
   `g_{d,e}(z) = z^(d+e) - (z + 1)^d = 0` (`d, e ≥ 1`) is simple (`g'_{d,e}(z) ≠ 0`), proving
   smoothness and transverse intersection of `C̄_{d,e}` along the line at infinity.
2. **Absence of Complex Lines & Polynomial Parametrizations (`shift_curve_no_vertical_line`,
   `shift_curve_no_sloped_line`, `shift_curve_no_polynomial_parametrization`):** For every
   `d, e ≥ 1`, `C_{d,e}: P_{d,e}(m, k) = 0` contains no vertical or sloped `ℂ`-line and admits no
   non-constant complex polynomial parametrization `(m(u), k(u))`.
3. **Slope Degree Dichotomy & Diagonal Runge Clean Root Interfaces:** Direct universally-quantified
   forms of irrationality, golden-ratio diagonal slope, `[ℚ(θ) : ℚ] ≤ 2 ↔ d = e`, `[ℚ(θ) : ℚ] ≥ 3`
   for `d ≠ e`, uniqueness of `(1, 1)` among quadratic-slope infinite shifts, and non-vacuous
   contrapositive forms of the all-`g ≥ 2` Runge cutoff (`k < 5 * g ^ 3 ∧ m < 16 * g ^ 3`) and
   `(2, 3, 4)` triple exclusion up to `10 ^ 100`.
4. **Doubly-Exponential Growth Barrier (`no_exp_bounded_col_hit_pell`):** For any
   fixed column `r` and any exponentially bounded sequence `x_j ≤ C * A ^ j`,
   `C(x_j, r) = C(pellM j + pellK j, pellK j)` holds for only finitely many `j`.
5. **External Compute-Scale Census Interface (`HighColCensus10Pow30`):** Parameterless
   external compute-scale predicate isolating strictly the finite `3,014,786`-pair `k ≥ 5` box
   census up to `10 ^ 30`, yielding `binomMult_le_six_to_10_pow_30` and
   `unique_mult_ge_seven_to_10_pow_30` (plus the bridge `highColCensus10Pow30_of_sieveCert`).
6. **Superlinear Row Blow-Up Inequality (`prong3_superlinear_row_blowup`):** Cleared-power
   superlinear row blow-up inequality `(III)` for every left-half collision `2 ≤ k₁ < k₂ ≤ n₂ / 2`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SingmasterMultiplicity

open Polynomial

/-! ## 1. Clean `slopeRoot`-Free & Non-Vacuous Theorem Wrappers -/

/-- **Lemma 1.2(2d) (`slope_root_irrational`):** For every `d, e ≥ 1`, the unique positive real
root `θ > 0` of `θ ^ (d + e) = (θ + 1) ^ d` is irrational. -/
theorem slope_root_irrational {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {θ : ℝ}
    (hθ : 0 < θ) (hroot : θ ^ (d + e) = (θ + 1) ^ d) :
    Irrational θ := by
  rw [slopeRoot_unique_pos hd he hθ hroot]
  exact slopeRoot_irrational hd he

/-- **Theorem 1.3(a) (`slope_root_diag_eq_goldenRatio`):** On every diagonal shift `d = e = g ≥ 1`,
the unique positive real slope root equals the golden ratio `(1 + √5) / 2`. -/
theorem slope_root_diag_eq_goldenRatio {g : ℕ} (hg : 1 ≤ g) {θ : ℝ}
    (hθ : 0 < θ) (hroot : θ ^ (g + g) = (θ + 1) ^ g) :
    θ = (1 + Real.sqrt 5) / 2 := by
  rw [slopeRoot_unique_pos hg hg hθ hroot]
  exact slopeRoot_diag_eq_goldenRatio hg

/-- **Theorem 1.3(b) (`slope_root_quadratic_iff_diag`):** For every `d, e ≥ 1` and the positive
real slope root `θ > 0` of `θ ^ (d + e) = (θ + 1) ^ d`, `[ℚ(θ) : ℚ] ≤ 2 ↔ d = e`. -/
theorem slope_root_quadratic_iff_diag {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {θ : ℝ}
    (hθ : 0 < θ) (hroot : θ ^ (d + e) = (θ + 1) ^ d) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℝ)) ≤ 2 ↔ d = e := by
  rw [slopeRoot_unique_pos hd he hθ hroot]
  exact slope_quadratic_iff_diag hd he

/-- **Theorem 1.3(c) (`slope_root_quadratic_iff_eq`):** For every `d, e ≥ 1` and the positive real
slope root `θ > 0` of `θ ^ (d + e) = (θ + 1) ^ d`, `θ` satisfies a monic integer quadratic
polynomial if and only if `d = e`. -/
theorem slope_root_quadratic_iff_eq {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {θ : ℝ}
    (hθ : 0 < θ) (hroot : θ ^ (d + e) = (θ + 1) ^ d) :
    (∃ b c : ℤ, θ ^ 2 + (b : ℝ) * θ + (c : ℝ) = 0) ↔ d = e := by
  rw [slopeRoot_unique_pos hd he hθ hroot]
  exact slope_quadratic_iff_eq hd he

/-- **Theorem 1.3(d) (`slope_root_three_le_finrank_of_ne`):** For every off-diagonal shift
`d ≠ e` (`d, e ≥ 1`) and its positive real slope root `θ > 0`, `[ℚ(θ) : ℚ] ≥ 3`. -/
theorem slope_root_three_le_finrank_of_ne {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hne : d ≠ e)
    {θ : ℝ} (hθ : 0 < θ) (hroot : θ ^ (d + e) = (θ + 1) ^ d) :
    3 ≤ Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℝ)) := by
  rw [slopeRoot_unique_pos hd he hθ hroot]
  exact three_le_finrank_adjoin_slope_of_ne hd he hne

/-- **Theorem 1.4(1d) (`unique_quadratic_slope_infinite_shift_root`):** Across all fixed shifts
`(d, e) ≥ (1, 1)`, `(1, 1)` is unconditionally the unique shift whose positive real asymptotic
slope satisfies `[ℚ(θ) : ℚ] ≤ 2` and which admits infinitely many positive-integer solutions. -/
theorem unique_quadratic_slope_infinite_shift_root {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ((∃ θ : ℝ, 0 < θ ∧ θ ^ (d + e) = (θ + 1) ^ d ∧
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℝ)) ≤ 2) ∧
      { p : ℕ × ℕ | IsShiftSolution d e p.1 p.2 }.Infinite) ↔
    (d = 1 ∧ e = 1) := by
  rw [← unique_quadratic_slope_infinite_shift hd he]
  constructor
  · rintro ⟨⟨θ, hθ, hroot, hfin⟩, hinf⟩
    rw [slopeRoot_unique_pos hd he hθ hroot] at hfin
    exact ⟨hfin, hinf⟩
  · rintro ⟨hfin, hinf⟩
    exact ⟨⟨slopeRoot d e, lt_trans zero_lt_one (slopeRoot_gt_one hd he),
      slopeRoot_spec hd he, hfin⟩, hinf⟩

/-- **Theorem 1.4(1a) (`diagonal_runge_no_solution_above_cutoff`):** Explicit Siegel-free diagonal
Runge cutoff for every `g ≥ 2`: no solution to `IsShiftSolution g g m k` exists with
`k ≥ 5 * g ^ 3` or `m ≥ 16 * g ^ 3`. -/
theorem diagonal_runge_no_solution_above_cutoff {g m k : ℕ} (hg : 2 ≤ g)
    (hge : 5 * g ^ 3 ≤ k ∨ 16 * g ^ 3 ≤ m) :
    ¬ IsShiftSolution g g m k := by
  intro hsol
  obtain ⟨hk, hm⟩ := diagonal_runge_cutoff_all_g hg hsol
  omega

/-- **Lemma 3.1(3) (`no_col234_triple_up_to_10_pow_100`):** No integer `t ≤ 10 ^ 100` admits a
left-half `(2, 3, 4)` binomial triple (`x ≥ 4`, `y ≥ 6`, `z ≥ 8`). -/
theorem no_col234_triple_up_to_10_pow_100 {x y z t : ℕ}
    (hx : 4 ≤ x) (hy : 6 ≤ y) (hz : 8 ≤ z) (ht : t ≤ 10 ^ 100) :
    ¬ (Nat.choose x 2 = t ∧ Nat.choose y 3 = t ∧ Nat.choose z 4 = t) := by
  rintro ⟨hc2, hc3, hc4⟩
  have hgt := no_col234_triple_le_10_pow_100 hx hy hz hc2 hc3 hc4
  omega

/-! ## 3. Lemma 1.2(1) & 1.2(3): Simple Complex Slope Roots & Zero `ℂ`-Lines -/

/-- **Lemma 1.2(1) (`slope_complex_roots_simple`):** For every `d ≥ 1` and `e ≥ 1`, every complex
root `z ∈ ℂ` of `g_{d,e}(z) = z ^ (d + e) - (z + 1) ^ d = 0` is simple (`g'_{d,e}(z) ≠ 0`),
establishing smoothness and transverse intersection of `C̄_{d,e}` along the line at infinity. -/
theorem slope_complex_roots_simple {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {z : ℂ}
    (hz : z ^ (d + e) = (z + 1) ^ d) :
    ((d + e : ℕ) : ℂ) * z ^ (d + e - 1) ≠ (d : ℂ) * (z + 1) ^ (d - 1) := by
  intro hdz
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), zero_add, one_pow] at hz
    exact zero_ne_one hz
  have hz1 : z + 1 ≠ 0 := by
    intro h1
    rw [h1, zero_pow (by omega)] at hz
    exact pow_ne_zero (d + e) hz0 hz
  have hpow_de : z ^ (d + e - 1) * z = z ^ (d + e) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow_d : (z + 1) ^ (d - 1) * (z + 1) = (z + 1) ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hmul : (((d + e : ℕ) : ℂ) * (z + 1) - (d : ℂ) * z) * (z + 1) ^ d = 0 := by
    have hstep : ((d + e : ℕ) : ℂ) * (z ^ (d + e - 1) * z) * (z + 1) =
        (d : ℂ) * ((z + 1) ^ (d - 1) * (z + 1)) * z := by
      linear_combination z * (z + 1) * hdz
    rw [hpow_de, hpow_d, hz] at hstep
    linear_combination hstep
  have hlin : ((d + e : ℕ) : ℂ) * (z + 1) - (d : ℂ) * z = 0 := by
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact absurd h (pow_ne_zero d hz1)
  let q : ℚ := -((d + e : ℕ) : ℚ) / (e : ℚ)
  have heC : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_eq : z = ((q : ℝ) : ℂ) := by
    have hqC : ((q : ℝ) : ℂ) = -((d + e : ℕ) : ℂ) / (e : ℂ) := by
      dsimp [q]
      push_cast
      ring
    rw [hqC, eq_div_iff heC]
    have hez : (e : ℂ) * z = -((d + e : ℕ) : ℂ) := by
      have h1 : ((d : ℂ) + (e : ℂ)) * (z + 1) - (d : ℂ) * z = 0 := by
        simpa [Nat.cast_add] using hlin
      rw [Nat.cast_add]
      linear_combination h1
    linear_combination hez
  rw [hz_eq] at hz
  have hreal : (q : ℝ) ^ (d + e) = ((q : ℝ) + 1) ^ d := by
    apply Complex.ofReal_injective
    push_cast
    exact hz
  exact slope_no_rational_root_all hd he q hreal

lemma poly_eq_zero_of_eval_eq_zero {P : ℂ[X]} (h : ∀ z : ℂ, eval z P = 0) : P = 0 := by
  by_contra hne
  let S : Finset ℂ := (Finset.range (P.natDegree + 1)).image (fun n : ℕ => (n : ℂ))
  have hS_card : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    exact h (n : ℂ)
  have hle : S.card ≤ P.natDegree :=
    le_trans (Finset.card_le_card hS_sub)
      (le_trans (Multiset.toFinset_card_le _) (card_roots' P))
  omega

lemma mul_linear_coeff {Q : ℂ[X]} {n : ℕ} (a b : ℂ)
    (hzero : ∀ m, n < m → Q.coeff m = 0) :
    (∀ m, n + 1 < m → (Q * (C a * X + C b)).coeff m = 0) ∧
    (Q * (C a * X + C b)).coeff (n + 1) = a * Q.coeff n := by
  have hrew : Q * (C a * X + C b) = C a * (Q * X) + C b * Q := by ring
  rw [hrew]
  refine ⟨?_, ?_⟩
  · intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X, hzero m' (by omega),
      hzero (m' + 1) (by omega)]
    ring
  · rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X, hzero (n + 1) (by omega)]
    ring

lemma mul_prod_linear_coeff (Q : ℂ[X]) (d : ℕ) (hQ0 : ∀ m, d < m → Q.coeff m = 0)
    (a : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    (∀ m, d + n < m → (Q * ∏ i ∈ Finset.range n, (C a * X + C (f i))).coeff m = 0) ∧
    (Q * ∏ i ∈ Finset.range n, (C a * X + C (f i))).coeff (d + n) = Q.coeff d * a ^ n := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, Nat.add_zero, pow_zero]
    exact ⟨hQ0, trivial⟩
  | succ k ih =>
    have hstep : Q * ∏ i ∈ Finset.range (k + 1), (C a * X + C (f i)) =
        (Q * ∏ i ∈ Finset.range k, (C a * X + C (f i))) * (C a * X + C (f k)) := by
      rw [Finset.prod_range_succ, mul_assoc]
    rw [hstep]
    obtain ⟨h0, htop⟩ := mul_linear_coeff a (f k) ih.1
    refine ⟨?_, ?_⟩
    · intro m hm
      exact h0 m (by omega)
    · have hidx : d + (k + 1) = (d + k) + 1 := by omega
      rw [hidx, htop, ih.2, pow_succ]
      ring

lemma exists_eq_zero_of_prod_range_eq_zero {f : ℕ → ℂ} {n : ℕ}
    (h : (∏ i ∈ Finset.range n, f i) = 0) :
    ∃ i < n, f i = 0 := by
  induction n with
  | zero =>
    simp at h
  | succ m ih =>
    rw [Finset.prod_range_succ] at h
    rcases mul_eq_zero.mp h with hprod | hlast
    · obtain ⟨i, hi, hfi⟩ := ih hprod
      exact ⟨i, by omega, hfi⟩
    · exact ⟨m, by omega, hlast⟩

lemma prod_range_ne_zero_of_forall {f : ℕ → ℂ} {n : ℕ}
    (h : ∀ i < n, f i ≠ 0) :
    (∏ i ∈ Finset.range n, f i) ≠ 0 := by
  intro h0
  obtain ⟨i, hi, hfi⟩ := exists_eq_zero_of_prod_range_eq_zero h0
  exact h i hi hfi

/-- **Lemma 1.2(3a) (`shift_curve_no_vertical_line`):** For every `d : ℕ` and `e ≥ 1`, the curve
`C_{d,e}: P_{d,e}(m, k) = 0` contains no vertical complex line `k = c`. -/
theorem shift_curve_no_vertical_line {d e : ℕ} (he : 1 ≤ e) (c : ℂ) :
    ¬ ∀ m : ℂ, shiftPolyC d e m c = 0 := by
  intro hall
  let K : ℂ := ∏ j ∈ Finset.range e, (c + (j : ℂ) + 1)
  let A : ℂ[X] := C K * ∏ i ∈ Finset.range d, (C (1 : ℂ) * X + C (c - (i : ℂ)))
  let R : ℂ[X] := 1 * ∏ r ∈ Finset.range (d + e), (C (1 : ℂ) * X + C (-(r : ℂ)))
  let P : ℂ[X] := A - R
  have hPeval : ∀ m : ℂ, eval m P = 0 := by
    intro m
    have hm := hall m
    dsimp [P, A, R, K]
    simp only [eval_sub, eval_mul, eval_C, eval_prod, eval_add, eval_X, one_mul]
    have h1 : (∏ i ∈ Finset.range d, (m + (c - (i : ℂ)))) =
        ∏ i ∈ Finset.range d, (m + c - (i : ℂ)) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    have h2 : (∏ r ∈ Finset.range (d + e), (m + -(r : ℂ))) =
        ∏ r ∈ Finset.range (d + e), (m - (r : ℂ)) :=
      Finset.prod_congr rfl (fun r _ => by ring)
    rw [h1, h2, mul_comm]
    exact hm
  have hP0 : P = 0 := poly_eq_zero_of_eval_eq_zero hPeval
  have hA0 : ∀ m, 0 < m → (C K : ℂ[X]).coeff m = 0 := by
    intro m hm
    rw [coeff_C]
    simp [show m ≠ 0 by omega]
  have h10 : ∀ m, 0 < m → (1 : ℂ[X]).coeff m = 0 := by
    intro m hm
    rw [coeff_one]
    simp [show m ≠ 0 by omega]
  have hA_top := mul_prod_linear_coeff (C K) 0 hA0 1 (fun i => c - (i : ℂ)) d
  have hR_top := mul_prod_linear_coeff (1 : ℂ[X]) 0 h10 1 (fun r => -(r : ℂ)) (d + e)
  have hR_val : R.coeff (d + e) = 1 := by
    have h := hR_top.2
    rw [Nat.zero_add] at h
    dsimp [R]
    rw [h]
    simp
  have hcoeff : P.coeff (d + e) = -1 := by
    dsimp [P]
    rw [coeff_sub, hR_val]
    dsimp [A]
    rw [hA_top.1 (d + e) (by omega)]
    norm_num
  rw [hP0, coeff_zero] at hcoeff
  norm_num at hcoeff

/-- **Lemma 1.2(3b) (`shift_curve_no_sloped_line`):** For every `d ≥ 1, e ≥ 1`, the curve
`C_{d,e}: P_{d,e}(m, k) = 0` contains no sloped complex line `m = θ * k + α`. -/
theorem shift_curve_no_sloped_line {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (θ α : ℂ) :
    ¬ ∀ k : ℂ, shiftPolyC d e (θ * k + α) k = 0 := by
  intro hall
  let A : ℂ[X] := 1 * ∏ i ∈ Finset.range d, (C (θ + 1) * X + C (α - (i : ℂ)))
  let L : ℂ[X] := A * ∏ j ∈ Finset.range e, (C (1 : ℂ) * X + C ((j : ℂ) + 1))
  let R : ℂ[X] := 1 * ∏ r ∈ Finset.range (d + e), (C θ * X + C (α - (r : ℂ)))
  let P : ℂ[X] := L - R
  have hPeval : ∀ k : ℂ, eval k P = 0 := by
    intro k
    have hk := hall k
    dsimp [P, L, A, R]
    simp only [eval_sub, eval_mul, eval_prod, eval_add, eval_C, eval_X, one_mul]
    have h1 : (∏ i ∈ Finset.range d, ((θ + 1) * k + (α - (i : ℂ)))) =
        ∏ i ∈ Finset.range d, (θ * k + α + k - (i : ℂ)) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    have h2 : (∏ j ∈ Finset.range e, (k + ((j : ℂ) + 1))) =
        ∏ j ∈ Finset.range e, (k + (j : ℂ) + 1) :=
      Finset.prod_congr rfl (fun j _ => by ring)
    have h3 : (∏ r ∈ Finset.range (d + e), (θ * k + (α - (r : ℂ)))) =
        ∏ r ∈ Finset.range (d + e), (θ * k + α - (r : ℂ)) :=
      Finset.prod_congr rfl (fun r _ => by ring)
    rw [h1, h2, h3]
    exact hk
  have hP0 : P = 0 := poly_eq_zero_of_eval_eq_zero hPeval
  have h10 : ∀ m, 0 < m → (1 : ℂ[X]).coeff m = 0 := by
    intro m hm
    rw [coeff_one]
    simp [show m ≠ 0 by omega]
  have hA_top := mul_prod_linear_coeff (1 : ℂ[X]) 0 h10 (θ + 1) (fun i => α - (i : ℂ)) d
  have hA0 : ∀ m, d < m → A.coeff m = 0 := fun m hm => hA_top.1 m (by omega)
  have hAd : A.coeff d = (θ + 1) ^ d := by
    have h := hA_top.2
    rw [Nat.zero_add] at h
    dsimp [A]
    rw [h]
    simp
  have hL_top := mul_prod_linear_coeff A d hA0 1 (fun j => (j : ℂ) + 1) e
  have hR_top := mul_prod_linear_coeff (1 : ℂ[X]) 0 h10 θ (fun r => α - (r : ℂ)) (d + e)
  have hR_val : R.coeff (d + e) = θ ^ (d + e) := by
    have h := hR_top.2
    rw [Nat.zero_add] at h
    dsimp [R]
    rw [h]
    simp
  have hθ_slope : θ ^ (d + e) = (θ + 1) ^ d := by
    have hcoeff : P.coeff (d + e) = (θ + 1) ^ d - θ ^ (d + e) := by
      dsimp [P]
      rw [coeff_sub, hR_val]
      dsimp [L]
      rw [hL_top.2, hAd]
      ring
    rw [hP0, coeff_zero] at hcoeff
    linear_combination hcoeff
  have hθ_not_rat : ∀ q : ℚ, θ ≠ ((q : ℝ) : ℂ) := by
    intro q hq
    rw [hq] at hθ_slope
    have hreal : (q : ℝ) ^ (d + e) = ((q : ℝ) + 1) ^ d := by
      apply Complex.ofReal_injective
      push_cast
      exact hθ_slope
    exact slope_no_rational_root_all hd he q hreal
  have hθ0 : θ ≠ 0 := by
    intro h0
    exact hθ_not_rat 0 (by simpa using h0)
  have hθ1 : θ + 1 ≠ 0 := by
    intro h1
    have hzm1 : θ = (((-1 : ℚ) : ℝ) : ℂ) := by
      push_cast
      linear_combination h1
    exact hθ_not_rat (-1) hzm1
  -- Evaluate at k = -1: factor j = 0 kills LHS, giving α = θ + r₀
  have hm1 := hall (-1)
  have hlhs_m1 : (∏ j ∈ Finset.range e, ((-1 : ℂ) + (j : ℂ) + 1)) = 0 :=
    Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp)
  have hrhs_m1 : (∏ r ∈ Finset.range (d + e), (θ * (-1) + α - (r : ℂ))) = 0 := by
    dsimp [shiftPolyC] at hm1
    rw [hlhs_m1, mul_zero, zero_sub, neg_eq_zero] at hm1
    exact hm1
  obtain ⟨r₀, _, hr₀_eq⟩ := exists_eq_zero_of_prod_range_eq_zero hrhs_m1
  have hα₀ : α = θ + (r₀ : ℂ) := by linear_combination hr₀_eq
  -- Evaluate at k = -α / (θ + 1): factor i = 0 kills LHS, giving α = r₁ * (θ + 1)
  have hk_val : θ * (-α / (θ + 1)) + α + (-α / (θ + 1)) = 0 := by
    field_simp
    ring
  have hm_val : θ * (-α / (θ + 1)) + α = α / (θ + 1) := by
    field_simp
    ring
  have hka := hall (-α / (θ + 1))
  have hlhs_ka : (∏ i ∈ Finset.range d, (θ * (-α / (θ + 1)) + α + (-α / (θ + 1)) - (i : ℂ))) = 0 :=
    Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp [hk_val])
  have hrhs_ka : (∏ r ∈ Finset.range (d + e), (α / (θ + 1) - (r : ℂ))) = 0 := by
    dsimp [shiftPolyC] at hka
    rw [hlhs_ka, zero_mul, zero_sub, neg_eq_zero] at hka
    simpa [hm_val] using hka
  obtain ⟨r₁, _, hr₁_eq⟩ := exists_eq_zero_of_prod_range_eq_zero hrhs_ka
  have hα₁ : α = (r₁ : ℂ) * (θ + 1) := by
    have hdiv : α / (θ + 1) = (r₁ : ℂ) := by linear_combination hr₁_eq
    exact (div_eq_iff hθ1).mp hdiv
  -- Equating α = θ + r₀ = r₁ * (θ + 1) with θ ∉ ℚ forces r₁ = 1 and r₀ = 1
  have hr₁_eq_one : r₁ = 1 := by
    by_contra hne1
    let q : ℚ := ((r₀ : ℚ) - (r₁ : ℚ)) / ((r₁ : ℚ) - 1)
    have hdenC : ((r₁ : ℂ) - 1) ≠ 0 := by
      intro h0
      have hcast : (r₁ : ℂ) = (1 : ℕ) := by
        push_cast
        linear_combination h0
      exact hne1 (Nat.cast_injective hcast)
    have hθ_q : θ = ((q : ℝ) : ℂ) := by
      have hqC : ((q : ℝ) : ℂ) = ((r₀ : ℂ) - (r₁ : ℂ)) / ((r₁ : ℂ) - 1) := by
        dsimp [q]
        push_cast
        ring
      rw [hqC, eq_div_iff hdenC]
      linear_combination hα₀ - hα₁
    exact hθ_not_rat q hθ_q
  have hα_eq : α = θ + 1 := by
    rw [hr₁_eq_one] at hα₁
    simpa using hα₁
  -- Differentiate P = L - R at k = -1: (X + 1)^2 | L while (X + 1) divides R to multiplicity 1
  have hderivP : eval (-1 : ℂ) (derivative P) = 0 := by
    rw [hP0, derivative_zero, eval_zero]
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have hA_fac : A = (X + 1) * (C (θ + 1) * ∏ i ∈ Finset.range d',
      (C (θ + 1) * X + C (α - ((i + 1 : ℕ) : ℂ)))) := by
    dsimp [A]
    rw [hd', Finset.prod_range_succ', one_mul]
    have h0 : C (θ + 1) * X + C (α - ((0 : ℕ) : ℂ)) = (X + 1) * C (θ + 1) := by
      rw [hα_eq]
      simp only [Nat.cast_zero, sub_zero]
      ring
    rw [h0]
    ring
  have hB_fac : (∏ j ∈ Finset.range e, (C (1 : ℂ) * X + C ((j : ℂ) + 1))) =
      (X + 1) * ∏ j ∈ Finset.range e', (C (1 : ℂ) * X + C (((j + 1 : ℕ) : ℂ) + 1)) := by
    rw [he', Finset.prod_range_succ']
    have h0 : C (1 : ℂ) * X + C (((0 : ℕ) : ℂ) + 1) = X + 1 := by
      simp
    rw [h0]
    ring
  have hL_deriv : eval (-1 : ℂ) (derivative L) = 0 := by
    have hL_sq : L = (X + 1) * ((X + 1) *
        ((C (θ + 1) * ∏ i ∈ Finset.range d', (C (θ + 1) * X + C (α - ((i + 1 : ℕ) : ℂ)))) *
          ∏ j ∈ Finset.range e', (C (1 : ℂ) * X + C (((j + 1 : ℕ) : ℂ) + 1)))) := by
      dsimp [L]
      rw [hA_fac, hB_fac]
      ring
    rw [hL_sq, derivative_mul]
    simp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d + e = m + 2 := ⟨d + e - 2, by omega⟩
  let Rrest : ℂ[X] := (C θ * X + C (θ + 1)) * C θ *
    ∏ s ∈ Finset.range m, (C θ * X + C (θ + 1 - ((s + 2 : ℕ) : ℂ)))
  have hR_fac : R = (X + 1) * Rrest := by
    dsimp [R, Rrest]
    rw [hm, one_mul, Finset.prod_range_succ', Finset.prod_range_succ']
    have h0 : C θ * X + C (α - ((0 : ℕ) : ℂ)) = C θ * X + C (θ + 1) := by
      rw [hα_eq]; simp
    have h1 : C θ * X + C (α - (((0 + 1 : ℕ) : ℂ))) = (X + 1) * C θ := by
      rw [hα_eq, show θ + 1 - ((0 + 1 : ℕ) : ℂ) = θ by push_cast; ring]
      ring
    have h2 : (∏ x ∈ Finset.range m, (C θ * X + C (α - (((x + 1 + 1 : ℕ) : ℂ))))) =
        ∏ s ∈ Finset.range m, (C θ * X + C (θ + 1 - ((s + 2 : ℕ) : ℂ))) :=
      Finset.prod_congr rfl (fun s _ => by rw [hα_eq])
    rw [h0, h1, h2]
    ring
  have hR_deriv : eval (-1 : ℂ) (derivative R) = eval (-1 : ℂ) Rrest := by
    rw [hR_fac, derivative_mul]
    simp
  have hRrest_ne : eval (-1 : ℂ) Rrest ≠ 0 := by
    dsimp [Rrest]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_prod]
    have hf0 : θ * (-1) + (θ + 1) = 1 := by ring
    rw [hf0, one_mul]
    refine mul_ne_zero hθ0 ?_
    refine prod_range_ne_zero_of_forall (fun s _ => ?_)
    have hterm : θ * (-1) + (θ + 1 - ((s + 2 : ℕ) : ℂ)) = -(((s + 1 : ℕ) : ℂ)) := by
      push_cast
      ring
    rw [hterm]
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hsub : eval (-1 : ℂ) (derivative P) =
      eval (-1 : ℂ) (derivative L) - eval (-1 : ℂ) (derivative R) := by
    dsimp [P]
    rw [derivative_sub, eval_sub]
  rw [hderivP, hL_deriv, hR_deriv, zero_sub] at hsub
  exact hRrest_ne (neg_eq_zero.mp hsub.symm)

lemma coeff_mul_top {p q : ℂ[X]} {a b : ℕ}
    (hp : ∀ i, a < i → p.coeff i = 0)
    (hq : ∀ j, b < j → q.coeff j = 0) :
    (∀ s, a + b < s → (p * q).coeff s = 0) ∧
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  constructor
  · intro s hs
    rw [coeff_mul]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hsum : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
    rcases lt_or_ge a x.1 with hlt | hle
    · rw [hp x.1 hlt, zero_mul]
    · rw [hq x.2 (by omega), mul_zero]
  · rw [coeff_mul]
    refine Finset.sum_eq_single (a, b) ?_ ?_
    · intro x hx hne
      have hsum : x.1 + x.2 = a + b := Finset.mem_antidiagonal.mp hx
      rcases lt_or_ge a x.1 with hlt | hle
      · rw [hp x.1 hlt, zero_mul]
      · rcases eq_or_lt_of_le hle with hxa | hxlt
        · exfalso
          apply hne
          exact Prod.ext hxa (by omega)
        · rw [hq x.2 (by omega), mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

lemma coeff_pow_top {p : ℂ[X]} {a : ℕ} (hp : ∀ s, a < s → p.coeff s = 0) (n : ℕ) :
    (∀ s, n * a < s → (p ^ n).coeff s = 0) ∧
    (p ^ n).coeff (n * a) = (p.coeff a) ^ n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [Nat.zero_mul] at hs
      rw [pow_zero, coeff_one]
      simp [show s ≠ 0 by omega]
    · rw [Nat.zero_mul, pow_zero, pow_zero, coeff_one]
      simp
  | succ m ih =>
    have hmul : (m + 1) * a = m * a + a := by ring
    obtain ⟨h0, htop⟩ := coeff_mul_top ih.1 hp
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [hmul] at hs
      rw [pow_succ]
      exact h0 s hs
    · rw [hmul, pow_succ, pow_succ, htop, ih.2]

lemma coeff_prod_range_top (f : ℕ → ℂ[X]) (a : ℕ) (n : ℕ)
    (hf : ∀ r < n, ∀ s, a < s → (f r).coeff s = 0) :
    (∀ s, n * a < s → (∏ r ∈ Finset.range n, f r).coeff s = 0) ∧
    (∏ r ∈ Finset.range n, f r).coeff (n * a) = ∏ r ∈ Finset.range n, (f r).coeff a := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [Nat.zero_mul] at hs
      rw [Finset.range_zero, Finset.prod_empty, coeff_one]
      simp [show s ≠ 0 by omega]
    · rw [Nat.zero_mul, Finset.range_zero, Finset.prod_empty, Finset.prod_empty, coeff_one]
      simp
  | succ m ih =>
    have ihm := ih (fun r hr => hf r (Nat.lt_succ_of_lt hr))
    have hfm : ∀ s, a < s → (f m).coeff s = 0 := hf m (Nat.lt_succ_self m)
    obtain ⟨h0, htop⟩ := coeff_mul_top ihm.1 hfm
    have hmul : (m + 1) * a = m * a + a := by ring
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [hmul] at hs
      rw [Finset.prod_range_succ]
      exact h0 s hs
    · rw [hmul, Finset.prod_range_succ, Finset.prod_range_succ, htop, ihm.2]

lemma coeff_prod_add_C_sub_pow (A : ℂ[X]) {δ : ℕ}
    (hA : ∀ s, δ < s → A.coeff s = 0) (c : ℕ → ℂ) (n : ℕ) :
    ∀ s, n * δ < s →
      ((∏ i ∈ Finset.range (n + 1), (A + C (c i))) - A ^ (n + 1)).coeff s = 0 := by
  induction n with
  | zero =>
    intro s hs
    rw [Nat.zero_mul] at hs
    have h1 : (∏ i ∈ Finset.range (0 + 1), (A + C (c i))) - A ^ (0 + 1) = C (c 0) := by
      rw [Nat.zero_add, Finset.prod_range_one, pow_one]
      ring
    rw [h1, coeff_C]
    simp [show s ≠ 0 by omega]
  | succ m ih =>
    intro s hs
    let P_m : ℂ[X] := ∏ i ∈ Finset.range (m + 1), (A + C (c i))
    let E_m : ℂ[X] := P_m - A ^ (m + 1)
    have hstep :
        (∏ i ∈ Finset.range (m + 1 + 1), (A + C (c i))) - A ^ (m + 1 + 1) =
          E_m * A + E_m * C (c (m + 1)) + A ^ (m + 1) * C (c (m + 1)) := by
      rw [Finset.prod_range_succ, pow_succ]
      dsimp [E_m, P_m]
      ring
    rw [hstep, coeff_add, coeff_add, coeff_mul_C, coeff_mul_C]
    have hmul : (m + 1) * δ = m * δ + δ := by ring
    have hEA : (E_m * A).coeff s = 0 := by
      refine (coeff_mul_top ih hA).1 s ?_
      rw [hmul] at hs
      exact hs
    have hEm : E_m.coeff s = 0 := by
      refine ih s ?_
      rw [hmul] at hs
      omega
    have hAp : (A ^ (m + 1)).coeff s = 0 := (coeff_pow_top hA (m + 1)).1 s hs
    rw [hEA, hEm, hAp]
    ring

lemma pow_add_first_order (A ρ : ℂ[X]) {r δ : ℕ} (hr : 1 ≤ r) (hrδ : r < δ)
    (hA : ∀ s, δ < s → A.coeff s = 0)
    (hρ : ∀ s, r < s → ρ.coeff s = 0) (n : ℕ) :
    ∀ s, r + n * δ ≤ s →
      ((A + ρ) ^ (n + 1) - A ^ (n + 1) - C ((n + 1 : ℕ) : ℂ) * A ^ n * ρ).coeff s = 0 := by
  induction n with
  | zero =>
    intro s _
    have h0 : (A + ρ) ^ (0 + 1) - A ^ (0 + 1) - C ((0 + 1 : ℕ) : ℂ) * A ^ 0 * ρ = 0 := by
      simp only [Nat.zero_add, pow_one, pow_zero, Nat.cast_one, map_one, one_mul]
      ring
    rw [h0, coeff_zero]
  | succ m ih =>
    intro s hs
    let E : ℂ[X] := (A + ρ) ^ (m + 1) - A ^ (m + 1) - C ((m + 1 : ℕ) : ℂ) * A ^ m * ρ
    have hE : ∀ t, r + m * δ - 1 < t → E.coeff t = 0 := by
      intro t ht
      exact ih t (by omega)
    have hstep :
        (A + ρ) ^ (m + 1 + 1) - A ^ (m + 1 + 1) -
            C ((m + 1 + 1 : ℕ) : ℂ) * A ^ (m + 1) * ρ =
          E * A + E * ρ + C ((m + 1 : ℕ) : ℂ) * (A ^ m * (ρ * ρ)) := by
      have hcast : (C ((m + 1 + 1 : ℕ) : ℂ) : ℂ[X]) = C ((m + 1 : ℕ) : ℂ) + 1 := by
        push_cast
        simp only [map_add, map_one]
      rw [hcast]
      dsimp [E]
      rw [pow_succ (A + ρ) (m + 1), pow_succ A (m + 1), pow_succ A m]
      ring
    rw [hstep, coeff_add, coeff_add, coeff_C_mul]
    have hmul : (m + 1) * δ = m * δ + δ := by ring
    have hEA : (E * A).coeff s = 0 := by
      refine (coeff_mul_top hE hA).1 s ?_
      rw [hmul] at hs
      omega
    have hEρ : (E * ρ).coeff s = 0 := by
      refine (coeff_mul_top hE hρ).1 s ?_
      rw [hmul] at hs
      omega
    have hρ2 : ∀ t, r + r < t → (ρ * ρ).coeff t = 0 := (coeff_mul_top hρ hρ).1
    have hAρ2 : (A ^ m * (ρ * ρ)).coeff s = 0 := by
      refine (coeff_mul_top (coeff_pow_top hA m).1 hρ2).1 s ?_
      rw [hmul] at hs
      omega
    rw [hEA, hEρ, hAρ2]
    ring

lemma eq_zero_of_comp_eq_zero {Q k : ℂ[X]} (hk : k.natDegree ≠ 0) (h : Q.comp k = 0) : Q = 0 := by
  by_contra hQ
  rcases eq_or_ne Q.natDegree 0 with hdeg0 | hdeg_pos
  · have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    rw [hQC, C_comp] at h
    exact hQ (hQC.trans h)
  · have hnd : (Q.comp k).natDegree = Q.natDegree * k.natDegree := natDegree_comp
    rw [h, natDegree_zero] at hnd
    exact mul_ne_zero hdeg_pos hk hnd.symm

/-- Absence of non-constant complex polynomial parametrizations `(m(u), k(u))` on `C_{d,e}`
(`d, e ≥ 1`). -/
theorem shift_curve_no_polynomial_parametrization {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (m k : ℂ[X]) (hnc : m.natDegree ≠ 0 ∨ k.natDegree ≠ 0) :
    ¬ ∀ u : ℂ, shiftPolyC d e (eval u m) (eval u k) = 0 := by
  intro hall
  let L₁ : ℂ[X] := ∏ i ∈ Finset.range d, (m + k + C (-(i : ℂ)))
  let L₂ : ℂ[X] := ∏ j ∈ Finset.range e, (k + C ((j : ℂ) + 1))
  let R : ℂ[X] := ∏ r ∈ Finset.range (d + e), (m + C (-(r : ℂ)))
  let P : ℂ[X] := L₁ * L₂ - R
  have hPeval : ∀ u : ℂ, eval u P = 0 := by
    intro u
    have hu := hall u
    dsimp [P, L₁, L₂, R]
    simp only [eval_sub, eval_mul, eval_prod, eval_add, eval_C]
    have h1 : (∏ i ∈ Finset.range d, (eval u m + eval u k + -(i : ℂ))) =
        ∏ i ∈ Finset.range d, (eval u m + eval u k - (i : ℂ)) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    have h2 : (∏ j ∈ Finset.range e, (eval u k + ((j : ℂ) + 1))) =
        ∏ j ∈ Finset.range e, (eval u k + (j : ℂ) + 1) :=
      Finset.prod_congr rfl (fun j _ => by ring)
    have h3 : (∏ r ∈ Finset.range (d + e), (eval u m + -(r : ℂ))) =
        ∏ r ∈ Finset.range (d + e), (eval u m - (r : ℂ)) :=
      Finset.prod_congr rfl (fun r _ => by ring)
    rw [h1, h2, h3]
    exact hu
  have hP0 : P = 0 := poly_eq_zero_of_eval_eq_zero hPeval
  have hm0 : ∀ s, m.natDegree < s → m.coeff s = 0 := fun s hs => coeff_eq_zero_of_natDegree_lt hs
  have hk0 : ∀ s, k.natDegree < s → k.coeff s = 0 := fun s hs => coeff_eq_zero_of_natDegree_lt hs
  rcases lt_trichotomy k.natDegree m.natDegree with hkm | hmk_eq | hmk
  · -- Case 1: k.natDegree < m.natDegree (covers k constant and deg m > deg k ≥ 1)
    let a : ℕ := m.natDegree
    have ha_def : a = m.natDegree := rfl
    have ha_pos : 1 ≤ a := by omega
    have hm_ne : m ≠ 0 := by
      intro h0
      have hdeg : m.natDegree = 0 := by rw [h0, natDegree_zero]
      omega
    have hmlc : m.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hm_ne
    have hL1 := coeff_prod_range_top (fun i => m + k + C (-(i : ℂ))) a d (fun i _ s hs => by
      rw [coeff_add, coeff_add, hm0 s hs, hk0 s (lt_trans hkm hs), coeff_C,
        if_neg (show s ≠ 0 by omega), zero_add, add_zero])
    have hL2 := coeff_prod_range_top (fun j => k + C ((j : ℂ) + 1)) k.natDegree e (fun j _ s hs => by
      rw [coeff_add, hk0 s hs, coeff_C, if_neg (show s ≠ 0 by omega), add_zero])
    have hL := coeff_mul_top hL1.1 hL2.1
    have hR := coeff_prod_range_top (fun r => m + C (-(r : ℂ))) a (d + e) (fun r _ s hs => by
      rw [coeff_add, hm0 s hs, coeff_C, if_neg (show s ≠ 0 by omega), add_zero])
    have hlt_deg : d * a + e * k.natDegree < (d + e) * a := by
      have hek : e * k.natDegree < e * a := Nat.mul_lt_mul_of_pos_left hkm (by omega)
      rw [Nat.add_mul]
      omega
    have hL_zero : (L₁ * L₂).coeff ((d + e) * a) = 0 := hL.1 ((d + e) * a) hlt_deg
    have hR_top : R.coeff ((d + e) * a) = m.leadingCoeff ^ (d + e) := by
      dsimp [R]
      rw [hR.2]
      have hfac : (∏ r ∈ Finset.range (d + e), (m + C (-(r : ℂ))).coeff a) =
          ∏ _r ∈ Finset.range (d + e), m.leadingCoeff := by
        refine Finset.prod_congr rfl (fun r _ => ?_)
        rw [coeff_add, coeff_C, if_neg (show a ≠ 0 by omega), add_zero]
        exact coeff_natDegree
      rw [hfac, Finset.prod_const, Finset.card_range]
    have hcoeff : P.coeff ((d + e) * a) = -(m.leadingCoeff ^ (d + e)) := by
      dsimp [P]
      rw [coeff_sub, hL_zero, hR_top, zero_sub]
    rw [hP0, coeff_zero] at hcoeff
    exact pow_ne_zero (d + e) hmlc (neg_eq_zero.mp hcoeff.symm)
  · -- Case 2: k.natDegree = m.natDegree (both = δ ≥ 1)
    let δ : ℕ := k.natDegree
    have hδ_def : δ = k.natDegree := rfl
    have hm_deg : m.natDegree = δ := hmk_eq.symm
    have hδ_pos : 1 ≤ δ := by rcases hnc with h | h <;> omega
    have hk_ne : k ≠ 0 := by
      intro h0
      have hdeg : k.natDegree = 0 := by rw [h0, natDegree_zero]
      omega
    have hklc : k.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hk_ne
    have hm0' : ∀ s, δ < s → m.coeff s = 0 := fun s hs => hm0 s (by omega)
    have hk0' : ∀ s, δ < s → k.coeff s = 0 := fun s hs => hk0 s hs
    have hL1 := coeff_prod_range_top (fun i => m + k + C (-(i : ℂ))) δ d (fun i _ s hs => by
      rw [coeff_add, coeff_add, hm0' s hs, hk0' s hs, coeff_C,
        if_neg (show s ≠ 0 by omega), zero_add, add_zero])
    have hL2 := coeff_prod_range_top (fun j => k + C ((j : ℂ) + 1)) δ e (fun j _ s hs => by
      rw [coeff_add, hk0' s hs, coeff_C, if_neg (show s ≠ 0 by omega), add_zero])
    have hL := coeff_mul_top hL1.1 hL2.1
    have hR := coeff_prod_range_top (fun r => m + C (-(r : ℂ))) δ (d + e) (fun r _ s hs => by
      rw [coeff_add, hm0' s hs, coeff_C, if_neg (show s ≠ 0 by omega), add_zero])
    have hm_coeff_δ : m.coeff δ = m.leadingCoeff := by
      rw [← hm_deg]
      exact coeff_natDegree
    have hk_coeff_δ : k.coeff δ = k.leadingCoeff := coeff_natDegree
    have hL1_top : L₁.coeff (d * δ) = (m.leadingCoeff + k.leadingCoeff) ^ d := by
      dsimp [L₁]
      rw [hL1.2]
      have hfac : (∏ i ∈ Finset.range d, (m + k + C (-(i : ℂ))).coeff δ) =
          ∏ _i ∈ Finset.range d, (m.leadingCoeff + k.leadingCoeff) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [coeff_add, coeff_add, hm_coeff_δ, hk_coeff_δ, coeff_C,
          if_neg (show δ ≠ 0 by omega), add_zero]
      rw [hfac, Finset.prod_const, Finset.card_range]
    have hL2_top : L₂.coeff (e * δ) = k.leadingCoeff ^ e := by
      dsimp [L₂]
      rw [hL2.2]
      have hfac : (∏ j ∈ Finset.range e, (k + C ((j : ℂ) + 1)).coeff δ) =
          ∏ _j ∈ Finset.range e, k.leadingCoeff := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [coeff_add, hk_coeff_δ, coeff_C, if_neg (show δ ≠ 0 by omega), add_zero]
      rw [hfac, Finset.prod_const, Finset.card_range]
    have hR_top : R.coeff ((d + e) * δ) = m.leadingCoeff ^ (d + e) := by
      dsimp [R]
      rw [hR.2]
      have hfac : (∏ r ∈ Finset.range (d + e), (m + C (-(r : ℂ))).coeff δ) =
          ∏ _r ∈ Finset.range (d + e), m.leadingCoeff := by
        refine Finset.prod_congr rfl (fun r _ => ?_)
        rw [coeff_add, hm_coeff_δ, coeff_C, if_neg (show δ ≠ 0 by omega), add_zero]
      rw [hfac, Finset.prod_const, Finset.card_range]
    have htop_eq : (m.leadingCoeff + k.leadingCoeff) ^ d * k.leadingCoeff ^ e =
        m.leadingCoeff ^ (d + e) := by
      have hL_top : (L₁ * L₂).coeff ((d + e) * δ) =
          (m.leadingCoeff + k.leadingCoeff) ^ d * k.leadingCoeff ^ e := by
        rw [Nat.add_mul, hL.2, hL1_top, hL2_top]
      have hcoeff : P.coeff ((d + e) * δ) =
          (m.leadingCoeff + k.leadingCoeff) ^ d * k.leadingCoeff ^ e -
            m.leadingCoeff ^ (d + e) := by
        dsimp [P]
        rw [coeff_sub, hL_top, hR_top]
      rw [hP0, coeff_zero] at hcoeff
      linear_combination -hcoeff
    let z₀ : ℂ := m.leadingCoeff / k.leadingCoeff
    have hmlc_eq : m.leadingCoeff = z₀ * k.leadingCoeff := by
      dsimp [z₀]
      exact (div_mul_cancel₀ m.leadingCoeff hklc).symm
    have hz₀ : z₀ ^ (d + e) = (z₀ + 1) ^ d := by
      have hmul : ((z₀ + 1) ^ d - z₀ ^ (d + e)) * k.leadingCoeff ^ (d + e) = 0 := by
        have h1 : ((z₀ + 1) * k.leadingCoeff) ^ d * k.leadingCoeff ^ e =
            (z₀ * k.leadingCoeff) ^ (d + e) := by
          have hadd : (z₀ + 1) * k.leadingCoeff = m.leadingCoeff + k.leadingCoeff := by
            rw [hmlc_eq]; ring
          rw [hadd, ← hmlc_eq]
          exact htop_eq
        rw [mul_pow, mul_pow, mul_assoc, ← pow_add] at h1
        linear_combination h1
      rcases mul_eq_zero.mp hmul with hsub | hkpow
      · linear_combination -hsub
      · exact absurd hkpow (pow_ne_zero (d + e) hklc)
    let ρ : ℂ[X] := m - C z₀ * k
    have hρ_zero_ge : ∀ s, δ ≤ s → ρ.coeff s = 0 := by
      intro s hs
      dsimp [ρ]
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hs with hseq | hgt
      · rw [← hseq, hm_coeff_δ, hk_coeff_δ, hmlc_eq]
        ring
      · rw [hm0' s hgt, hk0' s hgt]
        ring
    rcases eq_or_ne ρ.natDegree 0 with hρ0 | hρ_pos
    · -- Subcase 2a: ρ is constant, so m = C z₀ * k + C α; contradicts shift_curve_no_sloped_line
      let α : ℂ := ρ.coeff 0
      have hρC : ρ = C α := eq_C_of_natDegree_eq_zero hρ0
      have hm_lin : m = C z₀ * k + C α := by
        have h1 : m = C z₀ * k + ρ := by dsimp [ρ]; ring
        rw [h1, hρC]
      let Q : ℂ[X] :=
        (∏ i ∈ Finset.range d, (C (z₀ + 1) * X + C (α - (i : ℂ)))) *
          (∏ j ∈ Finset.range e, (X + C ((j : ℂ) + 1))) -
          (∏ r ∈ Finset.range (d + e), (C z₀ * X + C (α - (r : ℂ))))
      have hQ_eval : ∀ x : ℂ, eval x Q = shiftPolyC d e (z₀ * x + α) x := by
        intro x
        dsimp [Q, shiftPolyC]
        simp only [eval_sub, eval_mul, eval_prod, eval_add, eval_C, eval_X]
        have h1 : (∏ i ∈ Finset.range d, ((z₀ + 1) * x + (α - (i : ℂ)))) =
            ∏ i ∈ Finset.range d, (z₀ * x + α + x - (i : ℂ)) :=
          Finset.prod_congr rfl (fun i _ => by ring)
        have h2 : (∏ j ∈ Finset.range e, (x + ((j : ℂ) + 1))) =
            ∏ j ∈ Finset.range e, (x + (j : ℂ) + 1) :=
          Finset.prod_congr rfl (fun j _ => by ring)
        have h3 : (∏ r ∈ Finset.range (d + e), (z₀ * x + (α - (r : ℂ)))) =
            ∏ r ∈ Finset.range (d + e), (z₀ * x + α - (r : ℂ)) :=
          Finset.prod_congr rfl (fun r _ => by ring)
        rw [h1, h2, h3]
      have hQk_eval : ∀ u : ℂ, eval u (Q.comp k) = 0 := by
        intro u
        rw [eval_comp, hQ_eval]
        have hmu : eval u m = z₀ * eval u k + α := by
          rw [hm_lin]
          simp only [eval_add, eval_mul, eval_C]
        rw [← hmu]
        exact hall u
      have hQk0 : Q.comp k = 0 := poly_eq_zero_of_eval_eq_zero hQk_eval
      have hQ0 : Q = 0 := eq_zero_of_comp_eq_zero (by omega) hQk0
      apply shift_curve_no_sloped_line hd he z₀ α
      intro x
      rw [← hQ_eval x, hQ0, eval_zero]
    · -- Subcase 2b: ρ is non-constant with 1 ≤ r < δ; inspect coeff at M = r + (d + e - 1) * δ
      let r : ℕ := ρ.natDegree
      have hr_def : r = ρ.natDegree := rfl
      have hr_pos : 1 ≤ r := by omega
      have hρ_ne : ρ ≠ 0 := by
        intro h0
        have hdeg : ρ.natDegree = 0 := by rw [h0, natDegree_zero]
        omega
      have hρlc : ρ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hρ_ne
      have hrδ : r < δ := by
        by_contra hge
        have hle : δ ≤ r := by omega
        have h0 : ρ.leadingCoeff = 0 := by
          rw [← coeff_natDegree, ← hr_def]
          exact hρ_zero_ge r hle
        exact hρlc h0
      have hρ0' : ∀ s, r < s → ρ.coeff s = 0 := fun s hs => coeff_eq_zero_of_natDegree_lt hs
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
      let M : ℕ := r + (d' + e) * δ
      have hde_eq : d + e = (d' + e) + 1 := by omega
      have hA1_0 : ∀ s, δ < s → (m + k).coeff s = 0 := by
        intro s hs
        rw [coeff_add, hm0' s hs, hk0' s hs, add_zero]
      have hEL1 : ∀ s, d' * δ < s → (L₁ - (m + k) ^ d).coeff s = 0 := by
        dsimp [L₁]
        rw [hd']
        exact coeff_prod_add_C_sub_pow (m + k) hA1_0 (fun i => -(i : ℂ)) d'
      have hEL2 : ∀ s, e' * δ < s → (L₂ - k ^ e).coeff s = 0 := by
        dsimp [L₂]
        rw [he']
        exact coeff_prod_add_C_sub_pow k hk0' (fun j => (j : ℂ) + 1) e'
      have hER : ∀ s, (d' + e) * δ < s → (R - m ^ (d + e)).coeff s = 0 := by
        dsimp [R]
        rw [hde_eq]
        exact coeff_prod_add_C_sub_pow m hm0' (fun s => -(s : ℂ)) (d' + e)
      have hL_err : (L₁ * L₂ - (m + k) ^ d * k ^ e).coeff M = 0 := by
        have hsplit : L₁ * L₂ - (m + k) ^ d * k ^ e =
            (L₁ - (m + k) ^ d) * L₂ + (m + k) ^ d * (L₂ - k ^ e) := by ring
        rw [hsplit, coeff_add]
        have ht1 : ((L₁ - (m + k) ^ d) * L₂).coeff M = 0 := by
          refine (coeff_mul_top hEL1 hL2.1).1 M ?_
          dsimp [M]
          rw [Nat.add_mul]
          omega
        have ht2 : ((m + k) ^ d * (L₂ - k ^ e)).coeff M = 0 := by
          refine (coeff_mul_top (coeff_pow_top hA1_0 d).1 hEL2).1 M ?_
          dsimp [M]
          have heq : d * δ + e' * δ = (d' + e) * δ := by
            rw [← Nat.add_mul]
            exact congrArg (· * δ) (by omega)
          rw [heq]
          omega
        rw [ht1, ht2, add_zero]
      have hR_err : (R - m ^ (d + e)).coeff M = 0 := by
        refine hER M ?_
        dsimp [M]
        omega
      let H : ℂ[X] := (m + k) ^ d * k ^ e - m ^ (d + e)
      have hPH : P.coeff M = H.coeff M := by
        have hsplit : P = H + (L₁ * L₂ - (m + k) ^ d * k ^ e) - (R - m ^ (d + e)) := by
          dsimp [P, H]; ring
        rw [hsplit, coeff_sub, coeff_add, hL_err, hR_err, add_zero, sub_zero]
      let B₁ : ℂ[X] := C (z₀ + 1) * k
      let B₂ : ℂ[X] := C z₀ * k
      have hB1_0 : ∀ s, δ < s → B₁.coeff s = 0 := by
        intro s hs
        dsimp [B₁]
        rw [coeff_C_mul, hk0' s hs, mul_zero]
      have hB2_0 : ∀ s, δ < s → B₂.coeff s = 0 := by
        intro s hs
        dsimp [B₂]
        rw [coeff_C_mul, hk0' s hs, mul_zero]
      have hm_eq : m = B₂ + ρ := by dsimp [B₂, ρ]; ring
      have hmk_eq_B : m + k = B₁ + ρ := by
        dsimp [B₁, ρ]
        rw [map_add, map_one]
        ring
      let E₁ : ℂ[X] := (B₁ + ρ) ^ (d' + 1) - B₁ ^ (d' + 1) -
          C ((d' + 1 : ℕ) : ℂ) * B₁ ^ d' * ρ
      let E₂ : ℂ[X] := (B₂ + ρ) ^ (d' + e + 1) - B₂ ^ (d' + e + 1) -
          C ((d' + e + 1 : ℕ) : ℂ) * B₂ ^ (d' + e) * ρ
      have hE1_0 : ∀ t, r + d' * δ - 1 < t → E₁.coeff t = 0 := by
        intro t ht
        exact pow_add_first_order B₁ ρ hr_pos hrδ hB1_0 hρ0' d' t (by omega)
      have hE1k : (E₁ * k ^ e).coeff M = 0 := by
        refine (coeff_mul_top hE1_0 (coeff_pow_top hk0' e).1).1 M ?_
        dsimp [M]
        rw [Nat.add_mul]
        omega
      have hE2_M : E₂.coeff M = 0 :=
        pow_add_first_order B₂ ρ hr_pos hrδ hB2_0 hρ0' (d' + e) M le_rfl
      have hB_cancel : B₁ ^ (d' + 1) * k ^ e = B₂ ^ (d' + e + 1) := by
        dsimp [B₁, B₂]
        rw [mul_pow, mul_pow, ← C_pow, ← C_pow, mul_assoc, ← pow_add]
        have hexp : d' + 1 + e = d' + e + 1 := by omega
        rw [hexp]
        have hz_eq : (z₀ + 1) ^ (d' + 1) = z₀ ^ (d' + e + 1) := by
          have hd'_add : d' + 1 = d := hd'.symm
          rw [hd'_add, ← hde_eq]
          exact hz₀.symm
        rw [hz_eq]
      let c_lin : ℂ := ((d' + 1 : ℕ) : ℂ) * (z₀ + 1) ^ d' -
          ((d' + e + 1 : ℕ) : ℂ) * z₀ ^ (d' + e)
      have hH_decomp : H = C c_lin * (ρ * k ^ (d' + e)) + E₁ * k ^ e - E₂ := by
        have hterm1 : C ((d' + 1 : ℕ) : ℂ) * B₁ ^ d' * ρ * k ^ e =
            C (((d' + 1 : ℕ) : ℂ) * (z₀ + 1) ^ d') * (ρ * k ^ (d' + e)) := by
          dsimp [B₁]
          rw [mul_pow, ← C_pow, map_mul, pow_add]
          ring
        have hterm2 : C ((d' + e + 1 : ℕ) : ℂ) * B₂ ^ (d' + e) * ρ =
            C (((d' + e + 1 : ℕ) : ℂ) * z₀ ^ (d' + e)) * (ρ * k ^ (d' + e)) := by
          dsimp [B₂]
          rw [mul_pow, ← C_pow, map_mul]
          ring
        have hH1 : H = (B₁ + ρ) ^ (d' + 1) * k ^ e - (B₂ + ρ) ^ (d' + e + 1) := by
          dsimp [H]
          rw [hmk_eq_B, hm_eq, hde_eq, hd']
        have hB1_rew : (B₁ + ρ) ^ (d' + 1) =
            B₁ ^ (d' + 1) + C ((d' + 1 : ℕ) : ℂ) * B₁ ^ d' * ρ + E₁ := by
          dsimp [E₁]; ring
        have hB2_rew : (B₂ + ρ) ^ (d' + e + 1) =
            B₂ ^ (d' + e + 1) + C ((d' + e + 1 : ℕ) : ℂ) * B₂ ^ (d' + e) * ρ + E₂ := by
          dsimp [E₂]; ring
        rw [hH1, hB1_rew, hB2_rew, add_mul, add_mul, hB_cancel, hterm1, hterm2]
        dsimp [c_lin]
        rw [map_sub]
        ring
      have hρk_top : (ρ * k ^ (d' + e)).coeff M = ρ.leadingCoeff * k.leadingCoeff ^ (d' + e) := by
        dsimp [M]
        rw [(coeff_mul_top hρ0' (coeff_pow_top hk0' (d' + e)).1).2,
          (coeff_pow_top hk0' (d' + e)).2, hk_coeff_δ]
        have hρ_coeff : ρ.coeff r = ρ.leadingCoeff := coeff_natDegree
        rw [hρ_coeff]
      have hH_M : H.coeff M = c_lin * (ρ.leadingCoeff * k.leadingCoeff ^ (d' + e)) := by
        rw [hH_decomp, coeff_sub, coeff_add, coeff_C_mul, hρk_top, hE1k, hE2_M, add_zero, sub_zero]
      have hclin_ne : c_lin ≠ 0 := by
        have hsimp := slope_complex_roots_simple hd he hz₀
        have hd1 : d - 1 = d' := by omega
        have hde1 : d + e - 1 = d' + e := by omega
        rw [hd1, hde1, hde_eq, hd'] at hsimp
        intro h0
        apply hsimp
        dsimp [c_lin] at h0
        linear_combination -h0
      have hP_M : P.coeff M = 0 := by rw [hP0, coeff_zero]
      rw [hPH, hH_M] at hP_M
      exact mul_ne_zero hclin_ne (mul_ne_zero hρlc (pow_ne_zero (d' + e) hklc)) hP_M
  · -- Case 3: m.natDegree < k.natDegree (covers m constant and deg k > deg m ≥ 1)
    let b : ℕ := k.natDegree
    have hb_def : b = k.natDegree := rfl
    have hb_pos : 1 ≤ b := by omega
    have hk_ne : k ≠ 0 := by
      intro h0
      have hdeg : k.natDegree = 0 := by rw [h0, natDegree_zero]
      omega
    have hklc : k.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hk_ne
    have hL1 := coeff_prod_range_top (fun i => m + k + C (-(i : ℂ))) b d (fun i _ s hs => by
      rw [coeff_add, coeff_add, hm0 s (lt_trans hmk hs), hk0 s hs, coeff_C,
        if_neg (show s ≠ 0 by omega), zero_add, add_zero])
    have hL2 := coeff_prod_range_top (fun j => k + C ((j : ℂ) + 1)) b e (fun j _ s hs => by
      rw [coeff_add, hk0 s hs, coeff_C, if_neg (show s ≠ 0 by omega), add_zero])
    have hL := coeff_mul_top hL1.1 hL2.1
    have hR := coeff_prod_range_top (fun r => m + C (-(r : ℂ))) m.natDegree (d + e) (fun r _ s hs => by
      rw [coeff_add, hm0 s hs, coeff_C, if_neg (show s ≠ 0 by omega), add_zero])
    have hlt_deg : (d + e) * m.natDegree < (d + e) * b :=
      Nat.mul_lt_mul_of_pos_left hmk (by omega)
    have hR_zero : R.coeff ((d + e) * b) = 0 := hR.1 ((d + e) * b) hlt_deg
    have hL1_top : L₁.coeff (d * b) = k.leadingCoeff ^ d := by
      dsimp [L₁]
      rw [hL1.2]
      have hfac : (∏ i ∈ Finset.range d, (m + k + C (-(i : ℂ))).coeff b) =
          ∏ _i ∈ Finset.range d, k.leadingCoeff := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [coeff_add, coeff_add, hm0 b hmk, coeff_C, if_neg (show b ≠ 0 by omega),
          zero_add, add_zero]
        exact coeff_natDegree
      rw [hfac, Finset.prod_const, Finset.card_range]
    have hL2_top : L₂.coeff (e * b) = k.leadingCoeff ^ e := by
      dsimp [L₂]
      rw [hL2.2]
      have hfac : (∏ j ∈ Finset.range e, (k + C ((j : ℂ) + 1)).coeff b) =
          ∏ _j ∈ Finset.range e, k.leadingCoeff := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [coeff_add, coeff_C, if_neg (show b ≠ 0 by omega), add_zero]
        exact coeff_natDegree
      rw [hfac, Finset.prod_const, Finset.card_range]
    have hL_top : (L₁ * L₂).coeff ((d + e) * b) = k.leadingCoeff ^ (d + e) := by
      rw [Nat.add_mul, hL.2, hL1_top, hL2_top, pow_add]
    have hcoeff : P.coeff ((d + e) * b) = k.leadingCoeff ^ (d + e) := by
      dsimp [P]
      rw [coeff_sub, hL_top, hR_zero, sub_zero]
    rw [hP0, coeff_zero] at hcoeff
    exact pow_ne_zero (d + e) hklc hcoeff.symm

/-! ## 4. Theorem 2(2): Doubly-Exponential Growth Barrier Against Exponentially Bounded Sequences -/

lemma two_pow_le_fib_two_mul_add_three (j : ℕ) : 2 ^ j ≤ Nat.fib (2 * j + 3) := by
  induction j with
  | zero => decide
  | succ n ih =>
    have h1 : Nat.fib (2 * n + 5) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) := Nat.fib_add_two
    have h2 : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := Nat.fib_add_two
    have hidx : 2 * (n + 1) + 3 = 2 * n + 5 := by omega
    rw [hidx, pow_succ']
    omega

lemma two_pow_le_pellK {j : ℕ} (hj : 1 ≤ j) : 2 ^ j ≤ pellK j := by
  unfold pellK
  have h1 : 1 ≤ Nat.fib (2 * j) := Nat.fib_pos.mpr (by omega)
  have h2 : 2 ^ j ≤ Nat.fib (2 * j + 3) := two_pow_le_fib_two_mul_add_three j
  exact le_trans h2 (Nat.le_mul_of_pos_left _ h1)

lemma prod_sub_le_pow (n m : ℕ) : (∏ j ∈ Finset.range m, (n - j)) ≤ n ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le n k)

lemma choose_le_pow_nat (n r : ℕ) : Nat.choose n r ≤ n ^ r := by
  rcases lt_or_ge n r with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt]
    exact Nat.zero_le _
  · have hfac := choose_mul_fac_eq_prod_sub hge
    have h1 : Nat.choose n r ≤ Nat.choose n r * r.factorial :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
    rw [hfac] at h1
    exact le_trans h1 (prod_sub_le_pow n r)

lemma lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [pow_succ']
    omega

lemma sq_add_seven_le_two_pow (k : ℕ) : (k + 7) ^ 2 ≤ 2 ^ (k + 6) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h1 : (m + 1 + 7) ^ 2 ≤ 2 * (m + 7) ^ 2 := by
      have hexp : 2 * (m + 7) ^ 2 = (m + 1 + 7) ^ 2 + (m ^ 2 + 12 * m + 34) := by ring
      omega
    have h2 : 2 ^ (m + 1 + 6) = 2 * 2 ^ (m + 6) := by
      rw [show m + 1 + 6 = (m + 6) + 1 by omega, pow_succ']
    omega

/-- **Theorem 2(2b) (`no_exp_bounded_col_hit_pell`):** For every fixed column `r : ℕ` and any
exponentially bounded sequence `x : ℕ → ℕ` (`∀ j, x j ≤ C * A ^ j`), the set of Lind–Singmaster
indices `j ≥ 1` where `Nat.choose (x j) r = Nat.choose (pellM j + pellK j) (pellK j)` is finite. -/
theorem no_exp_bounded_col_hit_pell (r : ℕ) {x : ℕ → ℕ} {C A : ℕ}
    (hbd : ∀ j : ℕ, x j ≤ C * A ^ j) :
    { j : ℕ | 1 ≤ j ∧ Nat.choose (x j) r = Nat.choose (pellM j + pellK j) (pellK j) }.Finite := by
  let B : ℕ := C + A + 2
  let M : ℕ := B ^ r
  refine (Finset.range (max M 6)).finite_toSet.subset ?_
  intro j hj
  rcases hj with ⟨hj1, heq⟩
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  have hge : max M 6 ≤ j := Nat.le_of_not_lt hlt
  have hMj : M ≤ j := le_trans (le_max_left M 6) hge
  have h6j : 6 ≤ j := le_trans (le_max_right M 6) hge
  have hCA : C * A ^ j ≤ B ^ (j + 1) := by
    have hC : C ≤ B := by omega
    have hA : A ^ j ≤ B ^ j := Nat.pow_le_pow_left (by omega) j
    rw [pow_succ']
    exact Nat.mul_le_mul hC hA
  have hxr : (x j) ^ r ≤ M ^ (j + 1) := by
    calc (x j) ^ r ≤ (C * A ^ j) ^ r := Nat.pow_le_pow_left (hbd j) r
      _ ≤ (B ^ (j + 1)) ^ r := Nat.pow_le_pow_left hCA r
      _ = B ^ ((j + 1) * r) := (pow_mul B (j + 1) r).symm
      _ = B ^ (r * (j + 1)) := by rw [Nat.mul_comm]
      _ = M ^ (j + 1) := pow_mul B r (j + 1)
  have hM2 : M ^ (j + 1) ≤ 2 ^ (M * (j + 1)) := by
    calc M ^ (j + 1) ≤ (2 ^ M) ^ (j + 1) :=
          Nat.pow_le_pow_left (le_of_lt (lt_two_pow_self M)) (j + 1)
      _ = 2 ^ (M * (j + 1)) := (pow_mul 2 M (j + 1)).symm
  have hExp : M * (j + 1) ≤ 2 ^ j := by
    have h1 : M * (j + 1) ≤ (j + 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right (j + 1) (by omega)
    have h2 : (j + 1) ^ 2 ≤ 2 ^ j := by
      have hs := sq_add_seven_le_two_pow (j - 6)
      have hj1eq : j + 1 = (j - 6) + 7 := by omega
      have h2jeq : 2 ^ j = 2 ^ ((j - 6) + 6) := congrArg (2 ^ ·) (by omega)
      rw [hj1eq, h2jeq]
      exact hs
    exact le_trans h1 h2
  have h2j : 2 ^ j ≤ pellK j := two_pow_le_pellK hj1
  have hlt := two_pow_lt_pell_binom hj1
  have hch : Nat.choose (x j) r ≤ 2 ^ pellK j :=
    le_trans (choose_le_pow_nat (x j) r)
      (le_trans hxr (le_trans hM2 (Nat.pow_le_pow_right (by omega) (le_trans hExp h2j))))
  omega

/-! ## 5. External Compute-Scale `10 ^ 30` Multiplicity Cap & Sieve Bridge -/

/-- **Theorem 3.2 (`binomMult_le_six_to_10_pow_30`):** Parameterized strictly by the atomic
external `k ≥ 5` box census hypothesis `HighColCensus10Pow30` (externally checked across
all `3,014,786` pairs up to `10 ^ 30` in companion materials; cannot be independently
confirmed from this standalone Lean package, see `BARRIERS.md` B4), every integer
`2 ≤ t ≤ 10 ^ 30` with `t ≠ 3003` satisfies `binomMult t ≤ 6`. -/
theorem binomMult_le_six_to_10_pow_30 (hcert : HighColCensus10Pow30) :
    ∀ t : ℕ, 2 ≤ t → t ≠ 3003 → t ≤ 10 ^ 30 → binomMult t ≤ 6 := by
  intro t _ hne ht
  by_contra hgt6
  obtain ⟨k₁, k₂, k₃, n₁, n₂, n₃, hk₁_ge, hk12, hk23, hn₁, hn₂, hn₃, hc₁, hc₂, hc₃⟩ :=
    three_left_cols_of_binomMult_ge_seven (t := t) (by omega)
  rcases le_or_gt k₃ 4 with hk₃_small | hk₃_ge5
  · have hk₁_eq : k₁ = 2 := by omega
    have hk₂_eq : k₂ = 3 := by omega
    have hk₃_eq : k₃ = 4 := by omega
    subst hk₁_eq; subst hk₂_eq; subst hk₃_eq
    have hgt100 := no_col234_triple_le_10_pow_100 hn₁ hn₂ hn₃ hc₁ hc₂ hc₃
    have h30_100 : 10 ^ 30 ≤ 10 ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact hcert t k₁ k₂ k₃ n₁ n₂ n₃ ht hne hk₁_ge hk12 hk23 hk₃_ge5 hn₁ hn₂ hn₃ hc₁ hc₂ hc₃

/-- **Theorem 3.2 (`unique_mult_ge_seven_to_10_pow_30`):** Under `HighColCensus10Pow30`,
`3003` is the unique integer in `[2, 10 ^ 30]` with `binomMult t ≥ 7`. -/
theorem unique_mult_ge_seven_to_10_pow_30 (hcert : HighColCensus10Pow30) {t : ℕ}
    (ht2 : 2 ≤ t) (ht : t ≤ 10 ^ 30) :
    7 ≤ binomMult t ↔ t = 3003 := by
  constructor
  · intro h7
    by_contra hne
    have h6 := binomMult_le_six_to_10_pow_30 hcert t ht2 hne ht
    omega
  · rintro rfl
    rw [binomMult_3003]
    omega

/-- Bridge from the computable `HighColSieveCert (10 ^ 30) 51 rowCap` predicate in
`ExclusionsAndCap.lean` to the clean mathematical census `HighColCensus10Pow30`. -/
theorem highColCensus10Pow30_of_sieveCert {rowCap : ℕ → ℕ}
    (hcert : HighColSieveCert (10 ^ 30) 51 rowCap) :
    HighColCensus10Pow30 := by
  rcases hcert with ⟨hk_cap, hrow_cap, hbox⟩
  intro t k₁ k₂ k₃ n₁ n₂ n₃ ht_le hne3003 hk₁_ge hk12 hk23 hk₃_ge5 hn₁ hn₂ hn₃ hc₁ hc₂ hc₃
  have hk₃_le : k₃ ≤ 51 := by
    by_contra hgt_k
    have h1 : Nat.choose (2 * (51 + 1)) (51 + 1) ≤ Nat.choose (2 * k₃) k₃ := by
      rcases eq_or_lt_of_le (show 51 + 1 ≤ k₃ by omega) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (centralBinom_strictMono hlt)
    have h2 := centralBinom_le_choose_of_two_mul_le hn₃
    omega
  have hn₃_le : n₃ ≤ rowCap k₃ := by
    obtain ⟨_, hcap⟩ := hrow_cap k₃ hk₃_ge5 hk₃_le
    by_contra hgt_n
    have hmon : Nat.choose (rowCap k₃ + 1) k₃ ≤ Nat.choose n₃ k₃ := choose_mono_col (by omega)
    omega
  have hcount_le := hbox k₃ n₃ hk₃_ge5 hk₃_le hn₃ hn₃_le (hc₃.symm ▸ ht_le)
    (hc₃.symm ▸ hne3003)
  rw [hc₃] at hcount_le
  set F5 := (Finset.Icc 5 51).filter (fun k' =>
    (listIcc (2 * k') (rowCap k')).any (fun n' => decide (Nat.choose n' k' = t)))
  have hmem_F5 : ∀ k n : ℕ, 5 ≤ k → 2 * k ≤ n → Nat.choose n k = t → k ∈ F5 := by
    intro k n hk5 h2k hch
    have hkle : k ≤ 51 := by
      by_contra hgt_k
      have h1 : Nat.choose (2 * (51 + 1)) (51 + 1) ≤ Nat.choose (2 * k) k := by
        rcases eq_or_lt_of_le (show 51 + 1 ≤ k by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (centralBinom_strictMono hlt)
      have h2 := centralBinom_le_choose_of_two_mul_le h2k
      omega
    have hnle : n ≤ rowCap k := by
      obtain ⟨_, hcap⟩ := hrow_cap k hk5 hkle
      by_contra hgt_n
      have := choose_mono_col (k := k) (show rowCap k + 1 ≤ n by omega)
      omega
    simp only [F5, Finset.mem_filter, Finset.mem_Icc, List.any_eq_true, decide_eq_true_eq]
    exact ⟨⟨hk5, hkle⟩, n, mem_listIcc.mpr ⟨h2k, hnle⟩, hch⟩
  have hsmall_pos : ∀ k n : ℕ, 2 ≤ k → k < 5 → 2 * k ≤ n → Nat.choose n k = t →
      (k = 2 ∧ (if hasCol2Bool t then 1 else 0) = 1) ∨
      (k = 3 ∧ (if hasCol3Bool t then 1 else 0) = 1) ∨
      (k = 4 ∧ (if hasCol4Bool t then 1 else 0) = 1) := by
    intro k n hk2 hklt5 h2k hch
    interval_cases k
    · exact Or.inl ⟨rfl, by simp [hasCol2Bool_true_of_choose (by omega) hch ht_le]⟩
    · exact Or.inr (Or.inl ⟨rfl, by simp [hasCol3Bool_true_of_choose (by omega) hch ht_le]⟩)
    · exact Or.inr (Or.inr ⟨rfl, by simp [hasCol4Bool_true_of_choose (by omega) hch ht_le]⟩)
  have hk₃_F5 : k₃ ∈ F5 := hmem_F5 k₃ n₃ hk₃_ge5 hn₃ hc₃
  rcases lt_or_ge k₂ 5 with hk₂_lt5 | hk₂_ge5
  · have hF5_ge1 : 1 ≤ F5.card := Finset.card_pos.mpr ⟨k₃, hk₃_F5⟩
    have hs1 := hsmall_pos k₁ n₁ hk₁_ge (lt_trans hk12 hk₂_lt5) hn₁ hc₁
    have hs2 := hsmall_pos k₂ n₂ (by omega) hk₂_lt5 hn₂ hc₂
    rcases hs1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hs2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> omega
  · rcases lt_or_ge k₁ 5 with hk₁_lt5 | hk₁_ge5
    · have hk₂_F5 : k₂ ∈ F5 := hmem_F5 k₂ n₂ hk₂_ge5 hn₂ hc₂
      have hF5_ge2 : 2 ≤ F5.card := by
        have hsub : ({k₂, k₃} : Finset ℕ) ⊆ F5 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hk₂_F5
          · rw [Finset.mem_singleton.mp hx']; exact hk₃_F5
        have hpair : ({k₂, k₃} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
        rw [← hpair]; exact Finset.card_le_card hsub
      have hs1 := hsmall_pos k₁ n₁ hk₁_ge hk₁_lt5 hn₁ hc₁
      rcases hs1 with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
    · have hk₁_F5 : k₁ ∈ F5 := hmem_F5 k₁ n₁ hk₁_ge5 hn₁ hc₁
      have hk₂_F5 : k₂ ∈ F5 := hmem_F5 k₂ n₂ hk₂_ge5 hn₂ hc₂
      have hsub : ({k₁, k₂, k₃} : Finset ℕ) ⊆ F5 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hk₁_F5
        · exact hk₂_F5
        · exact hk₃_F5
      have hcard3 : ({k₁, k₂, k₃} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (by omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hF5_ge3 : 3 ≤ F5.card := hcard3 ▸ Finset.card_le_card hsub
      omega

/-! ## 6. Theorem 3.3(2): Superlinear Row Blow-Up Inequality `(III)` -/

lemma choose_mul_fac_cast_real {n k : ℕ} (hk : k ≤ n) :
    ((Nat.choose n k * k.factorial : ℕ) : ℝ) =
      ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
  rw [choose_mul_fac_eq_prod_sub hk, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi_lt : i < k := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega)]

/-- **Theorem 3.3(2) (`prong3_superlinear_row_blowup`):** For any two left-half representations
`2 ≤ k₁ < k₂ ≤ n₂ / 2` of `t = C(n₁, k₁) = C(n₂, k₂)`, the cleared-power form of the superlinear
row blow-up inequality `(III)` holds unconditionally:
`(2 ^ k₁ * k₁!)^2 * n₂^(2 * k₂) < 2 ^ k₂ * (k₂!)^2 * (2 * n₁ - (k₁ - 1))^(2 * k₁)`. -/
theorem prong3_superlinear_row_blowup {n₁ k₁ n₂ k₂ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk12 : k₁ < k₂) (hn₂ : 2 * k₂ ≤ n₂)
    (hch : Nat.choose n₁ k₁ = Nat.choose n₂ k₂) :
    ((2 ^ k₁ * k₁.factorial : ℕ) : ℤ) ^ 2 * (n₂ : ℤ) ^ (2 * k₂) <
      (2 : ℤ) ^ k₂ * (k₂.factorial : ℤ) ^ 2 * (2 * (n₁ : ℤ) - ((k₁ : ℤ) - 1)) ^ (2 * k₁) := by
  have hn₂_lt : n₂ < n₁ := (prong3_archimedean_shift_sandwich (by omega) hk12 hn₂ hch).1
  have hk₁_le : k₁ ≤ n₁ := by omega
  have hk₂_le : k₂ ≤ n₂ := by omega
  -- 1. Strict upper bound: (C(n₁, k₁) * k₁!)^2 < (n₁ - (k₁ - 1)/2)^(2 * k₁)
  let M : ℝ := (n₁ : ℝ) - ((k₁ : ℝ) - 1) / 2
  have hupper_sq : ((Nat.choose n₁ k₁ * k₁.factorial : ℕ) : ℝ) ^ 2 < M ^ (2 * k₁) := by
    rw [choose_mul_fac_cast_real hk₁_le, prod_range_sub_sq_eq_midpoint]
    let f : ℕ → ℝ := fun i => M ^ 2 - (((k₁ : ℝ) - 1) / 2 - (i : ℝ)) ^ 2
    change (∏ i ∈ Finset.range k₁, f i) < M ^ (2 * k₁)
    obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
    have hf_pos : ∀ i < k₁, 0 < f i := by
      intro i hi
      have hfac : f i = ((n₁ : ℝ) - (i : ℝ)) * ((n₁ : ℝ) - ((k₁ : ℝ) - 1 - (i : ℝ))) := by
        dsimp [f, M]; ring
      rw [hfac]
      have hA : 0 < (n₁ : ℝ) - (i : ℝ) := by
        have : (i : ℝ) < (n₁ : ℝ) := by exact_mod_cast (show i < n₁ by omega)
        linarith
      have hB : 0 < (n₁ : ℝ) - ((k₁ : ℝ) - 1 - (i : ℝ)) := by
        have : (k₁ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hk₁_le
        have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith
      exact mul_pos hA hB
    have hf_le : ∀ i < k₁, f i ≤ M ^ 2 := by
      intro i _
      dsimp [f]
      have hsq : 0 ≤ (((k₁ : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 := sq_nonneg _
      linarith
    have hf0_lt : f 0 < M ^ 2 := by
      dsimp [f]
      have h2 : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
      have hpos : 0 < (((k₁ : ℝ) - 1) / 2 - ((0 : ℕ) : ℝ)) ^ 2 := by
        have : 0 < ((k₁ : ℝ) - 1) / 2 - ((0 : ℕ) : ℝ) := by simp; linarith
        exact sq_pos_of_pos this
      linarith
    have hsplit : (∏ i ∈ Finset.range k₁, f i) = (∏ i ∈ Finset.range m₁, f (i + 1)) * f 0 := by
      rw [hm₁, Finset.prod_range_succ']
    have hrest_pos : 0 < ∏ i ∈ Finset.range m₁, f (i + 1) :=
      Finset.prod_pos (fun i hi => hf_pos (i + 1) (by have := Finset.mem_range.mp hi; omega))
    have hrest_le : (∏ i ∈ Finset.range m₁, f (i + 1)) ≤ (M ^ 2) ^ m₁ := by
      calc (∏ i ∈ Finset.range m₁, f (i + 1))
          ≤ ∏ _i ∈ Finset.range m₁, M ^ 2 :=
            prod_le_prod_of_nonneg (Finset.range m₁)
              (fun i hi => le_of_lt (hf_pos (i + 1) (by have := Finset.mem_range.mp hi; omega)))
              (fun i hi => hf_le (i + 1) (by have := Finset.mem_range.mp hi; omega))
        _ = (M ^ 2) ^ m₁ := by simp
    have hpow : M ^ (2 * k₁) = (M ^ 2) ^ m₁ * M ^ 2 := by
      rw [pow_mul, hm₁, pow_succ]
    rw [hsplit, hpow]
    calc (∏ i ∈ Finset.range m₁, f (i + 1)) * f 0
        < (∏ i ∈ Finset.range m₁, f (i + 1)) * M ^ 2 := mul_lt_mul_of_pos_left hf0_lt hrest_pos
      _ ≤ (M ^ 2) ^ m₁ * M ^ 2 := mul_le_mul_of_nonneg_right hrest_le (sq_nonneg M)
  -- 2. Strict lower bound: (n₂^2 / 2)^k₂ < (C(n₂, k₂) * k₂!)^2
  have hlower_sq : ((n₂ : ℝ) ^ 2 / 2) ^ k₂ < ((Nat.choose n₂ k₂ * k₂.factorial : ℕ) : ℝ) ^ 2 := by
    rw [choose_mul_fac_cast_real hk₂_le, prod_range_sub_sq_eq_midpoint]
    have hconst : ((n₂ : ℝ) ^ 2 / 2) ^ k₂ = ∏ _i ∈ Finset.range k₂, ((n₂ : ℝ) ^ 2 / 2) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst]
    refine prod_range_lt_prod_range_of_pos (by omega : 1 ≤ k₂) ?_ ?_
    · intro _ _
      have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (show 0 < n₂ by omega)
      positivity
    · intro i hi
      have hi_lt : i < k₂ := Finset.mem_range.mp hi
      have hrew : ((n₂ : ℝ) - ((k₂ : ℝ) - 1) / 2) ^ 2 - (((k₂ : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 =
          (n₂ : ℝ) * ((n₂ : ℝ) - (k₂ : ℝ) + 1) + (i : ℝ) * ((k₂ : ℝ) - 1 - (i : ℝ)) := by ring
      rw [hrew]
      have hterm1 : 0 ≤ (i : ℝ) * ((k₂ : ℝ) - 1 - (i : ℝ)) := by
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hi1 : (i : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (show i + 1 ≤ k₂ by omega)
        exact mul_nonneg hi0 (by linarith)
      have hn2_ge : 2 * (k₂ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
      have hn2_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (show 0 < n₂ by omega)
      nlinarith
  -- 3. Combine both inequalities and clear denominators
  have h2M : (2 * (n₁ : ℝ) - ((k₁ : ℝ) - 1)) ^ (2 * k₁) = (2 : ℝ) ^ (2 * k₁) * M ^ (2 * k₁) := by
    rw [← mul_pow]
    congr 1
    dsimp [M]
    ring
  have hupper_cleared :
      (2 : ℝ) ^ (2 * k₁) * ((Nat.choose n₁ k₁ : ℝ) ^ 2 * (k₁.factorial : ℝ) ^ 2) <
        (2 * (n₁ : ℝ) - ((k₁ : ℝ) - 1)) ^ (2 * k₁) := by
    rw [h2M]
    have hcast : ((Nat.choose n₁ k₁ * k₁.factorial : ℕ) : ℝ) ^ 2 =
        (Nat.choose n₁ k₁ : ℝ) ^ 2 * (k₁.factorial : ℝ) ^ 2 := by
      push_cast; ring
    rw [← hcast]
    exact mul_lt_mul_of_pos_left hupper_sq (by positivity)
  have hlower_cleared :
      (n₂ : ℝ) ^ (2 * k₂) <
        (2 : ℝ) ^ k₂ * ((Nat.choose n₂ k₂ : ℝ) ^ 2 * (k₂.factorial : ℝ) ^ 2) := by
    have hpow_l : ((n₂ : ℝ) ^ 2 / 2) ^ k₂ = (n₂ : ℝ) ^ (2 * k₂) / (2 : ℝ) ^ k₂ := by
      rw [div_pow, ← pow_mul]
    rw [hpow_l] at hlower_sq
    have h2k2_pos : (0 : ℝ) < (2 : ℝ) ^ k₂ := by positivity
    have hmul := (div_lt_iff₀ h2k2_pos).mp hlower_sq
    have hcast : ((Nat.choose n₂ k₂ * k₂.factorial : ℕ) : ℝ) ^ 2 =
        (Nat.choose n₂ k₂ : ℝ) ^ 2 * (k₂.factorial : ℝ) ^ 2 := by
      push_cast; ring
    rw [hcast] at hmul
    rw [mul_comm _ ((2 : ℝ) ^ k₂)] at hmul
    exact hmul
  rw [hch] at hupper_cleared
  have hpos_left : 0 < (2 : ℝ) ^ (2 * k₁) * (k₁.factorial : ℝ) ^ 2 := by
    have hfac1 : (0 : ℝ) < (k₁.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k₁
    positivity
  have hpos_right : 0 < (2 : ℝ) ^ k₂ * (k₂.factorial : ℝ) ^ 2 := by
    have hfac2 : (0 : ℝ) < (k₂.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k₂
    positivity
  have hreal_final :
      (((2 ^ k₁ * k₁.factorial : ℕ) : ℝ) ^ 2) * (n₂ : ℝ) ^ (2 * k₂) <
        (2 : ℝ) ^ k₂ * (k₂.factorial : ℝ) ^ 2 * (2 * (n₁ : ℝ) - ((k₁ : ℝ) - 1)) ^ (2 * k₁) := by
    have hl_eq : (((2 ^ k₁ * k₁.factorial : ℕ) : ℝ) ^ 2) =
        (2 : ℝ) ^ (2 * k₁) * (k₁.factorial : ℝ) ^ 2 := by
      push_cast
      rw [mul_pow, ← pow_mul, Nat.mul_comm k₁ 2]
    rw [hl_eq]
    calc ((2 : ℝ) ^ (2 * k₁) * (k₁.factorial : ℝ) ^ 2) * (n₂ : ℝ) ^ (2 * k₂)
        < ((2 : ℝ) ^ (2 * k₁) * (k₁.factorial : ℝ) ^ 2) *
            ((2 : ℝ) ^ k₂ * ((Nat.choose n₂ k₂ : ℝ) ^ 2 * (k₂.factorial : ℝ) ^ 2)) :=
          mul_lt_mul_of_pos_left hlower_cleared hpos_left
      _ = ((2 : ℝ) ^ k₂ * (k₂.factorial : ℝ) ^ 2) *
            ((2 : ℝ) ^ (2 * k₁) * ((Nat.choose n₂ k₂ : ℝ) ^ 2 * (k₁.factorial : ℝ) ^ 2)) := by
          ring
      _ < ((2 : ℝ) ^ k₂ * (k₂.factorial : ℝ) ^ 2) *
            (2 * (n₁ : ℝ) - ((k₁ : ℝ) - 1)) ^ (2 * k₁) :=
          mul_lt_mul_of_pos_left hupper_cleared hpos_right
  exact_mod_cast hreal_final

end SingmasterMultiplicity
