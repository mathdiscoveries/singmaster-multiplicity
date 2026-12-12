/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SingmasterMultiplicity.Defs
public import SingmasterMultiplicity.Hardening

import Mathlib.Tactic

/-!
# Sanity, Definition-Mutation, & Hypothesis-Satisfiability Tests (`Sanity`) for `Challenge`

Concrete pure-kernel affirmative and negative tests exercising every non-`Prop` public definition
in `Challenge.lean` (all 14 definitions: `binomSolutions`, `binomMult`, `IsShiftSolution`,
`shiftPolyZ`, `shiftPolyC`, `pellM`, `pellK`, `W`, `numLg`, `wLo`, `wHi`, `fallingPoly`,
`fallingEvalR`, `pell24Pair`), plus canonical kernel-bound hypothesis-satisfiability witnesses (`∃ ..., True`)
for every binder-bearing compared theorem in `Challenge.lean` (omitting the cited external
compute-scale predicate `HighColCensus10Pow30` for the two `10 ^ 30` theorems).

Zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace SingmasterMultiplicity.Sanity

open Polynomial

/-! ## 1. Affirmative and Negative Definition Tests (All 14 Public Definitions) -/

theorem binomSolutions_affirmative : (78, 2) ∈ binomSolutions 3003 :=
  ⟨by decide, by decide, by decide⟩

theorem binomSolutions_negative : ¬ ((5, 2) ∈ binomSolutions 3003) := by
  rintro ⟨_, _, h⟩
  exact absurd h (by decide)

theorem binomMult_affirmative : binomMult 2 = 1 :=
  binomMult_two

theorem binomMult_negative : binomMult 2 ≠ 2 := by
  rw [binomMult_two]
  decide

theorem isShiftSolution_affirmative : IsShiftSolution 1 1 10 5 :=
  ⟨by decide, by decide, by decide⟩

theorem isShiftSolution_negative : ¬ IsShiftSolution 2 2 5 1 := by
  rintro ⟨_, _, h⟩
  exact absurd h (by decide)

theorem shiftPolyZ_affirmative : shiftPolyZ 1 1 10 5 = 0 := by
  rw [shiftPolyZ_one_one]
  norm_num

theorem shiftPolyZ_negative : shiftPolyZ 1 1 10 4 ≠ 0 := by
  rw [shiftPolyZ_one_one]
  norm_num

theorem shiftPolyC_affirmative : shiftPolyC 1 1 10 5 = 0 := by
  have h : shiftPolyC 1 1 10 5 = ((10 : ℂ) + 5) * (5 + 1) - 10 * (10 - 1) := by
    simp [shiftPolyC, Finset.prod_range_succ]
  rw [h]
  norm_num

theorem shiftPolyC_negative : shiftPolyC 1 1 10 4 ≠ 0 := by
  have h : shiftPolyC 1 1 10 4 = ((10 : ℂ) + 4) * (4 + 1) - 10 * (10 - 1) := by
    simp [shiftPolyC, Finset.prod_range_succ]
  rw [h]
  norm_num

theorem pellM_affirmative : pellM 1 = 10 := by
  decide

theorem pellM_negative : pellM 1 ≠ 11 := by
  decide

theorem pellK_affirmative : pellK 1 = 5 := by
  decide

theorem pellK_negative : pellK 1 ≠ 6 := by
  decide

theorem W_affirmative : W 1 10 5 = 0 := by
  decide

theorem W_negative : W 1 10 4 ≠ 0 := by
  decide

theorem numLg_affirmative : numLg 2 = -51 := by
  decide

theorem numLg_negative : numLg 2 ≠ 0 := by
  decide

theorem wLo_affirmative : wLo 2 = -5 := by
  decide

theorem wLo_negative : wLo 2 ≠ -4 := by
  decide

theorem wHi_affirmative : wHi 2 = -4 := by
  decide

theorem wHi_negative : wHi 2 ≠ -5 := by
  decide

theorem fallingPoly_affirmative : eval (3 : ℂ) (fallingPoly ℂ 2) = 6 := by
  unfold fallingPoly
  change eval (3 : ℂ) (∏ r ∈ Finset.range (0 + 1 + 1), (X - C (r : ℂ))) = 6
  simp only [Finset.prod_range_succ, Finset.prod_range_zero,
    eval_mul, eval_one, eval_sub, eval_X, eval_C]
  norm_num

theorem fallingPoly_negative : eval (3 : ℂ) (fallingPoly ℂ 2) ≠ 0 := by
  unfold fallingPoly
  change eval (3 : ℂ) (∏ r ∈ Finset.range (0 + 1 + 1), (X - C (r : ℂ))) ≠ 0
  simp only [Finset.prod_range_succ, Finset.prod_range_zero,
    eval_mul, eval_one, eval_sub, eval_X, eval_C]
  norm_num

theorem fallingEvalR_affirmative : fallingEvalR 3 4 = 24 := by
  unfold fallingEvalR
  change (∏ r ∈ Finset.range (0 + 1 + 1 + 1), ((4 : ℝ) - (r : ℝ))) = 24
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

theorem fallingEvalR_negative : fallingEvalR 3 4 ≠ 0 := by
  unfold fallingEvalR
  change (∏ r ∈ Finset.range (0 + 1 + 1 + 1), ((4 : ℝ) - (r : ℝ))) ≠ 0
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

theorem pell24Pair_affirmative : pell24Pair 3 = (71, 41) := by
  decide

theorem pell24Pair_negative : pell24Pair 3 ≠ (1, 1) := by
  decide

/-! ## 2. Hypothesis-Satisfiability Witnesses for All 55 Binder-Bearing Compared Theorems -/

theorem binomSolutions_finite_nonvacuous :
    ∃ (t : ℕ), True :=
  ⟨3003, trivial⟩

theorem isShiftSolution_iff_shiftPolyZ_nonvacuous :
    ∃ (d e m k : ℕ), True :=
  ⟨1, 1, 10, 5, trivial⟩

theorem shift_1_1_iff_pell_nonvacuous :
    ∃ (m k : ℕ), True :=
  ⟨10, 5, trivial⟩

theorem pell_isShiftSolution_1_1_nonvacuous :
    ∃ (j : ℕ), ∃ (_ : 1 ≤ j), True :=
  ⟨1, by decide, trivial⟩

theorem six_le_binomMult_pell_nonvacuous :
    ∃ (j : ℕ), ∃ (_ : 1 ≤ j), True :=
  ⟨1, by decide, trivial⟩

theorem shiftRatio_strictMono_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ e), ∃ (k m₁ m₂ : ℝ),
      ∃ (_ : 0 < k), ∃ (_ : ((d + e : ℕ) : ℝ) - 1 ≤ m₁), ∃ (_ : m₁ < m₂), True :=
  ⟨1, 1, by decide, 1, 2, 3, by norm_num, by norm_num, by norm_num, trivial⟩

theorem slope_complex_roots_simple_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), ∃ (z : ℂ),
      ∃ (_ : z ^ (d + e) = (z + 1) ^ d), True := by
  obtain ⟨θ, ⟨_, hroot⟩, _⟩ := exists_unique_pos_slope (d := 1) (e := 1) (by decide) (by decide)
  refine ⟨1, 1, by decide, by decide, (θ : ℂ), ?_, trivial⟩
  have hcast : ((θ ^ (1 + 1) : ℝ) : ℂ) = (((θ + 1) ^ 1 : ℝ) : ℂ) :=
    congrArg (fun r : ℝ => (r : ℂ)) hroot
  push_cast at hcast
  exact hcast

theorem exists_unique_gt_one_slope_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), True :=
  ⟨1, 1, by decide, by decide, trivial⟩

theorem exists_unique_pos_slope_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), True :=
  ⟨1, 1, by decide, by decide, trivial⟩

theorem slope_no_rational_root_rat_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), ∃ (q : ℚ), True :=
  ⟨1, 1, by decide, by decide, 2, trivial⟩

theorem slope_root_irrational_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), ∃ (θ : ℝ),
      ∃ (_ : 0 < θ), ∃ (_ : θ ^ (d + e) = (θ + 1) ^ d), True := by
  obtain ⟨θ, ⟨hθ, hroot⟩, _⟩ := exists_unique_pos_slope (d := 1) (e := 1) (by decide) (by decide)
  exact ⟨1, 1, by decide, by decide, θ, hθ, hroot, trivial⟩

theorem shift_curve_no_vertical_line_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ e), ∃ (c : ℂ), True :=
  ⟨1, 1, by decide, 0, trivial⟩

theorem shift_curve_no_sloped_line_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), ∃ (θ α : ℂ), True :=
  ⟨1, 1, by decide, by decide, 0, 0, trivial⟩

theorem shift_curve_no_polynomial_parametrization_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), ∃ (m k : ℂ[X]),
      ∃ (_ : m.natDegree ≠ 0 ∨ k.natDegree ≠ 0), True :=
  ⟨1, 1, by decide, by decide, X, 0, Or.inl (by rw [natDegree_X]; decide), trivial⟩

theorem slope_root_diag_eq_goldenRatio_nonvacuous :
    ∃ (g : ℕ), ∃ (_ : 1 ≤ g), ∃ (θ : ℝ),
      ∃ (_ : 0 < θ), ∃ (_ : θ ^ (g + g) = (θ + 1) ^ g), True := by
  obtain ⟨θ, ⟨hθ, hroot⟩, _⟩ := exists_unique_pos_slope (d := 1) (e := 1) (by decide) (by decide)
  exact ⟨1, by decide, θ, hθ, hroot, trivial⟩

theorem slope_root_quadratic_iff_diag_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), ∃ (θ : ℝ),
      ∃ (_ : 0 < θ), ∃ (_ : θ ^ (d + e) = (θ + 1) ^ d), True :=
  slope_root_irrational_nonvacuous

theorem slope_root_quadratic_iff_eq_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), ∃ (θ : ℝ),
      ∃ (_ : 0 < θ), ∃ (_ : θ ^ (d + e) = (θ + 1) ^ d), True :=
  slope_root_irrational_nonvacuous

theorem slope_root_three_le_finrank_of_ne_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), ∃ (_ : d ≠ e), ∃ (θ : ℝ),
      ∃ (_ : 0 < θ), ∃ (_ : θ ^ (d + e) = (θ + 1) ^ d), True := by
  obtain ⟨θ, ⟨hθ, hroot⟩, _⟩ := exists_unique_pos_slope (d := 1) (e := 2) (by decide) (by decide)
  exact ⟨1, 2, by decide, by decide, by decide, θ, hθ, hroot, trivial⟩

theorem W_one_eq_zero_iff_shift_1_1_nonvacuous :
    ∃ (m k : ℕ), ∃ (_ : 1 ≤ k), ∃ (_ : 2 ≤ m), True :=
  ⟨10, 5, by decide, by decide, trivial⟩

theorem twelve_mul_wLo_le_and_wHi_gap_nonvacuous :
    ∃ (g : ℕ), True :=
  ⟨2, trivial⟩

theorem diagonal_runge_no_solution_above_cutoff_nonvacuous :
    ∃ (g m k : ℕ), ∃ (_ : 2 ≤ g), ∃ (_ : 5 * g ^ 3 ≤ k ∨ 16 * g ^ 3 ≤ m), True :=
  ⟨2, 0, 40, by decide, Or.inl (by decide), trivial⟩

theorem diagonal_runge_finite_all_g_nonvacuous :
    ∃ (g : ℕ), ∃ (_ : 2 ≤ g), True :=
  ⟨2, by decide, trivial⟩

theorem diagonal_shift_infinite_iff_eq_one_nonvacuous :
    ∃ (g : ℕ), ∃ (_ : 1 ≤ g), True :=
  ⟨1, by decide, trivial⟩

theorem unique_quadratic_slope_infinite_shift_root_nonvacuous :
    ∃ (d e : ℕ), ∃ (_ : 1 ≤ d), ∃ (_ : 1 ≤ e), True :=
  ⟨1, 1, by decide, by decide, trivial⟩

theorem diagonal_shift_empty_2_to_10_nonvacuous :
    ∃ (g m k : ℕ), ∃ (_ : 2 ≤ g), ∃ (_ : g ≤ 10), True :=
  ⟨2, 4, 1, by decide, by decide, trivial⟩

theorem diagonal_col_empty_of_degree_jump_nonvacuous :
    ∃ (g k m : ℕ), ∃ (_ : 1 ≤ k), ∃ (_ : (k + 1) * 2 ^ k - k ≤ g), True :=
  ⟨3, 1, 6, by decide, by decide, trivial⟩

theorem diagonal_col1_empty_all_g_nonvacuous :
    ∃ (g m : ℕ), ∃ (_ : 2 ≤ g), True :=
  ⟨2, 4, by decide, trivial⟩

theorem diagonal_col2_empty_all_g_nonvacuous :
    ∃ (g m : ℕ), ∃ (_ : 2 ≤ g), True :=
  ⟨2, 4, by decide, trivial⟩

theorem complex_crit_fallingPoly_real_interval_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 2 ≤ k), ∃ (z : ℂ),
      ∃ (_ : eval z (derivative (fallingPoly ℂ k)) = 0), True := by
  obtain ⟨ξ, _, _, hξ⟩ := exists_real_crit_in_unit_interval (k := 2) (j := 0) (by decide)
  refine ⟨2, by decide, (ξ : ℂ), ?_, trivial⟩
  have hmap : derivative (fallingPoly ℂ 2) =
      (derivative (fallingPoly ℝ 2)).map Complex.ofRealHom := by
    rw [← map_fallingPoly Complex.ofRealHom 2, derivative_map]
  rw [hmap, eval_map, show (ξ : ℂ) = Complex.ofRealHom ξ from rfl, eval₂_at_apply, hξ, map_zero]

theorem fallingEvalR_abs_lt_of_mem_Ioo_nonvacuous :
    ∃ (k j : ℕ), ∃ (_ : 3 ≤ k), ∃ (_ : j + 1 < k), ∃ (x : ℝ),
      ∃ (_ : (j : ℝ) < x), ∃ (_ : x < (j : ℝ) + 1), True :=
  ⟨3, 0, by decide, by decide, (1 : ℝ) / 2, by norm_num, by norm_num, trivial⟩

theorem X_k_2_affine_smooth_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 3 ≤ k), ∃ (x n : ℂ),
      ∃ (_ : (2 * x - 1) ^ 2 * (k.factorial : ℂ) =
        8 * eval n (fallingPoly ℂ k) + (k.factorial : ℂ)), True := by
  refine ⟨3, by decide, 1, 0, ?_, trivial⟩
  have h0 : eval (0 : ℂ) (fallingPoly ℂ 3) = 0 := by
    simp only [fallingPoly, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by decide)) (by simp)
  rw [h0]
  ring

theorem X_k_3_affine_smooth_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 4 ≤ k), ∃ (x n : ℂ),
      ∃ (_ : ((x - 1) ^ 3 - (x - 1)) * (k.factorial : ℂ) =
        6 * eval n (fallingPoly ℂ k)), True := by
  refine ⟨4, by decide, 1, 0, ?_, trivial⟩
  have h0 : eval (0 : ℂ) (fallingPoly ℂ 4) = 0 := by
    simp only [fallingPoly, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by decide)) (by simp)
  rw [h0]
  ring

theorem squarefree_eight_mul_fallingPoly_add_factorial_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 3 ≤ k), True :=
  ⟨3, by decide, trivial⟩

theorem X_k_2_irreducible_over_polyC_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 3 ≤ k), True :=
  ⟨3, by decide, trivial⟩

theorem no_poly_cubic_eq_fallingPoly_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 4 ≤ k), ∃ (h : ℂ[X]), True :=
  ⟨4, by decide, X, trivial⟩

theorem X_k_3_irreducible_over_polyC_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 4 ≤ k), True :=
  ⟨4, by decide, trivial⟩

theorem two_pow_lt_pell_binom_nonvacuous :
    ∃ (j : ℕ), ∃ (_ : 1 ≤ j), True :=
  ⟨1, by decide, trivial⟩

theorem no_exp_bounded_col_hit_pell_nonvacuous :
    ∃ (r : ℕ), ∃ (x : ℕ → ℕ), ∃ (C A : ℕ), ∃ (_ : ∀ j : ℕ, x j ≤ C * A ^ j), True :=
  ⟨2, fun _ => 0, 1, 1, fun _ => Nat.zero_le _, trivial⟩

theorem no_root_mod_prime_of_frobenius_bezout_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f u v : Polynomial (ZMod p)),
      ∃ (_ : u * f + v * (X ^ p - X) = 1) (x : ZMod p), True := by
  refine ⟨2, ⟨Nat.prime_two⟩, X ^ 2 + X + 1, 1, 1, ?_, 0, trivial⟩
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat C 2, h2z, map_zero]
  linear_combination X ^ 2 * h2

theorem pell_binom_not_col2_to_col6_le_14_nonvacuous :
    ∃ (i r : ℕ), ∃ (_ : 2 ≤ i), ∃ (_ : i ≤ 14), ∃ (_ : 2 ≤ r), ∃ (_ : r ≤ 6), ∃ (x : ℕ), True :=
  ⟨11, 2, by decide, by decide, by decide, by decide, 4, trivial⟩

theorem pell_binom_not_col2_to_col6_ext_le_500_nonvacuous :
    ∃ (i r : ℕ), ∃ (_ : (i, r) ∈ [ (16, 2), (16, 4), (16, 5), (17, 3), (17, 4), (17, 5), (17, 6),
      (19, 3), (19, 6), (20, 2), (20, 3), (20, 4), (20, 6),
      (21, 2), (21, 3), (21, 4), (21, 6), (22, 2), (22, 4), (22, 5),
      (23, 3), (23, 4), (23, 5), (23, 6), (27, 2), (27, 4), (27, 6) ]), ∃ (x : ℕ), True :=
  ⟨16, 2, by decide, 4, trivial⟩

theorem col2_iff_sq_nonvacuous :
    ∃ (n t : ℕ), ∃ (_ : 2 ≤ n), True :=
  ⟨4, 6, by decide, trivial⟩

theorem col3_iff_falling_nonvacuous :
    ∃ (n t : ℕ), ∃ (_ : 3 ≤ n), True :=
  ⟨6, 20, by decide, trivial⟩

theorem col4_iff_double_sq_nonvacuous :
    ∃ (n t : ℕ), ∃ (_ : 4 ≤ n), True :=
  ⟨8, 70, by decide, trivial⟩

theorem col_le_51_of_choose_le_10_pow_30_nonvacuous :
    ∃ (n k : ℕ), ∃ (_ : 2 * k ≤ n), ∃ (_ : Nat.choose n k ≤ 10 ^ 30), True := by
  refine ⟨4, 2, by decide, ?_, trivial⟩
  have h42 : Nat.choose 4 2 = 6 := by decide
  rw [h42]
  norm_num

theorem three_left_cols_of_binomMult_ge_seven_nonvacuous :
    ∃ (t : ℕ), ∃ (_ : 7 ≤ binomMult t), True :=
  ⟨3003, by rw [binomMult_3003]; omega, trivial⟩

theorem pell24_complete_nonvacuous :
    ∃ (u s : ℕ), ∃ (_ : 1 ≤ u), ∃ (_ : 1 ≤ s), ∃ (_ : (u : ℤ) ^ 2 - 3 * (s : ℤ) ^ 2 = -2), True :=
  ⟨1, 1, by decide, by decide, by norm_num, trivial⟩

theorem col2_eq_col4_unique_le_10_pow_100_nonvacuous :
    ∃ (x z t : ℕ), ∃ (_ : 4 ≤ x), ∃ (_ : 8 ≤ z),
      ∃ (_ : Nat.choose x 2 = t), ∃ (_ : Nat.choose z 4 = t), ∃ (_ : t ≤ 10 ^ 100), True :=
  ⟨21, 10, 210, by decide, by decide, by decide, by decide, by norm_num, trivial⟩

theorem no_col234_triple_up_to_10_pow_100_nonvacuous :
    ∃ (x y z t : ℕ), ∃ (_ : 4 ≤ x), ∃ (_ : 6 ≤ y), ∃ (_ : 8 ≤ z), ∃ (_ : t ≤ 10 ^ 100), True :=
  ⟨4, 6, 8, 210, by decide, by decide, by decide, by norm_num, trivial⟩

theorem binomMult_le_six_of_le_million_nonvacuous :
    ∃ (t : ℕ), ∃ (_ : 2 ≤ t), ∃ (_ : t ≠ 3003), ∃ (_ : t ≤ 10 ^ 6), True :=
  ⟨120, by decide, by decide, by decide, trivial⟩

theorem unique_mult_ge_seven_le_million_nonvacuous :
    ∃ (t : ℕ), ∃ (_ : 2 ≤ t), ∃ (_ : t ≤ 10 ^ 6), True :=
  ⟨3003, by decide, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for `binomMult_le_six_to_10_pow_30` (omitting cited external
compute-scale hypothesis `HighColCensus10Pow30`). -/
theorem binomMult_le_six_to_10_pow_30_nonvacuous :
    ∃ (t : ℕ), ∃ (_ : 2 ≤ t), ∃ (_ : t ≠ 3003), ∃ (_ : t ≤ 10 ^ 30), True :=
  ⟨120, by decide, by decide, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `unique_mult_ge_seven_to_10_pow_30` (omitting cited external
compute-scale hypothesis `HighColCensus10Pow30`). -/
theorem unique_mult_ge_seven_to_10_pow_30_nonvacuous :
    ∃ (t : ℕ), ∃ (_ : 2 ≤ t), ∃ (_ : t ≤ 10 ^ 30), True :=
  ⟨3003, by decide, by norm_num, trivial⟩

theorem prong3_archimedean_shift_sandwich_nonvacuous :
    ∃ (n₁ k₁ n₂ k₂ : ℕ), ∃ (_ : 1 ≤ k₁), ∃ (_ : k₁ < k₂), ∃ (_ : 2 * k₂ ≤ n₂),
      ∃ (_ : Nat.choose n₁ k₁ = Nat.choose n₂ k₂), True :=
  ⟨78, 2, 15, 5, by decide, by decide, by decide, by decide, trivial⟩

theorem prong3_superlinear_row_blowup_nonvacuous :
    ∃ (n₁ k₁ n₂ k₂ : ℕ), ∃ (_ : 2 ≤ k₁), ∃ (_ : k₁ < k₂), ∃ (_ : 2 * k₂ ≤ n₂),
      ∃ (_ : Nat.choose n₁ k₁ = Nat.choose n₂ k₂), True :=
  ⟨78, 2, 15, 5, by decide, by decide, by decide, by decide, trivial⟩

end SingmasterMultiplicity.Sanity
