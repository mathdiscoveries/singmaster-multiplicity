/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Prime.Factorial
public import SingmasterMultiplicity.Defs
public import SingmasterMultiplicity.DiagonalRunge

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Prong 1B Curve Smoothness & Column Exclusions, Prong 3 Rigidity, & Prong 2 `N(t) ≤ 6` Cap

Formalizes affine smoothness of `X_{k,2}` and `X_{k,3}`, carry-first Lucas exclusions,
`ℤ[√3]` descent, the `N(t) ≤ 6` multiplicity cap, and archimedean shift rigidity:

1. **Rolle Critical-Value Bounds & Affine Smoothness of `X_{k,2}` (`k ≥ 3`) and
   `X_{k,3}` (`k ≥ 4`) over `ℂ`:**
   - Every complex root `z ∈ ℂ` of `P'_k(z) = 0` (`P_k(X) = ∏_{r=0}^{k-1} (X - r)`) is real and
     lies in an open unit interval `(j, j + 1)` (`0 ≤ j < k - 1`) with
     `|P_k(z)| < (k - 1)! / 4` (`k ≥ 3`);
   - Unconditional affine smoothness (non-vanishing Jacobian over `ℂ²`) of
     `X_{k,2} : (2x - 1)^2 * k! = 8 * P_k(n) + k!` for **every `k ≥ 3`** (`X_k_2_affine_smooth`)
     and `X_{k,3} : ((x - 1)^3 - (x - 1)) * k! = 6 * P_k(n)` for **every `k ≥ 4`**
     (`X_k_3_affine_smooth`).
2. **Prong 1B — Doubly-Exponential Growth & Carry-First Lucas Column Exclusions (`2 ≤ i ≤ 10`):**
   - `2 ^ pellK j < Nat.choose (pellM j + pellK j) (pellK j)` for all `j ≥ 1`;
   - Verified Lucas-congruence witness checker (`lucas_witness_excludes_column`), discharging all
     45 pairs `2 ≤ i ≤ 10`, `r ∈ {2, 3, 4, 5, 6}` unconditionally in the kernel (`C(n_{10}, k_{10}) = C(507,544,127, 193,864,605)` exceeds
     `1.3 × 10^8` decimal digits; zero `native_decide`).
3. **Prong 3 — Explicit All-`t` Archimedean Row-Drop & Polynomial Shift Sandwich (`Theorem 3.3(1)`):**
   - For any two left-half representations `2 ≤ k₁ < k₂ ≤ n₂ / 2` of `t`, `n₂ < n₁` and both
     polynomial shift bounds `(n₂ - k₂ + 1)^{d+e} ≤ n₁^d * k₂^e` and
     `(n₂ + 1)^d * (k₁ + 1)^e ≤ (n₁ - k₁)^{d+e}` hold unconditionally.
4. **Prong 2 — Left-Half Multiplicity Bound, Exact Column Tests, & Complete `ℤ[√3]` Pell Descent
   for `C(x, 2) = C(z, 4)` up to `10^{100}` (`Lemma 3.1`):**
   - `binomMult t ≤ 2 + 2 * (leftInteriorCols t).card`, forcing `≥ 3` distinct left-half columns
     `2 ≤ k₁ < k₂ < k₃` whenever `7 ≤ binomMult t`;
   - Exact algebraic characterizations of columns `k = 2`, `k = 3`, `k = 4`, and
     `10 ^ 30 < Nat.choose 104 52`, so among left-half pairs with `5 ≤ k` and `Nat.choose n k ≤ 10 ^ 30` we have `k ≤ 51`;
   - Complete integer Pell descent proving `(u_m, s_m)` exhausts the positive-integer solutions of
     `u^2 - 3*s^2 = -2`, combined with monotonicity reducing `t ≤ 10 ^ 100` to Pell indices
     `0 ≤ j ≤ 88` and the kernel `decide` square check `checkPell24Le88_true` over indices `0–88`,
     certifying **unconditionally in the kernel** that `t = 210` (`C(21, 2) = C(10, 4)`) is the
     **unique** `C(x, 2) = C(z, 4)` (`x ≥ 4, z ≥ 8`) collision across all `t ≤ 10 ^ 100`.
5. **Prong 2 — Zero-Float Multiplicity Cap Soundness (`zero_float_mult_cap_sound` to `10^{30}`) &
   Unconditional In-Kernel `N(t) ≤ 6` for `t ≤ 1,000,000` (`t ≠ 3003`):**
   - Transparent finite high-column sieve soundness theorem `zero_float_mult_cap_sound` +
     `zero_float_mult_cap_10_pow_30`, plus unconditional kernel verification of all 88 `k ≥ 5`
     pairs up to `10 ^ 6` proving `binomMult t ≤ 6` for all `2 ≤ t ≤ 10 ^ 6` with `t ≠ 3003`.
-/

@[expose] public section

namespace SingmasterMultiplicity

open Polynomial

/-! ## 1. Prong 1B: Rolle Critical-Value Bounds & Affine Smoothness of `X_{k,2}` and `X_{k,3}` -/

lemma aeval_fallingPoly_real (k : ℕ) (x : ℝ) :
    aeval x (fallingPoly ℝ k) = fallingEvalR k x := by
  simp [fallingPoly, fallingEvalR]

lemma map_fallingPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (fallingPoly R k).map f = fallingPoly S k := by
  simp [fallingPoly, Polynomial.map_prod]

lemma fallingPoly_monic (R : Type*) [CommRing R] (k : ℕ) :
    (fallingPoly R k).Monic :=
  monic_prod_of_monic _ _ (fun r _ => monic_X_sub_C (r : R))

lemma fallingPoly_natDegree (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    (fallingPoly R k).natDegree = k := by
  induction k with
  | zero => simp [fallingPoly]
  | succ n ih =>
    have hstep : fallingPoly R (n + 1) = fallingPoly R n * (X - C (n : R)) := by
      simp only [fallingPoly, Finset.prod_range_succ]
    rw [hstep, (fallingPoly_monic R n).natDegree_mul (monic_X_sub_C (n : R)), ih,
      natDegree_X_sub_C]

lemma derivative_fallingPoly_natDegree (R : Type*) [CommRing R] [CharZero R]
    {k : ℕ} (hk : 1 ≤ k) :
    (derivative (fallingPoly R k)).natDegree = k - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change (derivative (fallingPoly R (m + 1))).natDegree = m
  have hm := fallingPoly_monic R (m + 1)
  have hd := fallingPoly_natDegree R (m + 1)
  have hlead : (fallingPoly R (m + 1)).coeff (m + 1) = 1 := by
    have hlc := hm.leadingCoeff
    rwa [leadingCoeff, hd] at hlc
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · have hlt : (derivative (fallingPoly R (m + 1))).natDegree <
        (fallingPoly R (m + 1)).natDegree :=
      natDegree_derivative_lt (by rw [hd]; omega)
    omega
  · rw [coeff_derivative, hlead, one_mul, ← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (by omega)

lemma derivative_fallingPoly_ne_zero (R : Type*) [CommRing R] [CharZero R]
    {k : ℕ} (hk : 1 ≤ k) :
    derivative (fallingPoly R k) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro h0
  have hcoeff : (derivative (fallingPoly R (m + 1))).coeff m = 0 := by simp [h0]
  have hm := fallingPoly_monic R (m + 1)
  have hd := fallingPoly_natDegree R (m + 1)
  have hlead : (fallingPoly R (m + 1)).coeff (m + 1) = 1 := by
    have hlc := hm.leadingCoeff
    rwa [leadingCoeff, hd] at hlc
  rw [coeff_derivative, hlead, one_mul, ← Nat.cast_add_one] at hcoeff
  exact Nat.cast_ne_zero.mpr (by omega) hcoeff

/-- Rolle's theorem on `[j, j + 1]` (`0 ≤ j < k - 1`): there exists `ξ ∈ (j, j + 1)` with
`eval ξ (derivative (fallingPoly ℝ k)) = 0`. -/
lemma exists_real_crit_in_unit_interval {k j : ℕ} (hj : j + 1 < k) :
    ∃ ξ : ℝ, (j : ℝ) < ξ ∧ ξ < (j : ℝ) + 1 ∧
      eval ξ (derivative (fallingPoly ℝ k)) = 0 := by
  let f : ℝ → ℝ := fun x => eval x (fallingPoly ℝ k)
  have hfj : f (j : ℝ) = 0 := by
    simp only [f, fallingPoly, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _)
  have hfj1 : f ((j : ℝ) + 1) = 0 := by
    simp only [f, fallingPoly, eval_prod, eval_sub, eval_X, eval_C]
    refine Finset.prod_eq_zero (i := j + 1) (Finset.mem_range.mpr hj) ?_
    push_cast; ring
  have hcont : ContinuousOn f (Set.Icc (j : ℝ) ((j : ℝ) + 1)) :=
    (fallingPoly ℝ k).continuous.continuousOn
  obtain ⟨ξ, ⟨h1, h2⟩, hderiv⟩ :=
    exists_deriv_eq_zero (by linarith : (j : ℝ) < (j : ℝ) + 1) hcont (hfj.trans hfj1.symm)
  rw [(fallingPoly ℝ k).deriv] at hderiv
  exact ⟨ξ, h1, h2, hderiv⟩

/-- Every complex critical point `z ∈ ℂ` of `fallingPoly ℂ k` (`k ≥ 2`) is real and lies in
`(j, j + 1)` for some `0 ≤ j < k - 1`. -/
theorem complex_crit_fallingPoly_real_interval {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : eval z (derivative (fallingPoly ℂ k)) = 0) :
    ∃ (j : ℕ) (ξ : ℝ), j + 1 < k ∧ (j : ℝ) < ξ ∧ ξ < (j : ℝ) + 1 ∧ z = (ξ : ℂ) := by
  -- Choose one Rolle root ξ_i ∈ (i, i + 1) for each i : Fin (k - 1)
  have hex : ∀ i : Fin (k - 1), ∃ ξ : ℝ,
      (i.1 : ℝ) < ξ ∧ ξ < (i.1 : ℝ) + 1 ∧ eval ξ (derivative (fallingPoly ℝ k)) = 0 :=
    fun i => exists_real_crit_in_unit_interval (by omega)
  choose ξ hξ_lo hξ_hi hξ_root using hex
  -- Embed Fin (k - 1) into roots.toFinset of derivative (fallingPoly ℂ k)
  set P' := derivative (fallingPoly ℂ k)
  have hP'_ne : P' ≠ 0 := derivative_fallingPoly_ne_zero ℂ (by omega)
  have hP'_deg : P'.natDegree = k - 1 := derivative_fallingPoly_natDegree ℂ (by omega)
  let emb : Fin (k - 1) → ℂ := fun i => (ξ i : ℂ)
  have hemb_inj : Function.Injective emb := by
    intro i₁ i₂ heq
    have hreal : ξ i₁ = ξ i₂ := Complex.ofReal_injective heq
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq_val | hgt
    · have hle : (i₁.1 : ℝ) + 1 ≤ (i₂.1 : ℝ) := by
        have : i₁.1 + 1 ≤ i₂.1 := hlt
        exact_mod_cast this
      linarith [hξ_hi i₁, hξ_lo i₂]
    · exact Fin.ext heq_val
    · have hle : (i₂.1 : ℝ) + 1 ≤ (i₁.1 : ℝ) := by
        have : i₂.1 + 1 ≤ i₁.1 := hgt
        exact_mod_cast this
      linarith [hξ_hi i₂, hξ_lo i₁]
  have hemb_mem : ∀ i : Fin (k - 1), emb i ∈ P'.roots.toFinset := by
    intro i
    rw [Multiset.mem_toFinset, mem_roots hP'_ne, IsRoot.def]
    have hmap : P' = (derivative (fallingPoly ℝ k)).map (Complex.ofRealHom) := by
      dsimp [P']
      rw [← map_fallingPoly Complex.ofRealHom k, derivative_map]
    rw [hmap, eval_map, show emb i = Complex.ofRealHom (ξ i) from rfl,
      eval₂_at_apply, hξ_root i, map_zero]
  let S : Finset ℂ := Finset.univ.image emb
  have hS_sub : S ⊆ P'.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact hemb_mem i
  have hS_card : S.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
  have hroots_card_le : P'.roots.toFinset.card ≤ k - 1 := by
    calc
      P'.roots.toFinset.card ≤ P'.roots.card := Multiset.toFinset_card_le _
      _ ≤ P'.natDegree := card_roots' P'
      _ = k - 1 := hP'_deg
  have hS_eq : S = P'.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hz_mem : z ∈ P'.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP'_ne, IsRoot.def]
    exact hz
  rw [← hS_eq] at hz_mem
  rcases Finset.mem_image.mp hz_mem with ⟨i, _, rfl⟩
  exact ⟨i.1, ξ i, by omega, hξ_lo i, hξ_hi i, rfl⟩

lemma prod_range_sub_add_one_eq_fac (j : ℕ) :
    (∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + 1)) = ((j + 1).factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    push_cast
    have hshift :
        (∏ k_1 ∈ Finset.range m, ((m : ℝ) + 1 - ((k_1 : ℝ) + 1) + 1)) =
          ∏ k_1 ∈ Finset.range m, ((m : ℝ) - (k_1 : ℝ) + 1) :=
      Finset.prod_congr rfl (fun _ _ => by ring)
    rw [hshift, ih, Nat.factorial_succ (m + 1)]
    push_cast; ring

lemma prod_range_add_two_eq_fac (m : ℕ) :
    (∏ s ∈ Finset.range m, ((s : ℝ) + 2)) = ((m + 1).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n + 1)]
    push_cast; ring

lemma factorial_eq_mul_pred {k : ℕ} (hk : 1 ≤ k) :
    k.factorial = k * (k - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [Nat.factorial_succ]

/-- Exact Rolle critical-value bound:
for `k ≥ 3`, `j + 1 < k`, and `j < x < j + 1`, `|fallingEvalR k x| < (k - 1)! / 4`. -/
theorem fallingEvalR_abs_lt_of_mem_Ioo {k j : ℕ} (hk : 3 ≤ k) (hj : j + 1 < k)
    {x : ℝ} (hlo : (j : ℝ) < x) (hhi : x < (j : ℝ) + 1) :
    |fallingEvalR k x| < ((k - 1).factorial : ℝ) / 4 := by
  set θ : ℝ := x - (j : ℝ)
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hx_eq : x = (j : ℝ) + θ := by dsimp [θ]; ring
  have hk_split : k = (j + 2) + (k - j - 2) := by omega
  have habs_eq :
      |fallingEvalR k x| =
        (∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ)) *
          (θ * (1 - θ)) *
          (∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2 - θ)) := by
    conv_lhs =>
      rw [fallingEvalR, Finset.abs_prod, hk_split, Finset.prod_range_add,
        Finset.prod_range_succ, Finset.prod_range_succ]
    have hp1 : (∏ r ∈ Finset.range j, |x - (r : ℝ)|) =
        ∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ) := by
      refine Finset.prod_congr rfl (fun r hr => ?_)
      have hr_lt : (r : ℝ) < (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
      rw [hx_eq, show (j : ℝ) + θ - (r : ℝ) = (j : ℝ) - (r : ℝ) + θ by ring,
        abs_of_pos (by linarith)]
    have hp_j : |x - (j : ℝ)| = θ := by
      rw [hx_eq, add_sub_cancel_left, abs_of_pos hθ0]
    have hp_j1 : |x - ((j + 1 : ℕ) : ℝ)| = 1 - θ := by
      push_cast
      rw [hx_eq, show (j : ℝ) + θ - ((j : ℝ) + 1) = -(1 - θ) by ring, abs_neg,
        abs_of_pos (by linarith)]
    have hp2 : (∏ s ∈ Finset.range (k - j - 2), |x - ((j + 2 + s : ℕ) : ℝ)|) =
        ∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2 - θ) := by
      refine Finset.prod_congr rfl (fun s _ => ?_)
      push_cast
      rw [hx_eq, show (j : ℝ) + θ - ((j : ℝ) + 2 + (s : ℝ)) = -((s : ℝ) + 2 - θ) by ring,
        abs_neg, abs_of_pos (by linarith)]
    rw [hp1, hp_j, hp_j1, hp2]
    ring
  rw [habs_eq]
  have hmid : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * θ - 1)]
  have hmid_pos : 0 < θ * (1 - θ) := mul_pos hθ0 (by linarith)
  have hhead_fact : (∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + 1)) =
      ((j + 1).factorial : ℝ) := prod_range_sub_add_one_eq_fac j
  have htail_fact : (∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2)) =
      ((k - j - 1).factorial : ℝ) := by
    rw [prod_range_add_two_eq_fac (k - j - 2), show k - j - 2 + 1 = k - j - 1 by omega]
  have hhead_le : (∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ)) ≤ ((j + 1).factorial : ℝ) := by
    rw [← hhead_fact]
    refine prod_le_prod_of_nonneg (Finset.range j) ?_ ?_
    · intro r hr
      have hr_lt : (r : ℝ) < (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
      linarith
    · intro _ _; linarith
  have htail_le : (∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2 - θ)) ≤
      ((k - j - 1).factorial : ℝ) := by
    rw [← htail_fact]
    exact prod_le_prod_of_nonneg (Finset.range (k - j - 2))
      (fun _ _ => by linarith) (fun _ _ => by linarith)
  have hhead_pos : 0 < ∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ) := by
    refine Finset.prod_pos (fun r hr => ?_)
    have hr_lt : (r : ℝ) < (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
    linarith
  have htail_pos : 0 < ∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2 - θ) :=
    Finset.prod_pos (fun _ _ => by linarith)
  have hprod_strict :
      (∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ)) *
          (∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2 - θ)) <
        ((j + 1).factorial : ℝ) * ((k - j - 1).factorial : ℝ) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have htail_lt :
          (∏ s ∈ Finset.range (k - 0 - 2), ((s : ℝ) + 2 - θ)) <
            ((k - 0 - 1).factorial : ℝ) := by
        rw [← htail_fact]
        exact prod_range_lt_prod_range_of_pos (by omega)
          (fun _ _ => by linarith) (fun _ _ => by linarith)
      simp only [Finset.range_zero, Finset.prod_empty, one_mul, Nat.zero_add, Nat.factorial_one,
        Nat.cast_one]
      exact htail_lt
    · have hhead_lt :
          (∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ)) < ((j + 1).factorial : ℝ) := by
        rw [← hhead_fact]
        refine prod_range_lt_prod_range_of_pos hj_pos (fun r hr => ?_) (fun _ _ => by linarith)
        have hr_lt : (r : ℝ) < (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
        linarith
      have hf2_pos : (0 : ℝ) < ((k - j - 1).factorial : ℝ) := by positivity
      calc
        (∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ)) *
            (∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2 - θ))
          ≤ (∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ)) * ((k - j - 1).factorial : ℝ) :=
            mul_le_mul_of_nonneg_left htail_le (le_of_lt hhead_pos)
        _ < ((j + 1).factorial : ℝ) * ((k - j - 1).factorial : ℝ) :=
            mul_lt_mul_of_pos_right hhead_lt hf2_pos
  have hfac_le : ((j + 1).factorial : ℝ) * ((k - j - 1).factorial : ℝ) ≤
      ((k - 1).factorial : ℝ) := by
    have hch_id := Nat.choose_mul_factorial_mul_factorial (n := k) (k := j + 1) (by omega)
    have hsub_eq : k - (j + 1) = k - j - 1 := by omega
    rw [hsub_eq] at hch_id
    have hk_le_ch : k ≤ Nat.choose k (j + 1) := le_choose_of_interior (by omega) (by omega)
    have hk_fac : k.factorial = k * (k - 1).factorial := factorial_eq_mul_pred (by omega)
    have hmul_nat : (j + 1).factorial * (k - j - 1).factorial * k ≤ k * (k - 1).factorial := by
      calc
        (j + 1).factorial * (k - j - 1).factorial * k
          ≤ (j + 1).factorial * (k - j - 1).factorial * Nat.choose k (j + 1) :=
            Nat.mul_le_mul_left _ hk_le_ch
        _ = Nat.choose k (j + 1) * (j + 1).factorial * (k - j - 1).factorial := by ring
        _ = k.factorial := hch_id
        _ = k * (k - 1).factorial := hk_fac
    have hle_nat : (j + 1).factorial * (k - j - 1).factorial ≤ (k - 1).factorial := by
      rw [Nat.mul_comm k] at hmul_nat
      exact Nat.le_of_mul_le_mul_right hmul_nat (by omega)
    exact_mod_cast hle_nat
  calc
    (∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ)) * (θ * (1 - θ)) *
        (∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2 - θ))
      = ((∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ)) *
          (∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2 - θ))) * (θ * (1 - θ)) := by ring
    _ ≤ ((∏ r ∈ Finset.range j, ((j : ℝ) - (r : ℝ) + θ)) *
          (∏ s ∈ Finset.range (k - j - 2), ((s : ℝ) + 2 - θ))) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hmid (mul_nonneg (le_of_lt hhead_pos) (le_of_lt htail_pos))
    _ < (((j + 1).factorial : ℝ) * ((k - j - 1).factorial : ℝ)) * (1 / 4) :=
        mul_lt_mul_of_pos_right hprod_strict (by norm_num)
    _ ≤ ((k - 1).factorial : ℝ) * (1 / 4) :=
        mul_le_mul_of_nonneg_right hfac_le (by norm_num)
    _ = ((k - 1).factorial : ℝ) / 4 := by ring

/-- **Theorem 2(1a) (`X_k_2_affine_smooth`):**
For **every** integer `k ≥ 3`, the affine curve
`X_{k,2} : (2x - 1)^2 * k! = 8 * P_k(n) + k!` is unconditionally smooth in `𝔸²(ℂ)`:
no `(x, n) ∈ ℂ²` on `X_{k,2}` has vanishing Jacobian `(4*(2x - 1)*k!, -8*P'_k(n)) = (0, 0)`. -/
theorem X_k_2_affine_smooth {k : ℕ} (hk : 3 ≤ k) (x n : ℂ)
    (hcurve : (2 * x - 1) ^ 2 * (k.factorial : ℂ) =
      8 * eval n (fallingPoly ℂ k) + (k.factorial : ℂ)) :
    4 * (2 * x - 1) * (k.factorial : ℂ) ≠ 0 ∨
      -8 * eval n (derivative (fallingPoly ℂ k)) ≠ 0 := by
  by_contra hsing
  have h1 : 4 * (2 * x - 1) * (k.factorial : ℂ) = 0 := not_ne_iff.mp (not_or.mp hsing).1
  have h2 : -8 * eval n (derivative (fallingPoly ℂ k)) = 0 := not_ne_iff.mp (not_or.mp hsing).2
  have hkfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2x1 : 2 * x - 1 = 0 := by
    have : (4 : ℂ) * (k.factorial : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hkfac_ne
    rcases mul_eq_zero.mp (show (4 * (k.factorial : ℂ)) * (2 * x - 1) = 0 by
      linear_combination h1) with hfalse | hz
    · exact absurd hfalse this
    · exact hz
  have hderiv0 : eval n (derivative (fallingPoly ℂ k)) = 0 := by
    rcases mul_eq_zero.mp h2 with hfalse | hz
    · norm_num at hfalse
    · exact hz
  obtain ⟨j, ξ, hj, hlo, hhi, rfl⟩ := complex_crit_fallingPoly_real_interval (by omega) hderiv0
  rw [h2x1, zero_pow (by norm_num), zero_mul] at hcurve
  have heval_real : eval (ξ : ℂ) (fallingPoly ℂ k) = ((fallingEvalR k ξ : ℝ) : ℂ) := by
    simp only [fallingPoly, fallingEvalR, eval_prod, eval_sub, eval_X, eval_C]
    push_cast
    rfl
  rw [heval_real] at hcurve
  have hreal_eq : 8 * fallingEvalR k ξ + (k.factorial : ℝ) = 0 := by
    exact_mod_cast hcurve.symm
  have habs_lt := fallingEvalR_abs_lt_of_mem_Ioo hk hj hlo hhi
  have hk_fac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast factorial_eq_mul_pred (by omega : 1 ≤ k)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
  have h8_abs : |8 * fallingEvalR k ξ| < (k.factorial : ℝ) := by
    rw [abs_mul, show |(8 : ℝ)| = 8 by norm_num, hk_fac]
    nlinarith
  have h8_eq : |8 * fallingEvalR k ξ| = (k.factorial : ℝ) := by
    have : 8 * fallingEvalR k ξ = -(k.factorial : ℝ) := by linarith
    rw [this, abs_neg, abs_of_pos (by positivity)]
  linarith

/-- **Theorem 2(1b) (`X_k_3_affine_smooth`):**
For **every** integer `k ≥ 4`, the affine curve
`X_{k,3} : ((x - 1)^3 - (x - 1)) * k! = 6 * P_k(n)` is unconditionally smooth in `𝔸²(ℂ)`:
no `(x, n) ∈ ℂ²` on `X_{k,3}` has vanishing Jacobian
`((3*(x - 1)^2 - 1)*k!, -6*P'_k(n)) = (0, 0)`. -/
theorem X_k_3_affine_smooth {k : ℕ} (hk : 4 ≤ k) (x n : ℂ)
    (hcurve : ((x - 1) ^ 3 - (x - 1)) * (k.factorial : ℂ) =
      6 * eval n (fallingPoly ℂ k)) :
    (3 * (x - 1) ^ 2 - 1) * (k.factorial : ℂ) ≠ 0 ∨
      -6 * eval n (derivative (fallingPoly ℂ k)) ≠ 0 := by
  by_contra hsing
  have h1 : (3 * (x - 1) ^ 2 - 1) * (k.factorial : ℂ) = 0 :=
    not_ne_iff.mp (not_or.mp hsing).1
  have h2 : -6 * eval n (derivative (fallingPoly ℂ k)) = 0 :=
    not_ne_iff.mp (not_or.mp hsing).2
  have hkfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hu_crit : 3 * (x - 1) ^ 2 - 1 = 0 := by
    rcases mul_eq_zero.mp h1 with hz | hfalse
    · exact hz
    · exact absurd hfalse hkfac_ne
  have hderiv0 : eval n (derivative (fallingPoly ℂ k)) = 0 := by
    rcases mul_eq_zero.mp h2 with hfalse | hz
    · norm_num at hfalse
    · exact hz
  obtain ⟨j, ξ, hj, hlo, hhi, rfl⟩ := complex_crit_fallingPoly_real_interval (by omega) hderiv0
  -- Identity: 27 * (u^3 - u)^2 - 4 = (3*u^2 - 1) * (9*u^4 - 15*u^2 + 4) = 0!
  set u := x - 1
  have hu_val_sq : 27 * (u ^ 3 - u) ^ 2 = 4 := by
    linear_combination (9 * u ^ 4 - 15 * u ^ 2 + 4) * hu_crit
  -- Multiply by (k!)^2: 27 * (6 * P_k(ξ))^2 = 4 * (k!)^2
  have hscaled : 27 * (6 * eval (ξ : ℂ) (fallingPoly ℂ k)) ^ 2 = 4 * (k.factorial : ℂ) ^ 2 := by
    rw [← hcurve]
    linear_combination (k.factorial : ℂ) ^ 2 * hu_val_sq
  have heval_real : eval (ξ : ℂ) (fallingPoly ℂ k) = ((fallingEvalR k ξ : ℝ) : ℂ) := by
    simp only [fallingPoly, fallingEvalR, eval_prod, eval_sub, eval_X, eval_C]
    push_cast
    rfl
  rw [heval_real] at hscaled
  have hreal_sq : 27 * (6 * fallingEvalR k ξ) ^ 2 = 4 * (k.factorial : ℝ) ^ 2 := by
    exact_mod_cast hscaled
  have habs_lt := fallingEvalR_abs_lt_of_mem_Ioo (by omega) hj hlo hhi
  have hk_fac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast factorial_eq_mul_pred (by omega : 1 ≤ k)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
  have hsq_lt : (fallingEvalR k ξ) ^ 2 < (((k - 1).factorial : ℝ) / 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ habs_lt (abs_nonneg _) (by omega)
  rw [hk_fac] at hreal_sq
  have hk2_ge : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk4]
  have hf2_pos : 0 < ((k - 1).factorial : ℝ) ^ 2 := sq_pos_of_pos hkm1_pos
  have hprod_ge : 16 * ((k - 1).factorial : ℝ) ^ 2 ≤
      (k : ℝ) ^ 2 * ((k - 1).factorial : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hk2_ge (le_of_lt hf2_pos)
  have hreal_sq' : 972 * (fallingEvalR k ξ) ^ 2 =
      4 * ((k : ℝ) ^ 2 * ((k - 1).factorial : ℝ) ^ 2) := by
    linear_combination hreal_sq
  have hsq_lt' : 16 * (fallingEvalR k ξ) ^ 2 < ((k - 1).factorial : ℝ) ^ 2 := by
    linarith only [hsq_lt]
  linarith only [hprod_ge, hreal_sq', hsq_lt', hf2_pos]

/-! ### Propositions 20 and 21 Elementary Polynomial Algebra & Geometric Irreducibility over `ℂ[X][Y]` -/

/-- Every root `z ∈ ℂ` of `8 * P_k(X) + k!` (`k ≥ 3`) is simple (derivative nonzero at `z`). -/
lemma eval_deriv_eight_fallingPoly_add_fac_ne_zero {k : ℕ} (hk : 3 ≤ k) {z : ℂ}
    (hz : eval z ((8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ)) = 0) :
    eval z (derivative ((8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ))) ≠ 0 := by
  have hcurve : (2 * ((1 : ℂ) / 2) - 1) ^ 2 * (k.factorial : ℂ) =
      8 * eval z (fallingPoly ℂ k) + (k.factorial : ℂ) := by
    have hz' : 8 * eval z (fallingPoly ℂ k) + (k.factorial : ℂ) = 0 := by
      simpa [eval_add, eval_mul, eval_C] using hz
    rw [hz']
    ring
  have hsm := X_k_2_affine_smooth hk ((1 : ℂ) / 2) z hcurve
  have h1 : 4 * (2 * ((1 : ℂ) / 2) - 1) * (k.factorial : ℂ) = 0 := by ring
  have h2 : -8 * eval z (derivative (fallingPoly ℂ k)) ≠ 0 := by
    rcases hsm with hne | hne
    · exact absurd h1 hne
    · exact hne
  have h8eq : (8 : ℂ[X]) = C (8 : ℂ) := (map_ofNat C 8).symm
  have hderiv :
      derivative ((8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ)) =
        C (8 : ℂ) * derivative (fallingPoly ℂ k) := by
    rw [h8eq, derivative_add, derivative_C_mul, derivative_C, add_zero]
  rw [hderiv, eval_mul, eval_C]
  intro h0
  apply h2
  linear_combination -h0

/-- **Proposition 20 (Squarefreeness of `8 * P_k(X) + k!`):**
For every integer `k ≥ 3`, the polynomial `8 * P_k(X) + k! ∈ ℂ[X]` is unconditionally squarefree. -/
theorem squarefree_eight_mul_fallingPoly_add_factorial {k : ℕ} (hk : 3 ≤ k) :
    Squarefree ((8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ)) := by
  set Q : ℂ[X] := (8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ)
  have h8eq : (8 : ℂ[X]) = C (8 : ℂ) := (map_ofNat C 8).symm
  have hdeg8 : ((8 : ℂ[X]) * fallingPoly ℂ k).natDegree = k := by
    rw [h8eq, natDegree_C_mul (by norm_num : (8 : ℂ) ≠ 0), fallingPoly_natDegree]
  have hdegQ : Q.natDegree = k := by
    dsimp [Q]
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg8
    · rw [natDegree_C, hdeg8]; omega
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdegQ; omega
  intro r hr
  by_contra hnu
  have hr0 : r ≠ 0 := by
    rintro rfl
    rcases hr with ⟨s, hs⟩
    simp only [zero_mul] at hs
    exact hQ0 hs
  have hr_nd : r.natDegree ≠ 0 := by
    intro hnd
    have hrC : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero hnd
    have hc0 : r.coeff 0 ≠ 0 := by
      intro h0; apply hr0; rw [hrC, h0, map_zero]
    apply hnu
    rw [hrC]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hr_deg_ne : r.degree ≠ 0 := by
    have hpos : (0 : WithBot ℕ) < r.degree := by
      rw [degree_eq_natDegree hr0]
      exact_mod_cast Nat.pos_of_ne_zero hr_nd
    exact ne_of_gt hpos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root r hr_deg_ne
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr hz
  rcases hr with ⟨s, hs⟩
  have hQfac : Q = (X - C z) ^ 2 * (u * u * s) := by
    rw [hs, hu]; ring
  have hQz : eval z Q = 0 := by
    rw [hQfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by norm_num),
      zero_mul]
  have hQ'z : eval z (derivative Q) = 0 := by
    rw [hQfac, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  exact eval_deriv_eight_fallingPoly_add_fac_ne_zero hk hQz hQ'z

/-- No complex polynomial `h ∈ ℂ[X]` satisfies `h ^ 2 * k! = 8 * P_k(X) + k!` (`k ≥ 3`). -/
theorem no_poly_sq_eq_eight_fallingPoly_add_factorial {k : ℕ} (hk : 3 ≤ k) (h : ℂ[X]) :
    h ^ 2 * C (k.factorial : ℂ) ≠ (8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ) := by
  intro heq
  have hsf := squarefree_eight_mul_fallingPoly_add_factorial hk
  have hdvd : h * h ∣ (8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ) :=
    ⟨C (k.factorial : ℂ), by rw [← heq, sq]⟩
  have hu : IsUnit h := hsf h hdvd
  have hnd_h : h.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have hnd_lhs : (h ^ 2 * C (k.factorial : ℂ)).natDegree = 0 := by
    have hC : h = C (h.coeff 0) := eq_C_of_natDegree_eq_zero hnd_h
    rw [hC, ← map_pow, ← map_mul, natDegree_C]
  have h8eq : (8 : ℂ[X]) = C (8 : ℂ) := (map_ofNat C 8).symm
  have hdeg8 : ((8 : ℂ[X]) * fallingPoly ℂ k).natDegree = k := by
    rw [h8eq, natDegree_C_mul (by norm_num : (8 : ℂ) ≠ 0), fallingPoly_natDegree]
  have hnd_rhs : ((8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ)).natDegree = k := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg8
    · rw [natDegree_C, hdeg8]; omega
  rw [heq] at hnd_lhs
  omega

/-- **Proposition 21 (No Cubic Polynomial Section of `X_{k,3}`):**
For every integer `k ≥ 4`, there is no polynomial `h ∈ ℂ[X]` solving
`(h ^ 3 - h) * k! = 6 * P_k(X)` (equivalently `h ^ 3 - h = (6 / k!) * P_k(X)`). -/
theorem no_poly_cubic_eq_fallingPoly {k : ℕ} (hk : 4 ≤ k) (h : ℂ[X]) :
    (h ^ 3 - h) * C (k.factorial : ℂ) ≠ (6 : ℂ[X]) * fallingPoly ℂ k := by
  intro heq
  have h6eq : (6 : ℂ[X]) = C (6 : ℂ) := (map_ofNat C 6).symm
  have hdeg_rhs : ((6 : ℂ[X]) * fallingPoly ℂ k).natDegree = k := by
    rw [h6eq, natDegree_C_mul (by norm_num : (6 : ℂ) ≠ 0), fallingPoly_natDegree]
  have hh_nd : h.natDegree ≠ 0 := by
    intro h0
    have hC : h = C (h.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hdeg_lhs : ((h ^ 3 - h) * C (k.factorial : ℂ)).natDegree = 0 := by
      rw [hC, ← map_pow, ← map_sub, ← map_mul, natDegree_C]
    rw [heq, hdeg_rhs] at hdeg_lhs
    omega
  set αR : ℝ := (Real.sqrt 3)⁻¹
  set α : ℂ := (αR : ℂ)
  have h3αR : 3 * αR ^ 2 - 1 = 0 := by
    dsimp [αR]
    have hs3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]
    linarith [hs3]
  have h3α : 3 * α ^ 2 - 1 = 0 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) h3αR
    simpa [α] using h
  set g : ℂ[X] := h - C α
  have hg_nd : g.natDegree = h.natDegree := by
    dsimp [g]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    rw [natDegree_C]
    exact Nat.pos_of_ne_zero hh_nd
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hg_nd; exact hh_nd hg_nd.symm
  have hg_deg_ne : g.degree ≠ 0 := by
    have hpos : (0 : WithBot ℕ) < g.degree := by
      rw [degree_eq_natDegree hg0, hg_nd]
      exact_mod_cast Nat.pos_of_ne_zero hh_nd
    exact ne_of_gt hpos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g hg_deg_ne
  have hhz : eval z h = α := by
    have : eval z h - α = 0 := by simpa [g, IsRoot.def, eval_sub, eval_C] using hz
    exact sub_eq_zero.mp this
  have hcurve : ((α + 1 - 1) ^ 3 - (α + 1 - 1)) * (k.factorial : ℂ) =
      6 * eval z (fallingPoly ℂ k) := by
    have hev := congrArg (eval z) heq
    simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_ofNat, hhz] at hev
    simpa [add_sub_cancel_right] using hev
  have hderiv_eq := congrArg derivative heq
  have hderiv_lhs :
      derivative ((h ^ 3 - h) * C (k.factorial : ℂ)) =
        (3 * h ^ 2 - 1) * derivative h * C (k.factorial : ℂ) := by
    simp only [derivative_mul, derivative_sub, derivative_pow, derivative_C, mul_zero, add_zero,
      Nat.add_one_sub_one]
    have h3c : C ((3 : ℕ) : ℂ) = (3 : ℂ[X]) := by
      rw [Nat.cast_ofNat]
      exact map_ofNat C 3
    rw [h3c]
    ring
  have hderiv_rhs :
      derivative ((6 : ℂ[X]) * fallingPoly ℂ k) = C (6 : ℂ) * derivative (fallingPoly ℂ k) := by
    rw [h6eq, derivative_C_mul]
  rw [hderiv_lhs, hderiv_rhs] at hderiv_eq
  have hderiv_z := congrArg (eval z) hderiv_eq
  simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_one, eval_ofNat, hhz, h3α,
    zero_mul] at hderiv_z
  have hsm := X_k_3_affine_smooth hk (α + 1) z hcurve
  rcases hsm with hne1 | hne2
  · apply hne1
    rw [add_sub_cancel_right, h3α, zero_mul]
  · apply hne2
    linear_combination hderiv_z

/-- Elementary irreducibility criterion over an integral domain `R`: any monic polynomial
`F ∈ R[X]` of degree `2` or `3` with no root in `R` is irreducible in `R[X]`. -/
lemma irreducible_of_monic_deg_le_three_no_root {R : Type*} [CommRing R] [IsDomain R]
    {F : R[X]} (hmon : F.Monic) (hdeg2 : 2 ≤ F.natDegree) (hdeg3 : F.natDegree ≤ 3)
    (hnoroot : ∀ h : R, eval h F ≠ 0) :
    Irreducible F := by
  have hF0 : F ≠ 0 := hmon.ne_zero
  refine ⟨?_, ?_⟩
  · intro hU
    have hnd := natDegree_eq_zero_of_isUnit hU
    omega
  · intro A B hAB
    have hA0 : A ≠ 0 := by rintro rfl; simp only [zero_mul] at hAB; exact hF0 hAB
    have hB0 : B ≠ 0 := by rintro rfl; simp only [mul_zero] at hAB; exact hF0 hAB
    have hdeg_sum : A.natDegree + B.natDegree = F.natDegree := by
      rw [hAB, natDegree_mul hA0 hB0]
    have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
      have := congrArg leadingCoeff hAB
      rw [hmon.leadingCoeff, leadingCoeff_mul] at this
      exact this.symm
    have hAu : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc⟩
    have hBu : IsUnit B.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by rw [mul_comm]; exact hlc⟩
    by_cases hA_deg0 : A.natDegree = 0
    · left
      have hAC : A = C A.leadingCoeff := by
        rw [leadingCoeff, hA_deg0]
        exact eq_C_of_natDegree_eq_zero hA_deg0
      rw [hAC]
      exact isUnit_C.mpr hAu
    · by_cases hB_deg0 : B.natDegree = 0
      · right
        have hBC : B = C B.leadingCoeff := by
          rw [leadingCoeff, hB_deg0]
          exact eq_C_of_natDegree_eq_zero hB_deg0
        rw [hBC]
        exact isUnit_C.mpr hBu
      · exfalso
        have hlin : ∀ P Q : R[X], F = P * Q → P.natDegree = 1 → IsUnit P.leadingCoeff → False := by
          intro P Q hPQ hP1 hPu
          have hPsum : P = C (P.coeff 0) + C (P.coeff 1) * X := by
            have := P.as_sum_range_C_mul_X_pow
            rw [hP1, Finset.sum_range_succ, Finset.sum_range_one] at this
            simpa using this
          have hP1u : IsUnit (P.coeff 1) := by simpa [leadingCoeff, hP1] using hPu
          obtain ⟨u, hu⟩ := hP1u.exists_left_inv
          set root : R := -(u * P.coeff 0)
          have hProot : eval root P = 0 := by
            rw [hPsum]
            simp only [eval_add, eval_mul, eval_C, eval_X, root]
            linear_combination -(P.coeff 0) * hu
          have hFroot : eval root F = 0 := by
            rw [hPQ, eval_mul, hProot, zero_mul]
          exact hnoroot root hFroot
        by_cases hA1 : A.natDegree = 1
        · exact hlin A B hAB hA1 hAu
        · have hB1 : B.natDegree = 1 := by omega
          exact hlin B A (by rw [hAB, mul_comm]) hB1 hBu

/-- **Proposition 20 (Geometric Irreducibility of `X_{k,2}` in `ℂ[X][Y]`):**
For every integer `k ≥ 3`, `Y ^ 2 - ((8 / k!) * P_k(X) + 1)` is unconditionally irreducible
in `ℂ[X][Y]`. -/
theorem X_k_2_irreducible_over_polyC {k : ℕ} (hk : 3 ≤ k) :
    Irreducible (X ^ 2 - C (C (8 / (k.factorial : ℂ)) * fallingPoly ℂ k + 1) : ℂ[X][X]) := by
  set g : ℂ[X] := C (8 / (k.factorial : ℂ)) * fallingPoly ℂ k + 1
  have hdegC : (C g : ℂ[X][X]).degree < (2 : ℕ) :=
    lt_of_le_of_lt degree_C_le (by decide)
  have hmon : (X ^ 2 - C g : ℂ[X][X]).Monic := monic_X_pow_sub hdegC
  have hnd : (X ^ 2 - C g : ℂ[X][X]).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_C, natDegree_X_pow]; omega
  refine irreducible_of_monic_deg_le_three_no_root hmon (by omega) (by omega) ?_
  intro h hev
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hev
  have hh2 : h ^ 2 = g := sub_eq_zero.mp hev
  have hkfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul : h ^ 2 * C (k.factorial : ℂ) = (8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ) := by
    rw [hh2]
    dsimp [g]
    have h8c : C (8 / (k.factorial : ℂ)) * C (k.factorial : ℂ) = (8 : ℂ[X]) := by
      rw [← map_mul, div_mul_cancel₀ _ hkfac_ne]
      exact map_ofNat C 8
    calc
      (C (8 / (k.factorial : ℂ)) * fallingPoly ℂ k + 1) * C (k.factorial : ℂ)
        = (C (8 / (k.factorial : ℂ)) * C (k.factorial : ℂ)) * fallingPoly ℂ k +
            C (k.factorial : ℂ) := by ring
      _ = (8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ) := by rw [h8c]
  exact no_poly_sq_eq_eight_fallingPoly_add_factorial hk h hmul

/-- **Proposition 21 (Geometric Irreducibility of `X_{k,3}` in `ℂ[X][Y]`):**
For every integer `k ≥ 4`, `Y ^ 3 - Y - (6 / k!) * P_k(X)` is unconditionally irreducible
in `ℂ[X][Y]`. -/
theorem X_k_3_irreducible_over_polyC {k : ℕ} (hk : 4 ≤ k) :
    Irreducible (X ^ 3 - X - C (C (6 / (k.factorial : ℂ)) * fallingPoly ℂ k) : ℂ[X][X]) := by
  set g : ℂ[X] := C (6 / (k.factorial : ℂ)) * fallingPoly ℂ k
  have hrewrite : (X ^ 3 - X - C g : ℂ[X][X]) = X ^ 3 - (X + C g) := by ring
  have hdegXC : (X + C g : ℂ[X][X]).degree < (3 : ℕ) := by
    calc
      (X + C g : ℂ[X][X]).degree ≤ max (X : ℂ[X][X]).degree (C g : ℂ[X][X]).degree :=
        degree_add_le _ _
      _ ≤ max 1 0 := max_le_max degree_X_le degree_C_le
      _ < (3 : ℕ) := by decide
  have hmon : (X ^ 3 - X - C g : ℂ[X][X]).Monic := by
    rw [hrewrite]
    exact monic_X_pow_sub hdegXC
  have hnd : (X ^ 3 - X - C g : ℂ[X][X]).natDegree = 3 := by
    rw [hrewrite, natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 3
    · have hle : (X + C g : ℂ[X][X]).natDegree ≤ 1 := by
        calc
          (X + C g : ℂ[X][X]).natDegree
            ≤ max (X : ℂ[X][X]).natDegree (C g : ℂ[X][X]).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max natDegree_X_le (by rw [natDegree_C])
          _ = 1 := by decide
      rw [natDegree_X_pow]
      omega
  refine irreducible_of_monic_deg_le_three_no_root hmon (by omega) (by omega) ?_
  intro h hev
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hev
  have hh3 : h ^ 3 - h = g := sub_eq_zero.mp hev
  have hkfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul : (h ^ 3 - h) * C (k.factorial : ℂ) = (6 : ℂ[X]) * fallingPoly ℂ k := by
    rw [hh3]
    dsimp [g]
    have h6c : C (6 / (k.factorial : ℂ)) * C (k.factorial : ℂ) = (6 : ℂ[X]) := by
      rw [← map_mul, div_mul_cancel₀ _ hkfac_ne]
      exact map_ofNat C 6
    calc
      C (6 / (k.factorial : ℂ)) * fallingPoly ℂ k * C (k.factorial : ℂ)
        = (C (6 / (k.factorial : ℂ)) * C (k.factorial : ℂ)) * fallingPoly ℂ k := by ring
      _ = (6 : ℂ[X]) * fallingPoly ℂ k := by rw [h6c]
  exact no_poly_cubic_eq_fallingPoly hk h hmul

/-! ## 2. Prong 1B: Doubly-Exponential Growth & Carry-First Lucas Column Exclusions -/

/-- `2 ^ k ≤ Nat.choose (2 * k) k` for every `k : ℕ`. -/
lemma two_pow_le_centralBinom (k : ℕ) : 2 ^ k ≤ Nat.choose (2 * k) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rwa [hsub] at this
    have hsum : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ', hsymm]
      ring
    have hle : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) m :=
      Nat.choose_le_choose m (by omega)
    rw [pow_succ', hsum]
    omega

/-- **Theorem 2(2) (Doubly-Exponential Growth of the `(1, 1)` Family):**
For every `j ≥ 1`, `2 ^ pellK j < Nat.choose (pellM j + pellK j) (pellK j)`. -/
theorem two_pow_lt_pell_binom {j : ℕ} (hj : 1 ≤ j) :
    2 ^ pellK j < Nat.choose (pellM j + pellK j) (pellK j) := by
  obtain ⟨hk5, hmk⟩ := pell_bounds hj
  have h1 : 2 ^ pellK j ≤ Nat.choose (2 * pellK j) (pellK j) :=
    two_pow_le_centralBinom (pellK j)
  have h2 : Nat.choose (2 * pellK j) (pellK j) < Nat.choose (pellM j + pellK j) (pellK j) :=
    choose_strictMono_col (by omega) (by omega) (by omega)
  exact lt_of_le_of_lt h1 h2

/-! ### General Finite-Field Frobenius/Bézout Root Exclusion & Carry-First Lucas Verifier -/

/-- **General Finite-Field Frobenius/Bézout Root-Exclusion Soundness:**
Over `𝔽_p` (`p` prime), any polynomial `f ∈ 𝔽_p[X]` admitting a Bézout cofactor identity
`u * f + v * (X ^ p - X) = 1` has no root in `𝔽_p`. This separates the mathematical soundness
of the finite-field `gcd(X^p - X, f) = 1` root-absence test from large-prime pure-kernel
replay scale. -/
theorem no_root_mod_prime_of_frobenius_bezout {p : ℕ} [Fact p.Prime]
    {f u v : Polynomial (ZMod p)}
    (hbez : u * f + v * (X ^ p - X) = 1) (x : ZMod p) :
    eval x f ≠ 0 := by
  intro hx
  have hflt : x ^ p = x := ZMod.pow_card x
  have hev := congrArg (eval x) hbez
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, hx, mul_zero,
    hflt, sub_self, add_zero] at hev
  exact zero_ne_one hev

/-- Falling product `(∏_{j < b} (a - j)) % p` computed iteratively modulo `p`. -/
def fallMod (p a : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | b + 1 => (fallMod p a b * ((a - b) % p)) % p

lemma fallMod_modEq (p a b : ℕ) :
    fallMod p a b ≡ (∏ j ∈ Finset.range b, (a - j)) [MOD p] := by
  induction b with
  | zero => simp [fallMod, Nat.ModEq]
  | succ m ih =>
    rw [fallMod, Finset.prod_range_succ]
    exact Nat.ModEq.trans (Nat.mod_modEq _ p)
      (ih.mul (Nat.mod_modEq (a - m) p))

/-- Computable boolean certificate verifying via Lucas's theorem (`d` base-`p` digits) that
`Nat.choose N K ≡ rem (mod p)` (`0 < rem < p`, `p` prime, `p > r`) and that
`x * (x - 1) * ... * (x - r + 1) ≡ r! * rem (mod p)` has **no** root `x ∈ {0, ..., p - 1}`. -/
def verifyLucasColKillD (d p N K r rem : ℕ) : Bool :=
  Nat.Prime p &&
  decide (r < p) &&
  decide (0 < rem) &&
  decide (rem < p) &&
  decide (N < p ^ d) &&
  decide (K < p ^ d) &&
  (List.range d).all (fun j => decide (K / p ^ j % p ≤ N / p ^ j % p)) &&
  decide (
    (rem * ((List.range d).foldl
        (fun acc j => (acc * fallMod p (K / p ^ j % p) (K / p ^ j % p)) % p) 1)) % p =
    (List.range d).foldl
      (fun acc j => (acc * fallMod p (N / p ^ j % p) (K / p ^ j % p)) % p) 1) &&
  (List.range p).all (fun z =>
    decide (
      (List.range r).foldl (fun acc j => (acc * (z + p - j)) % p) 1 ≠
        (r.factorial * rem) % p))

/-- Fixed `9`-digit specialization of `verifyLucasColKillD` retained for backwards compatibility. -/
def verifyLucasColKill (p N K r rem : ℕ) : Bool :=
  verifyLucasColKillD 9 p N K r rem

lemma foldl_mod_mul_modEq (p : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc d => (acc * f d) % p) 1 ≡
      (∏ d ∈ Finset.range n, f d) [MOD p] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.prod_range_succ]
    exact Nat.ModEq.trans (Nat.mod_modEq _ p) (ih.mul rfl)

lemma choose_mul_fac_eq_prod_sub {a b : ℕ} (hab : b ≤ a) :
    Nat.choose a b * b.factorial = ∏ j ∈ Finset.range b, (a - j) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hab
  have h2 := factorial_eq_prod_range_mul a b hab
  have h2_nat : a.factorial = (∏ j ∈ Finset.range b, (a - j)) * (a - b).factorial := by
    have hsub : (∏ i ∈ Finset.range b, ((a : ℤ) - (i : ℤ))) =
        ((∏ i ∈ Finset.range b, (a - i) : ℕ) : ℤ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hi_lt : i < b := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega)]
    rw [hsub] at h2
    exact_mod_cast h2
  rw [h2_nat] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h1

lemma fall_self_eq_fac (b : ℕ) :
    (∏ j ∈ Finset.range b, (b - j)) = b.factorial := by
  have := choose_mul_fac_eq_prod_sub (le_refl b)
  simpa using this.symm

lemma prod_range_modEq {p n : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ Finset.range n, f i ≡ g i [MOD p]) :
    (∏ i ∈ Finset.range n, f i) ≡ (∏ i ∈ Finset.range n, g i) [MOD p] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact (ih (fun i hi => h i (Finset.mem_range.mpr
      (by have := Finset.mem_range.mp hi; omega)))).mul
      (h m (Finset.mem_range.mpr (by omega)))

/-- Soundness of `verifyLucasColKillD`: for arbitrary base-`p` digit count `d`, any valid Lucas
witness prime `(p, rem)` unconditionally rules out `Nat.choose N K = Nat.choose x r` across
**all** `x : ℕ`. -/
theorem lucas_witness_excludes_column_D {d p N K r rem : ℕ}
    (hcert : verifyLucasColKillD d p N K r rem = true) :
    ∀ x : ℕ, Nat.choose N K ≠ Nat.choose x r := by
  unfold verifyLucasColKillD at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨hp, hrp⟩, hrem_pos⟩, hrem_lt⟩, hN_lt⟩, hK_lt⟩, hdig_le⟩,
    hluc_eq⟩, hno_root⟩
  have : Fact p.Prime := ⟨hp⟩
  have hluc_cong : Nat.choose N K ≡
      ∏ j ∈ Finset.range d, Nat.choose (N / p ^ j % p) (K / p ^ j % p) [MOD p] :=
    Choose.choose_modEq_prod_range_choose_nat hN_lt hK_lt
  set D_fac := ∏ j ∈ Finset.range d, (K / p ^ j % p).factorial
  have hmul_lhs : Nat.choose N K * D_fac ≡
      ∏ j ∈ Finset.range d, (Nat.choose (N / p ^ j % p) (K / p ^ j % p) *
        (K / p ^ j % p).factorial) [MOD p] := by
    rw [Finset.prod_mul_distrib]
    exact hluc_cong.mul rfl
  have hprod_eq :
      (∏ j ∈ Finset.range d, (Nat.choose (N / p ^ j % p) (K / p ^ j % p) *
        (K / p ^ j % p).factorial)) =
      ∏ j ∈ Finset.range d, (∏ m ∈ Finset.range (K / p ^ j % p), (N / p ^ j % p - m)) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj_mem : j ∈ List.range d := List.mem_range.mpr (Finset.mem_range.mp hj)
    have hle := of_decide_eq_true (List.all_eq_true.mp hdig_le j hj_mem)
    exact choose_mul_fac_eq_prod_sub hle
  rw [hprod_eq] at hmul_lhs
  have hfold_fac :
      (List.range d).foldl
        (fun acc j => (acc * fallMod p (K / p ^ j % p) (K / p ^ j % p)) % p) 1 ≡
      D_fac [MOD p] := by
    refine (foldl_mod_mul_modEq p _ d).trans ?_
    dsimp [D_fac]
    refine prod_range_modEq (fun j _ => ?_)
    rw [← fall_self_eq_fac]
    exact fallMod_modEq p _ _
  have hfold_num :
      (List.range d).foldl
        (fun acc j => (acc * fallMod p (N / p ^ j % p) (K / p ^ j % p)) % p) 1 ≡
      (∏ j ∈ Finset.range d, (∏ m ∈ Finset.range (K / p ^ j % p), (N / p ^ j % p - m))) [MOD p] := by
    refine (foldl_mod_mul_modEq p _ d).trans ?_
    exact prod_range_modEq (fun j _ => fallMod_modEq p _ _)
  have hrem_mul : rem * D_fac ≡ Nat.choose N K * D_fac [MOD p] := by
    have h1 : rem * ((List.range d).foldl
        (fun acc j => (acc * fallMod p (K / p ^ j % p) (K / p ^ j % p)) % p) 1) ≡
        (List.range d).foldl
          (fun acc j => (acc * fallMod p (N / p ^ j % p) (K / p ^ j % p)) % p) 1 [MOD p] := by
      rw [Nat.ModEq, hluc_eq, Nat.mod_eq_of_lt]
      have hp2 : 1 < p := hp.one_lt
      have hbd : ∀ (L : List ℕ) (init : ℕ), init < p →
          L.foldl (fun acc j => (acc * fallMod p (N / p ^ j % p) (K / p ^ j % p)) % p) init < p := by
        intro L
        induction L with
        | nil => intro init hi; exact hi
        | cons a as ih =>
          intro init _
          exact ih _ (Nat.mod_lt _ (by omega))
      exact hbd (List.range d) 1 hp2
    exact (hfold_fac.mul_left rem).symm.trans (h1.trans (hfold_num.trans hmul_lhs.symm))
  have hcop : Nat.Coprime p D_fac := by
    refine Nat.coprime_prod_right_iff.mpr (fun j _ => ?_)
    refine (hp.coprime_iff_not_dvd).mpr ?_
    intro hdvd
    have hle_p : p ≤ K / p ^ j % p := hp.dvd_factorial.mp hdvd
    have hlt_p : K / p ^ j % p < p := Nat.mod_lt _ hp.pos
    omega
  have hchoose_rem : Nat.choose N K ≡ rem [MOD p] :=
    Nat.ModEq.cancel_right_of_coprime hcop hrem_mul.symm
  intro x hx_eq
  rcases lt_or_ge x r with hlt_r | hge_r
  · rw [Nat.choose_eq_zero_of_lt hlt_r] at hx_eq
    rw [hx_eq] at hchoose_rem
    have hrem0 : rem % p = 0 := by
      simpa [Nat.ModEq] using hchoose_rem.symm
    rw [Nat.mod_eq_of_lt hrem_lt] at hrem0
    omega
  · have hxfac := choose_mul_fac_eq_prod_sub hge_r
    set z := x % p
    have hz_lt : z < p := Nat.mod_lt x hp.pos
    have hz_mem : z ∈ List.range p := List.mem_range.mpr hz_lt
    have hz_ne := of_decide_eq_true (List.all_eq_true.mp hno_root z hz_mem)
    have hfold_z :
        (List.range r).foldl (fun acc j => (acc * (z + p - j)) % p) 1 ≡
          (∏ j ∈ Finset.range r, (x - j)) [MOD p] := by
      refine (foldl_mod_mul_modEq p (fun j => z + p - j) r).trans ?_
      refine prod_range_modEq (fun j hj => ?_)
      have hj_lt : j < r := Finset.mem_range.mp hj
      rw [← Int.natCast_modEq_iff]
      have h1 : ((z + p - j : ℕ) : ℤ) = (z : ℤ) + (p : ℤ) - (j : ℤ) := by omega
      have h2 : ((x - j : ℕ) : ℤ) = (x : ℤ) - (j : ℤ) := by omega
      rw [h1, h2]
      have hxz : (z : ℤ) ≡ (x : ℤ) [ZMOD (p : ℤ)] := by
        exact_mod_cast Nat.mod_modEq x p
      have hp0 : (p : ℤ) ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
      simpa using (hxz.add hp0).sub_right (j : ℤ)
    have hrhs_cong : (∏ j ∈ Finset.range r, (x - j)) ≡ r.factorial * rem [MOD p] := by
      rw [← hxfac, ← hx_eq, Nat.mul_comm]
      exact hchoose_rem.mul_left r.factorial
    have heq_mod : (List.range r).foldl (fun acc j => (acc * (z + p - j)) % p) 1 % p =
        (r.factorial * rem) % p := hfold_z.trans hrhs_cong
    have hfold_lt : (List.range r).foldl (fun acc j => (acc * (z + p - j)) % p) 1 < p := by
      have hp2 : 1 < p := hp.one_lt
      have hbd : ∀ (L : List ℕ) (init : ℕ), init < p →
          L.foldl (fun acc j => (acc * (z + p - j)) % p) init < p := by
        intro L
        induction L with
        | nil => intro init hi; exact hi
        | cons a as ih => intro _ _; exact ih _ (Nat.mod_lt _ hp.pos)
      exact hbd (List.range r) 1 hp2
    rw [Nat.mod_eq_of_lt hfold_lt] at heq_mod
    exact hz_ne heq_mod

/-- Soundness of the `9`-digit specialization `verifyLucasColKill`. -/
theorem lucas_witness_excludes_column {p N K r rem : ℕ}
    (hcert : verifyLucasColKill p N K r rem = true) :
    ∀ x : ℕ, Nat.choose N K ≠ Nat.choose x r :=
  lucas_witness_excludes_column_D hcert

/-- Witness table `(i, r, p, rem)` for all `2 ≤ i ≤ 10` and `2 ≤ r ≤ 6` (`45` pairs). -/
def pellColKillTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (2, 2, 13, 4), (2, 3, 19, 14), (2, 4, 13, 4), (2, 5, 29, 25), (2, 6, 13, 4),
    (3, 2, 11, 8), (3, 3, 11, 8), (3, 4, 11, 8), (3, 5, 11, 8), (3, 6, 11, 8),
    (4, 2, 17, 9), (4, 3, 17, 9), (4, 4, 17, 9), (4, 5, 17, 9), (4, 6, 17, 9),
    (5, 2, 79, 5), (5, 3, 23, 6), (5, 4, 23, 6), (5, 5, 97, 31), (5, 6, 23, 6),
    (6, 2, 97, 58), (6, 3, 97, 58), (6, 4, 23, 22), (6, 5, 347, 117), (6, 6, 23, 22),
    (7, 2, 41, 40), (7, 3, 67, 42), (7, 4, 173, 83), (7, 5, 67, 42), (7, 6, 41, 40),
    (8, 2, 227, 77), (8, 3, 59, 33), (8, 4, 313, 3), (8, 5, 59, 33), (8, 6, 293, 37),
    (9, 2, 191, 161), (9, 3, 239, 93), (9, 4, 191, 161), (9, 5, 239, 93), (9, 6, 191, 161),
    (10, 2, 317, 23), (10, 3, 83, 77), (10, 4, 281, 263), (10, 5, 277, 46), (10, 6, 83, 77) ]

def checkAllPellKillsLe10 : Bool :=
  pellColKillTable.all (fun ⟨idx, r, p, rem⟩ =>
    verifyLucasColKill p (pellM idx + pellK idx) (pellK idx) r rem)

set_option maxRecDepth 200000 in
theorem checkAllPellKillsLe10_true : checkAllPellKillsLe10 = true := by
  decide

/-- Contiguous `2 ≤ i ≤ 10`, `2 ≤ r ≤ 6` exclusion (`45` pairs; retained as a library corollary
of `pell_binom_not_col2_to_col6_le_14`). -/
theorem pell_binom_not_col2_to_col6_le_10 {i r : ℕ} (hi2 : 2 ≤ i) (hi10 : i ≤ 10)
    (hr2 : 2 ≤ r) (hr6 : r ≤ 6) (x : ℕ) :
    Nat.choose (pellM i + pellK i) (pellK i) ≠ Nat.choose x r := by
  have hall := List.all_eq_true.mp checkAllPellKillsLe10_true
  have hex : ∃ p rem : ℕ, (i, r, p, rem) ∈ pellColKillTable := by
    interval_cases i <;> interval_cases r
    · exact ⟨13, 4, by decide⟩
    · exact ⟨19, 14, by decide⟩
    · exact ⟨13, 4, by decide⟩
    · exact ⟨29, 25, by decide⟩
    · exact ⟨13, 4, by decide⟩
    · exact ⟨11, 8, by decide⟩
    · exact ⟨11, 8, by decide⟩
    · exact ⟨11, 8, by decide⟩
    · exact ⟨11, 8, by decide⟩
    · exact ⟨11, 8, by decide⟩
    · exact ⟨17, 9, by decide⟩
    · exact ⟨17, 9, by decide⟩
    · exact ⟨17, 9, by decide⟩
    · exact ⟨17, 9, by decide⟩
    · exact ⟨17, 9, by decide⟩
    · exact ⟨79, 5, by decide⟩
    · exact ⟨23, 6, by decide⟩
    · exact ⟨23, 6, by decide⟩
    · exact ⟨97, 31, by decide⟩
    · exact ⟨23, 6, by decide⟩
    · exact ⟨97, 58, by decide⟩
    · exact ⟨97, 58, by decide⟩
    · exact ⟨23, 22, by decide⟩
    · exact ⟨347, 117, by decide⟩
    · exact ⟨23, 22, by decide⟩
    · exact ⟨41, 40, by decide⟩
    · exact ⟨67, 42, by decide⟩
    · exact ⟨173, 83, by decide⟩
    · exact ⟨67, 42, by decide⟩
    · exact ⟨41, 40, by decide⟩
    · exact ⟨227, 77, by decide⟩
    · exact ⟨59, 33, by decide⟩
    · exact ⟨313, 3, by decide⟩
    · exact ⟨59, 33, by decide⟩
    · exact ⟨293, 37, by decide⟩
    · exact ⟨191, 161, by decide⟩
    · exact ⟨239, 93, by decide⟩
    · exact ⟨191, 161, by decide⟩
    · exact ⟨239, 93, by decide⟩
    · exact ⟨191, 161, by decide⟩
    · exact ⟨317, 23, by decide⟩
    · exact ⟨83, 77, by decide⟩
    · exact ⟨281, 263, by decide⟩
    · exact ⟨277, 46, by decide⟩
    · exact ⟨83, 77, by decide⟩
  obtain ⟨p, rem, hmem⟩ := hex
  exact lucas_witness_excludes_column (hall (i, r, p, rem) hmem) x

/-- Witness table `(i, r, p, rem)` for `11 ≤ i ≤ 14` and `2 ≤ r ≤ 6` (`20` pairs, `max p = 359`,
`d = 7` base-`p` digits). -/
def pellColKillTable11To14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (11, 2, 173, 84), (11, 3, 157, 57), (11, 4, 173, 84), (11, 5, 157, 57), (11, 6, 311, 173),
    (12, 2, 197, 186), (12, 3, 107, 86), (12, 4, 107, 86), (12, 5, 197, 186), (12, 6, 197, 186),
    (13, 2, 359, 357), (13, 3, 277, 91), (13, 4, 277, 91), (13, 5, 277, 91), (13, 6, 359, 357),
    (14, 2, 71, 58), (14, 3, 197, 85), (14, 4, 71, 58), (14, 5, 71, 58), (14, 6, 71, 58) ]

def checkPellKills11To14 : Bool :=
  pellColKillTable11To14.all (fun ⟨idx, r, p, rem⟩ =>
    verifyLucasColKillD 7 p (pellM idx + pellK idx) (pellK idx) r rem)

set_option maxRecDepth 200000 in
theorem checkPellKills11To14_true : checkPellKills11To14 = true := by
  decide

/-- **Theorem 2(3) (`pell_binom_not_col2_to_col6_le_14`):**
For every `2 ≤ i ≤ 14` (`65` contiguous pairs covering `2 ≤ r ≤ 6`, up to `13`-digit row index
`N_{14} = 1,120,149,658,760` and `323,514,696,980` decimal digits for `C(N_{14}, K_{14})`), and every `x : ℕ`,
`Nat.choose (pellM i + pellK i) (pellK i) ≠ Nat.choose x r` (proved unconditionally in pure-kernel Lean 4). -/
theorem pell_binom_not_col2_to_col6_le_14 {i r : ℕ} (hi2 : 2 ≤ i) (hi14 : i ≤ 14)
    (hr2 : 2 ≤ r) (hr6 : r ≤ 6) (x : ℕ) :
    Nat.choose (pellM i + pellK i) (pellK i) ≠ Nat.choose x r := by
  by_cases hi10 : i ≤ 10
  · exact pell_binom_not_col2_to_col6_le_10 hi2 hi10 hr2 hr6 x
  · have hi11 : 11 ≤ i := by omega
    have hall := List.all_eq_true.mp checkPellKills11To14_true
    have hex : ∃ p rem : ℕ, (i, r, p, rem) ∈ pellColKillTable11To14 := by
      interval_cases i <;> interval_cases r
      · exact ⟨173, 84, by decide⟩
      · exact ⟨157, 57, by decide⟩
      · exact ⟨173, 84, by decide⟩
      · exact ⟨157, 57, by decide⟩
      · exact ⟨311, 173, by decide⟩
      · exact ⟨197, 186, by decide⟩
      · exact ⟨107, 86, by decide⟩
      · exact ⟨107, 86, by decide⟩
      · exact ⟨197, 186, by decide⟩
      · exact ⟨197, 186, by decide⟩
      · exact ⟨359, 357, by decide⟩
      · exact ⟨277, 91, by decide⟩
      · exact ⟨277, 91, by decide⟩
      · exact ⟨277, 91, by decide⟩
      · exact ⟨359, 357, by decide⟩
      · exact ⟨71, 58, by decide⟩
      · exact ⟨197, 85, by decide⟩
      · exact ⟨71, 58, by decide⟩
      · exact ⟨71, 58, by decide⟩
      · exact ⟨71, 58, by decide⟩
    obtain ⟨p, rem, hmem⟩ := hex
    exact lucas_witness_excludes_column_D (hall (i, r, p, rem) hmem) x

/-- First shard of the `15 ≤ i ≤ 75` extension witnesses with prime `p ≤ 500` (`14` pairs, `d = 12`). -/
def pellColKillTableExtLe500A : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (16, 2, 211, 143), (16, 4, 211, 143), (16, 5, 211, 143),
    (17, 3, 317, 304), (17, 4, 409, 321), (17, 5, 409, 321), (17, 6, 317, 304),
    (19, 3, 107, 55), (19, 6, 107, 55),
    (20, 2, 79, 27), (20, 3, 79, 27), (20, 4, 79, 27), (20, 6, 79, 27),
    (21, 2, 191, 144) ]

/-- Second shard of the `15 ≤ i ≤ 75` extension witnesses with prime `p ≤ 500` (`13` pairs, `d = 12`). -/
def pellColKillTableExtLe500B : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (21, 3, 191, 144), (21, 4, 191, 144), (21, 6, 211, 162),
    (22, 2, 443, 50), (22, 4, 443, 50), (22, 5, 443, 50),
    (23, 3, 491, 445), (23, 4, 491, 445), (23, 5, 491, 445), (23, 6, 491, 445),
    (27, 2, 89, 88), (27, 4, 89, 88), (27, 6, 89, 88) ]

def checkPellKillsExtLe500A : Bool :=
  pellColKillTableExtLe500A.all (fun ⟨idx, r, p, rem⟩ =>
    verifyLucasColKillD 12 p (pellM idx + pellK idx) (pellK idx) r rem)

def checkPellKillsExtLe500B : Bool :=
  pellColKillTableExtLe500B.all (fun ⟨idx, r, p, rem⟩ =>
    verifyLucasColKillD 12 p (pellM idx + pellK idx) (pellK idx) r rem)

set_option maxRecDepth 200000 in
theorem checkPellKillsExtLe500A_true : checkPellKillsExtLe500A = true := by
  decide

set_option maxRecDepth 200000 in
theorem checkPellKillsExtLe500B_true : checkPellKillsExtLe500B = true := by
  decide

/-- **Extended Carry-First Lucas Exclusions (`27` listed pairs in `15 ≤ i ≤ 75`, recorded witness primes `p ≤ 500`):**
Together with `pell_binom_not_col2_to_col6_le_14` (`65` pairs), certifies `92` pairs in
pure-kernel Lean 4 (`0 sorry`, `0 native_decide`), reaching `23`-digit row index `N_{27}`. -/
theorem pell_binom_not_col2_to_col6_ext_le_500 {i r : ℕ}
    (hmem : (i, r) ∈ [ (16, 2), (16, 4), (16, 5), (17, 3), (17, 4), (17, 5), (17, 6),
      (19, 3), (19, 6), (20, 2), (20, 3), (20, 4), (20, 6),
      (21, 2), (21, 3), (21, 4), (21, 6), (22, 2), (22, 4), (22, 5),
      (23, 3), (23, 4), (23, 5), (23, 6), (27, 2), (27, 4), (27, 6) ])
    (x : ℕ) :
    Nat.choose (pellM i + pellK i) (pellK i) ≠ Nat.choose x r := by
  have hallA := List.all_eq_true.mp checkPellKillsExtLe500A_true
  have hallB := List.all_eq_true.mp checkPellKillsExtLe500B_true
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact lucas_witness_excludes_column_D (hallA (16, 2, 211, 143) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (16, 4, 211, 143) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (16, 5, 211, 143) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (17, 3, 317, 304) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (17, 4, 409, 321) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (17, 5, 409, 321) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (17, 6, 317, 304) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (19, 3, 107, 55) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (19, 6, 107, 55) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (20, 2, 79, 27) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (20, 3, 79, 27) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (20, 4, 79, 27) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (20, 6, 79, 27) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallA (21, 2, 191, 144) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (21, 3, 191, 144) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (21, 4, 191, 144) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (21, 6, 211, 162) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (22, 2, 443, 50) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (22, 4, 443, 50) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (22, 5, 443, 50) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (23, 3, 491, 445) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (23, 4, 491, 445) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (23, 5, 491, 445) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (23, 6, 491, 445) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (27, 2, 89, 88) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (27, 4, 89, 88) (by decide)) x
  · exact lucas_witness_excludes_column_D (hallB (27, 6, 89, 88) (by decide)) x

/-! ## 3. Prong 3: Explicit All-`t` Archimedean Row-Drop & Polynomial Shift Sandwich -/

lemma int_prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f₁ f₂ : ι → ℤ}
    (h0 : ∀ i ∈ s, 0 ≤ f₁ i) (hle : ∀ i ∈ s, f₁ i ≤ f₂ i) :
    (∏ i ∈ s, f₁ i) ≤ ∏ i ∈ s, f₂ i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ f₁ a := h0 a (Finset.mem_insert_self a t)
    have hale : f₁ a ≤ f₂ a := hle a (Finset.mem_insert_self a t)
    have ht_nn : 0 ≤ ∏ i ∈ t, f₁ i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have h_ih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale h_ih ht_nn (le_trans ha0 hale)

/-- **Theorem 3.3 (Row-Drop Monotonicity & Two-Sided Shift Sandwich):**
For any two left-half binomial collisions `Nat.choose n₁ k₁ = Nat.choose n₂ k₂` with
`1 ≤ k₁ < k₂` and `2 * k₂ ≤ n₂`:
1. `n₂ < n₁` (`d = n₁ - n₂ ≥ 1`, `e = k₂ - k₁ ≥ 1`);
2. `(n₂ - k₂ + 1) ^ ((n₁ - n₂) + (k₂ - k₁)) ≤ n₁ ^ (n₁ - n₂) * k₂ ^ (k₂ - k₁)`;
3. `(n₂ + 1) ^ (n₁ - n₂) * (k₁ + 1) ^ (k₂ - k₁) ≤ (n₁ - k₁) ^ ((n₁ - n₂) + (k₂ - k₁))`. -/
theorem prong3_archimedean_shift_sandwich {n₁ k₁ n₂ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk12 : k₁ < k₂) (hn₂ : 2 * k₂ ≤ n₂)
    (hch : Nat.choose n₁ k₁ = Nat.choose n₂ k₂) :
    n₂ < n₁ ∧
      (n₂ - k₂ + 1) ^ ((n₁ - n₂) + (k₂ - k₁)) ≤ n₁ ^ (n₁ - n₂) * k₂ ^ (k₂ - k₁) ∧
      (n₂ + 1) ^ (n₁ - n₂) * (k₁ + 1) ^ (k₂ - k₁) ≤ (n₁ - k₁) ^ ((n₁ - n₂) + (k₂ - k₁)) := by
  have hn_lt : n₂ < n₁ := by
    have hrow : Nat.choose n₂ k₁ < Nat.choose n₂ k₂ := choose_strictMono_row_left hk12 hn₂
    rw [← hch] at hrow
    by_contra hle
    have hcol : Nat.choose n₁ k₁ ≤ Nat.choose n₂ k₁ := choose_mono_col (by omega)
    omega
  set d := n₁ - n₂
  set e := k₂ - k₁
  set m₁ := n₁ - k₁
  have hm₁_add : m₁ + k₁ = n₁ := by omega
  have hsol : IsShiftSolution d e m₁ k₁ := by
    refine ⟨hk₁, by omega, ?_⟩
    rw [hm₁_add, show n₁ - d = n₂ by omega, show k₁ + e = k₂ by omega]
    exact hch
  rw [isShiftSolution_iff_shiftPolyZ] at hsol
  have hprod_eq :
      (∏ i ∈ Finset.range d, ((n₁ : ℤ) - (i : ℤ))) *
        (∏ j ∈ Finset.range e, ((k₁ : ℤ) + (j : ℤ) + 1)) =
      ∏ r ∈ Finset.range (d + e), ((m₁ : ℤ) - (r : ℤ)) := by
    have hp := sub_eq_zero.mp hsol.2.2
    have hm1z : (m₁ : ℤ) + (k₁ : ℤ) = (n₁ : ℤ) := by exact_mod_cast hm₁_add
    simpa [hm1z] using hp
  refine ⟨hn_lt, ?_, ?_⟩
  · have hl_z : (((n₂ - k₂ + 1 : ℕ) : ℤ)) ^ (d + e) ≤
        ∏ r ∈ Finset.range (d + e), ((m₁ : ℤ) - (r : ℤ)) := by
      rw [show (((n₂ - k₂ + 1 : ℕ) : ℤ)) ^ (d + e) =
        ∏ _r ∈ Finset.range (d + e), ((n₂ - k₂ + 1 : ℕ) : ℤ) by
          rw [Finset.prod_const, Finset.card_range]]
      refine int_prod_le_prod_of_nonneg (Finset.range (d + e)) (fun _ _ => by positivity)
        (fun r hr => ?_)
      have hr_lt : r < d + e := Finset.mem_range.mp hr
      omega
    have hr_z :
        (∏ i ∈ Finset.range d, ((n₁ : ℤ) - (i : ℤ))) *
          (∏ j ∈ Finset.range e, ((k₁ : ℤ) + (j : ℤ) + 1)) ≤
        (n₁ : ℤ) ^ d * (k₂ : ℤ) ^ e := by
      have hp1 : (∏ i ∈ Finset.range d, ((n₁ : ℤ) - (i : ℤ))) ≤ (n₁ : ℤ) ^ d := by
        rw [show (n₁ : ℤ) ^ d = ∏ _i ∈ Finset.range d, (n₁ : ℤ) by
          rw [Finset.prod_const, Finset.card_range]]
        refine int_prod_le_prod_of_nonneg (Finset.range d) (fun i hi => ?_) (fun _ _ => by omega)
        have hi_lt : i < d := Finset.mem_range.mp hi
        omega
      have hp2 : (∏ j ∈ Finset.range e, ((k₁ : ℤ) + (j : ℤ) + 1)) ≤ (k₂ : ℤ) ^ e := by
        rw [show (k₂ : ℤ) ^ e = ∏ _j ∈ Finset.range e, (k₂ : ℤ) by
          rw [Finset.prod_const, Finset.card_range]]
        refine int_prod_le_prod_of_nonneg (Finset.range e) (fun _ _ => by positivity)
          (fun j hj => ?_)
        have hj_lt : j < e := Finset.mem_range.mp hj
        omega
      exact mul_le_mul hp1 hp2
        (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
    have hcomb : (((n₂ - k₂ + 1 : ℕ) : ℤ)) ^ (d + e) ≤ (n₁ : ℤ) ^ d * (k₂ : ℤ) ^ e := by
      linarith
    exact_mod_cast hcomb
  · have hl_z : ((n₂ + 1 : ℕ) : ℤ) ^ d * ((k₁ + 1 : ℕ) : ℤ) ^ e ≤
        (∏ i ∈ Finset.range d, ((n₁ : ℤ) - (i : ℤ))) *
          (∏ j ∈ Finset.range e, ((k₁ : ℤ) + (j : ℤ) + 1)) := by
      have hp1 : ((n₂ + 1 : ℕ) : ℤ) ^ d ≤ ∏ i ∈ Finset.range d, ((n₁ : ℤ) - (i : ℤ)) := by
        rw [show ((n₂ + 1 : ℕ) : ℤ) ^ d = ∏ _i ∈ Finset.range d, ((n₂ + 1 : ℕ) : ℤ) by
          rw [Finset.prod_const, Finset.card_range]]
        refine int_prod_le_prod_of_nonneg (Finset.range d) (fun _ _ => by positivity)
          (fun i hi => ?_)
        have hi_lt : i < d := Finset.mem_range.mp hi
        omega
      have hp2 : ((k₁ + 1 : ℕ) : ℤ) ^ e ≤ ∏ j ∈ Finset.range e, ((k₁ : ℤ) + (j : ℤ) + 1) := by
        rw [show ((k₁ + 1 : ℕ) : ℤ) ^ e = ∏ _j ∈ Finset.range e, ((k₁ + 1 : ℕ) : ℤ) by
          rw [Finset.prod_const, Finset.card_range]]
        exact int_prod_le_prod_of_nonneg (Finset.range e) (fun _ _ => by positivity)
          (fun _ _ => by push_cast; omega)
      exact mul_le_mul hp1 hp2 (by positivity)
        (Finset.prod_nonneg (fun i hi => by have := Finset.mem_range.mp hi; omega))
    have hr_z : (∏ r ∈ Finset.range (d + e), ((m₁ : ℤ) - (r : ℤ))) ≤ (m₁ : ℤ) ^ (d + e) := by
      rw [show (m₁ : ℤ) ^ (d + e) = ∏ _r ∈ Finset.range (d + e), (m₁ : ℤ) by
        rw [Finset.prod_const, Finset.card_range]]
      refine int_prod_le_prod_of_nonneg (Finset.range (d + e)) (fun r hr => ?_)
        (fun _ _ => by omega)
      have hr_lt : r < d + e := Finset.mem_range.mp hr
      omega
    have hcomb : ((n₂ + 1 : ℕ) : ℤ) ^ d * ((k₁ + 1 : ℕ) : ℤ) ^ e ≤ (m₁ : ℤ) ^ (d + e) := by
      linarith
    exact_mod_cast hcomb

/-! ## 4. Prong 2: Exact Column Characterizations, Left-Half Pigeonhole, & `ℤ[√3]` Descent -/

/-- Exact square characterization of column `k = 2` (`n ≥ 2`):
`Nat.choose n 2 = t ↔ (2 * n - 1) ^ 2 = 8 * t + 1`. -/
theorem col2_iff_sq {n t : ℕ} (hn : 2 ≤ n) :
    Nat.choose n 2 = t ↔ (2 * n - 1) ^ 2 = 8 * t + 1 := by
  have hch := choose_mul_fac_eq_prod_sub hn
  simp only [Nat.factorial_two, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
    one_mul, Nat.sub_zero] at hch
  have hsq : ((2 * n - 1 : ℕ) : ℤ) ^ 2 = 4 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ)) + 1 := by
    have h1 : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [h1, h2]; ring
  have hch_z : (Nat.choose n 2 : ℤ) * 2 = (n : ℤ) * ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hch
  constructor
  · rintro rfl
    have : ((2 * n - 1 : ℕ) : ℤ) ^ 2 = 8 * (Nat.choose n 2 : ℤ) + 1 := by linarith
    exact_mod_cast this
  · intro h
    have hz : ((2 * n - 1 : ℕ) : ℤ) ^ 2 = 8 * (t : ℤ) + 1 := by exact_mod_cast h
    omega

/-- Exact falling-product characterization of column `k = 3` (`n ≥ 3`):
`Nat.choose n 3 = t ↔ n * (n - 1) * (n - 2) = 6 * t`. -/
theorem col3_iff_falling {n t : ℕ} (hn : 3 ≤ n) :
    Nat.choose n 3 = t ↔ n * (n - 1) * (n - 2) = 6 * t := by
  have hch := choose_mul_fac_eq_prod_sub hn
  have hfac3 : (3 : ℕ).factorial = 6 := by decide
  rw [hfac3] at hch
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.sub_zero] at hch
  omega

/-- Exact double-square characterization of column `k = 4` (`n ≥ 4`):
`Nat.choose n 4 = t ↔ ∃ u : ℕ, u ^ 2 = 24 * t + 1 ∧ (2 * n - 3) ^ 2 = 4 * u + 5`. -/
theorem col4_iff_double_sq {n t : ℕ} (hn : 4 ≤ n) :
    Nat.choose n 4 = t ↔
      ∃ u : ℕ, u ^ 2 = 24 * t + 1 ∧ (2 * n - 3) ^ 2 = 4 * u + 5 := by
  have hch := choose_mul_fac_eq_prod_sub hn
  have hfac4 : (4 : ℕ).factorial = 24 := by decide
  rw [hfac4] at hch
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.sub_zero] at hch
  have hch_z : (Nat.choose n 4 : ℤ) * 24 =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have h3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have hz : (Nat.choose n 4 : ℤ) * 24 =
        (n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) := by
      exact_mod_cast hch
    rwa [h1, h2, h3] at hz
  constructor
  · rintro rfl
    refine ⟨n ^ 2 - 3 * n + 1, ?_, ?_⟩
    · have hu_ge : 3 * n ≤ n ^ 2 := by nlinarith
      have hu_z : ((n ^ 2 - 3 * n + 1 : ℕ) : ℤ) = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hu_ge]; push_cast; rfl
      have hid : ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 1) ^ 2 =
          24 * (Nat.choose n 4 : ℤ) + 1 := by linear_combination -hch_z
      rw [← hu_z] at hid
      exact_mod_cast hid
    · have hu_ge : 3 * n ≤ n ^ 2 := by nlinarith
      have hu_z : ((n ^ 2 - 3 * n + 1 : ℕ) : ℤ) = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hu_ge]; push_cast; rfl
      have hw_z : ((2 * n - 3 : ℕ) : ℤ) = 2 * (n : ℤ) - 3 := by omega
      have hid : ((2 * n - 3 : ℕ) : ℤ) ^ 2 =
          4 * ((n ^ 2 - 3 * n + 1 : ℕ) : ℤ) + 5 := by rw [hu_z, hw_z]; ring
      exact_mod_cast hid
  · rintro ⟨u, hu1, hu2⟩
    have hu1_z : (u : ℤ) ^ 2 = 24 * (t : ℤ) + 1 := by exact_mod_cast hu1
    have hu2_z : ((2 * n - 3 : ℕ) : ℤ) ^ 2 = 4 * (u : ℤ) + 5 := by exact_mod_cast hu2
    have hw_z : ((2 * n - 3 : ℕ) : ℤ) = 2 * (n : ℤ) - 3 := by omega
    rw [hw_z] at hu2_z
    have hu_val : 4 * (u : ℤ) = 4 * ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 1) := by linarith
    have hu_eq : (u : ℤ) = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1 := by linarith
    rw [hu_eq] at hu1_z
    have h24 : 24 * (Nat.choose n 4 : ℤ) = 24 * (t : ℤ) := by
      linear_combination hch_z + hu1_z
    omega

/-- `10 ^ 30 < Nat.choose 104 52`, so every left-half entry `5 ≤ k ≤ n / 2` with
`Nat.choose n k ≤ 10 ^ 30` satisfies `5 ≤ k ≤ 51`. -/
theorem centralBinom_52_gt_10_pow_30 : 10 ^ 30 < Nat.choose 104 52 := by
  decide

theorem col_le_51_of_choose_le_10_pow_30 {n k : ℕ} (hkn : 2 * k ≤ n)
    (hch : Nat.choose n k ≤ 10 ^ 30) :
    k ≤ 51 := by
  by_contra hgt
  have hk52 : 52 ≤ k := by omega
  have h1 : Nat.choose 104 52 ≤ Nat.choose (2 * k) k := by
    rcases eq_or_lt_of_le hk52 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (centralBinom_strictMono hlt)
  have h2 := centralBinom_le_choose_of_two_mul_le hkn
  have h3 := centralBinom_52_gt_10_pow_30
  omega

/-- Computable closed integer interval `[a, b]` as a `List ℕ`. -/
def listIcc (a b : ℕ) : List ℕ :=
  (List.range (b + 1 - a)).map (a + ·)

lemma mem_listIcc {a b x : ℕ} : x ∈ listIcc a b ↔ a ≤ x ∧ x ≤ b := by
  simp only [listIcc, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - a, by omega, by omega⟩

/-- Computable `Finset` of distinct left-half interior columns `2 ≤ k` hitting `t` on `2k ≤ n`. -/
def leftInteriorCols (t : ℕ) : Finset ℕ :=
  (Finset.Icc 2 t).filter (fun k => (listIcc (2 * k) t).any (fun n => decide (Nat.choose n k = t)))

theorem mem_leftInteriorCols_iff {t k : ℕ} :
    k ∈ leftInteriorCols t ↔ 2 ≤ k ∧ ∃ n : ℕ, 2 * k ≤ n ∧ Nat.choose n k = t := by
  simp only [leftInteriorCols, Finset.mem_filter, Finset.mem_Icc, List.any_eq_true,
    mem_listIcc, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hk2, _⟩, n, ⟨h2k, _⟩, hch⟩
    exact ⟨hk2, n, h2k, hch⟩
  · rintro ⟨hk2, n, h2k, hch⟩
    have hnt : n ≤ t := hch ▸ le_choose_of_interior (by omega) (by omega)
    exact ⟨⟨hk2, by omega⟩, n, ⟨h2k, hnt⟩, hch⟩

/-- Universal Left-Half Multiplicity Upper Bound:
`binomMult t ≤ 2 + 2 * (leftInteriorCols t).card` for every `t : ℕ`. -/
theorem binomMult_le_two_add_two_mul_leftInteriorCols (t : ℕ) :
    binomMult t ≤ 2 + 2 * (leftInteriorCols t).card := by
  rw [binomMult_eq_card_finset]
  let C := insert (none : Option ℕ) ((leftInteriorCols t).image some)
  let B := C ×ˢ ({false, true} : Finset Bool)
  let φ : ℕ × ℕ → Option ℕ × Bool := fun p =>
    if p.2 = 1 then (none, false)
    else if p.2 = p.1 - 1 then (none, true)
    else if 2 * p.2 ≤ p.1 then (some p.2, false)
    else (some (p.1 - p.2), true)
  have hmaps : Set.MapsTo φ (↑(binomRepFinset t)) (↑B) := by
    intro ⟨n, k⟩ hp
    rw [coe_binomRepFinset] at hp
    obtain ⟨_, hn2, hnt, hk1, hkn⟩ := mem_binomSolutions_bounds hp
    have hch := hp.2.2
    simp only [B, C, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_image, Finset.mem_singleton]
    dsimp [φ]
    split_ifs with h1 h2 h3
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · refine ⟨Or.inr ⟨k, ?_, rfl⟩, Or.inl rfl⟩
      exact mem_leftInteriorCols_iff.mpr ⟨by omega, n, h3, hch⟩
    · refine ⟨Or.inr ⟨n - k, ?_, rfl⟩, Or.inr rfl⟩
      refine mem_leftInteriorCols_iff.mpr ⟨by omega, n, by omega, ?_⟩
      rw [Nat.choose_symm (by omega)]
      exact hch
  have hinj : Set.InjOn φ (↑(binomRepFinset t)) := by
    intro ⟨n₁, k₁⟩ hp₁ ⟨n₂, k₂⟩ hp₂ heq
    rw [coe_binomRepFinset] at hp₁ hp₂
    obtain ⟨_, _, _, hk₁1, hkn₁⟩ := mem_binomSolutions_bounds hp₁
    obtain ⟨_, _, _, hk₂1, hkn₂⟩ := mem_binomSolutions_bounds hp₂
    have hch₁ := hp₁.2.2
    have hch₂ := hp₂.2.2
    dsimp only at hch₁ hch₂
    dsimp [φ] at heq
    split_ifs at heq
    all_goals try (exfalso; simp at heq; done)
    · have hk₁_eq : k₁ = 1 := by omega
      have hk₂_eq : k₂ = 1 := by omega
      subst hk₁_eq; subst hk₂_eq
      simp only [Nat.choose_one_right] at hch₁ hch₂
      exact Prod.ext (hch₁.trans hch₂.symm) rfl
    · have hsymm₁ := Nat.choose_symm (n := n₁) (k := 1) (by omega)
      have hsymm₂ := Nat.choose_symm (n := n₂) (k := 1) (by omega)
      rw [Nat.choose_one_right, show n₁ - 1 = k₁ by omega, hch₁] at hsymm₁
      rw [Nat.choose_one_right, show n₂ - 1 = k₂ by omega, hch₂] at hsymm₂
      have hn_eq : n₁ = n₂ := hsymm₁.symm.trans hsymm₂
      exact Prod.ext hn_eq (by omega)
    · have hk_eq : k₁ = k₂ := Option.some.inj (Prod.mk.inj heq).1
      subst hk_eq
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · have := choose_strictMono_col hk₁1 (by omega) hlt; omega
      · rfl
      · have := choose_strictMono_col hk₁1 (by omega) hgt; omega
    · have hk'_eq : n₁ - k₁ = n₂ - k₂ := Option.some.inj (Prod.mk.inj heq).1
      have hc₁ : Nat.choose n₁ (n₁ - k₁) = t := by rw [Nat.choose_symm (by omega)]; exact hch₁
      have hc₂ : Nat.choose n₂ (n₁ - k₁) = t := by
        rw [hk'_eq, Nat.choose_symm (by omega)]; exact hch₂
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · have := choose_strictMono_col (k := n₁ - k₁) (by omega) (by omega) hlt; omega
      · exact Prod.ext rfl (by omega)
      · have := choose_strictMono_col (k := n₁ - k₁) (by omega) (by omega) hgt; omega
  have hcard_le : (binomRepFinset t).card ≤ B.card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  have hB_card : B.card ≤ 2 + 2 * (leftInteriorCols t).card := by
    have hC : C.card ≤ (leftInteriorCols t).card + 1 := by
      calc
        C.card ≤ ((leftInteriorCols t).image some).card + 1 := Finset.card_insert_le _ _
        _ ≤ (leftInteriorCols t).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    have hbool : ({false, true} : Finset Bool).card = 2 := by decide
    have hprod : B.card = C.card * 2 := by rw [Finset.card_product, hbool]
    omega
  omega

/-- **Three-Column Pigeonhole Lemma:**
Whenever `7 ≤ binomMult t`, there exist three strictly increasing columns `2 ≤ k₁ < k₂ < k₃`
and rows `n₁, n₂, n₃` (`2 * kᵢ ≤ nᵢ`) with `Nat.choose nᵢ kᵢ = t` for `i = 1, 2, 3`. -/
theorem three_left_cols_of_binomMult_ge_seven {t : ℕ} (h7 : 7 ≤ binomMult t) :
    ∃ k₁ k₂ k₃ n₁ n₂ n₃ : ℕ,
      2 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      2 * k₁ ≤ n₁ ∧ 2 * k₂ ≤ n₂ ∧ 2 * k₃ ≤ n₃ ∧
      Nat.choose n₁ k₁ = t ∧ Nat.choose n₂ k₂ = t ∧ Nat.choose n₃ k₃ = t := by
  have hbound := binomMult_le_two_add_two_mul_leftInteriorCols t
  have hcard3 : 3 ≤ (leftInteriorCols t).card := by omega
  set S₀ := leftInteriorCols t
  have hne0 : S₀.Nonempty := Finset.card_pos.mp (by omega)
  let k₁ := S₀.min' hne0
  have hk₁_mem : k₁ ∈ S₀ := Finset.min'_mem S₀ hne0
  let S₁ := S₀.erase k₁
  have hcard2 : 2 ≤ S₁.card := by
    rw [Finset.card_erase_of_mem hk₁_mem]; omega
  have hne1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let k₂ := S₁.min' hne1
  have hk₂_mem1 : k₂ ∈ S₁ := Finset.min'_mem S₁ hne1
  have hk₂_mem : k₂ ∈ S₀ := Finset.mem_of_mem_erase hk₂_mem1
  have hk12 : k₁ < k₂ := by
    have hle := Finset.min'_le S₀ k₂ hk₂_mem
    have hne : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂_mem1).1
    omega
  let S₂ := S₁.erase k₂
  have hcard1 : 1 ≤ S₂.card := by
    rw [Finset.card_erase_of_mem hk₂_mem1]; omega
  have hne2 : S₂.Nonempty := Finset.card_pos.mp hcard1
  let k₃ := S₂.min' hne2
  have hk₃_mem2 : k₃ ∈ S₂ := Finset.min'_mem S₂ hne2
  have hk₃_mem1 : k₃ ∈ S₁ := Finset.mem_of_mem_erase hk₃_mem2
  have hk₃_mem : k₃ ∈ S₀ := Finset.mem_of_mem_erase hk₃_mem1
  have hk23 : k₂ < k₃ := by
    have hle := Finset.min'_le S₁ k₃ hk₃_mem1
    have hne : k₃ ≠ k₂ := (Finset.mem_erase.mp hk₃_mem2).1
    omega
  obtain ⟨hk₁_ge, n₁, hn₁, hc₁⟩ := mem_leftInteriorCols_iff.mp hk₁_mem
  obtain ⟨_, n₂, hn₂, hc₂⟩ := mem_leftInteriorCols_iff.mp hk₂_mem
  obtain ⟨_, n₃, hn₃, hc₃⟩ := mem_leftInteriorCols_iff.mp hk₃_mem
  exact ⟨k₁, k₂, k₃, n₁, n₂, n₃, hk₁_ge, hk12, hk23, hn₁, hn₂, hn₃, hc₁, hc₂, hc₃⟩

/-! ### Complete Elementary `ℤ[√3]` Pell Descent for `C(x, 2) = C(z, 4)` up to `10^{100}` -/

theorem pell24Pair_invariant (m : ℕ) :
    ((pell24Pair m).1 : ℤ) ^ 2 - 3 * ((pell24Pair m).2 : ℤ) ^ 2 = -2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    simp only [pell24Pair]
    push_cast
    linear_combination ih

theorem pell24Pair_snd_strictMono : StrictMono (fun m => (pell24Pair m).2) := by
  refine strictMono_nat_of_lt_succ (fun m => ?_)
  have hpos : ∀ k : ℕ, 1 ≤ (pell24Pair k).1 ∧ 1 ≤ (pell24Pair k).2 := by
    intro k
    induction k with
    | zero => decide
    | succ j ih => simp only [pell24Pair]; omega
  obtain ⟨hu, _⟩ := hpos m
  simp only [pell24Pair]
  omega

/-- **Lemma 3.1 (Complete `ℤ[√3]` Pell Descent):**
Every positive-integer solution `(u, s)` (`1 ≤ u`, `1 ≤ s`) to `u^2 - 3 * s^2 = -2` is equal to
`pell24Pair m` for some `m : ℕ`. -/
theorem pell24_complete {u s : ℕ} (hu : 1 ≤ u) (hs : 1 ≤ s)
    (hpell : (u : ℤ) ^ 2 - 3 * (s : ℤ) ^ 2 = -2) :
    ∃ m : ℕ, pell24Pair m = (u, s) := by
  induction s using Nat.strongRecOn generalizing u with
  | ind s ih =>
    rcases eq_or_lt_of_le hs with rfl | hs_gt1
    · norm_num at hpell
      have hu2 : (u : ℤ) ^ 2 = 1 := by linarith
      have hu1 : u = 1 := by nlinarith
      exact ⟨0, by simp [pell24Pair, hu1]⟩
    · -- Descent step for s ≥ 2: s < u < 2s and 2u > 3s!
      have hs_z : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs_gt1
      have hu_pos : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
      have hu_lt_2s : u < 2 * s := by
        have hsq : (u : ℤ) ^ 2 < (2 * (s : ℤ)) ^ 2 := by nlinarith
        nlinarith
      have h3s_lt_2u : 3 * s < 2 * u := by
        -- (2u)^2 = 12 s^2 - 8 > 9 s^2 for s ≥ 2!
        have hsq : (3 * (s : ℤ)) ^ 2 < (2 * (u : ℤ)) ^ 2 := by nlinarith
        nlinarith
      let u' : ℕ := 2 * u - 3 * s
      let s' : ℕ := 2 * s - u
      have hu'_pos : 1 ≤ u' := by omega
      have hs'_pos : 1 ≤ s' := by omega
      have hs'_lt : s' < s := by
        -- u > s since u^2 = 3s^2 - 2 > s^2 for s ≥ 2
        have : (s : ℤ) ^ 2 < (u : ℤ) ^ 2 := by nlinarith
        have : s < u := by nlinarith
        omega
      have hpell' : (u' : ℤ) ^ 2 - 3 * (s' : ℤ) ^ 2 = -2 := by
        have hu'_z : (u' : ℤ) = 2 * (u : ℤ) - 3 * (s : ℤ) := by omega
        have hs'_z : (s' : ℤ) = 2 * (s : ℤ) - (u : ℤ) := by omega
        rw [hu'_z, hs'_z]
        linear_combination hpell
      obtain ⟨m, hm⟩ := ih s' hs'_lt hu'_pos hs'_pos hpell'
      refine ⟨m + 1, ?_⟩
      simp only [pell24Pair, hm]
      ext <;> dsimp [u', s'] <;> omega

/-- Kernel-transparent binary-search integer square root on `[0, 2^fuel)`
(pure structural recursion, avoiding `Nat.sqrt`'s `WellFounded` non-reducibility in `decide`). -/
def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | fuel + 1, lo =>
    let mid := lo + (1 <<< fuel)
    if mid * mid ≤ n then
      isqrtAux n fuel mid
    else
      isqrtAux n fuel lo

lemma isqrtAux_invariant (n fuel lo : ℕ)
    (hlo : lo * lo ≤ n)
    (hhi : n < (lo + (1 <<< fuel)) * (lo + (1 <<< fuel))) :
    let r := isqrtAux n fuel lo
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  induction fuel generalizing lo with
  | zero =>
    simp only [isqrtAux, Nat.shiftLeft_zero] at hhi ⊢
    exact ⟨hlo, hhi⟩
  | succ f ih =>
    simp only [isqrtAux]
    have hshift : lo + (1 <<< (f + 1)) = lo + (1 <<< f) + (1 <<< f) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ]; omega
    split_ifs with hmid
    · exact ih (lo + (1 <<< f)) hmid (hshift ▸ hhi)
    · exact ih lo hlo (by omega)

lemma isqrtAux_sq {m fuel : ℕ} (hm : m < 1 <<< fuel) :
    isqrtAux (m * m) fuel 0 = m := by
  have hhi : m * m < (0 + (1 <<< fuel)) * (0 + (1 <<< fuel)) := by
    simpa only [sq, zero_add] using Nat.pow_lt_pow_left hm (by omega : 2 ≠ 0)
  obtain ⟨hle, hgt⟩ := isqrtAux_invariant (m * m) fuel 0 (by simp) hhi
  set r := isqrtAux (m * m) fuel 0
  rcases lt_trichotomy r m with hlt | heq | hgt_m
  · have h1 : r + 1 ≤ m := hlt
    exact absurd (lt_of_lt_of_le hgt (Nat.mul_le_mul h1 h1)) (lt_irrefl _)
  · exact heq
  · have h1 : m + 1 ≤ r := hgt_m
    have h2 : (m + 1) * (m + 1) ≤ r * r := Nat.mul_le_mul h1 h1
    have hlt_sq : m * m < (m + 1) * (m + 1) := by
      simpa only [sq] using Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega : 2 ≠ 0)
    exact absurd (lt_of_lt_of_le hlt_sq (le_trans h2 hle)) (lt_irrefl _)

lemma lt_of_sq_lt_sq_nat {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge
  exact absurd h (not_lt_of_ge (Nat.pow_le_pow_left (by omega) 2))

/-- Check that among `0 ≤ m < 89`, the ONLY `pell24Pair m = (u, s)` giving `x ≥ 4, z ≥ 8` with
`(2z - 3)^2 = 4u + 5` is `m = 3` (`u = 71, s = 41, x = 21, z = 10, t = 210`). -/
def checkPell24Le88 : Bool :=
  decide (3 * 10 ^ 50 < (pell24Pair 89).2) &&
  (List.range 89).all (fun m =>
    let (u, s) := pell24Pair m
    let w := isqrtAux (4 * u + 5) 90 0
    if decide (w * w = 4 * u + 5 ∧ (w + 3) % 2 = 0 ∧ 7 ≤ s ∧ 13 ≤ w) then
      decide (m = 3 ∧ u = 71 ∧ s = 41)
    else
      true)

set_option maxRecDepth 200000 in
theorem checkPell24Le88_true : checkPell24Le88 = true := by
  decide

/-- **Lemma 3.1 (`col2_eq_col4_unique_le_10_pow_100`):**
Across **all** `t ≤ 10 ^ 100` and all integers `x ≥ 4`, `z ≥ 8`, the **unique** solution to
`Nat.choose x 2 = t` and `Nat.choose z 4 = t` is `x = 21`, `z = 10`, `t = 210`
(proved 100% unconditionally in the Lean kernel). -/
theorem col2_eq_col4_unique_le_10_pow_100 {x z t : ℕ} (hx : 4 ≤ x) (hz : 8 ≤ z)
    (hc2 : Nat.choose x 2 = t) (hc4 : Nat.choose z 4 = t) (ht : t ≤ 10 ^ 100) :
    x = 21 ∧ z = 10 ∧ t = 210 := by
  have hs_sq : (2 * x - 1) ^ 2 = 8 * t + 1 := (col2_iff_sq (by omega)).mp hc2
  obtain ⟨u, hu_sq, hw_sq⟩ := (col4_iff_double_sq (by omega)).mp hc4
  set s := 2 * x - 1
  set w := 2 * z - 3
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have : u = 0 := by omega
    rw [this] at hu_sq; omega
  have hs7 : 7 ≤ s := by omega
  have hw13 : 13 ≤ w := by omega
  have hpell : (u : ℤ) ^ 2 - 3 * (s : ℤ) ^ 2 = -2 := by
    have h1 : (u : ℤ) ^ 2 = 24 * (t : ℤ) + 1 := by exact_mod_cast hu_sq
    have h2 : (s : ℤ) ^ 2 = 8 * (t : ℤ) + 1 := by exact_mod_cast hs_sq
    linarith
  obtain ⟨m, hm⟩ := pell24_complete hu_pos (by omega) hpell
  have hcert := checkPell24Le88_true
  unfold checkPell24Le88 at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hs89_gt, hall⟩
  have hm_lt : m < 89 := by
    have hs_lt : s < 3 * 10 ^ 50 := by
      refine lt_of_sq_lt_sq_nat ?_
      have hbd : 8 * 10 ^ 100 + 1 < (3 * 10 ^ 50) ^ 2 := by norm_num
      omega
    have hs_m : (pell24Pair m).2 = s := by rw [hm]
    by_contra hm_ge
    have hle_s : (pell24Pair 89).2 ≤ (pell24Pair m).2 :=
      pell24Pair_snd_strictMono.monotone (by omega)
    omega
  have hm_ok := List.all_eq_true.mp hall m (List.mem_range.mpr hm_lt)
  simp only [hm] at hm_ok
  have hu_lt : u < 5 * 10 ^ 50 := by
    refine lt_of_sq_lt_sq_nat ?_
    have hbd : 24 * 10 ^ 100 + 1 < (5 * 10 ^ 50) ^ 2 := by norm_num
    omega
  have hw_lt : w < 1 <<< 90 := by
    refine lt_of_sq_lt_sq_nat ?_
    have hbd : 4 * (5 * 10 ^ 50) + 5 < (1 <<< 90) ^ 2 := by decide
    omega
  have hw_sqrt : isqrtAux (4 * u + 5) 90 0 = w := by
    rw [← hw_sq, sq, isqrtAux_sq hw_lt]
  rw [hw_sqrt] at hm_ok
  have hcond : w * w = 4 * u + 5 ∧ (w + 3) % 2 = 0 ∧ 7 ≤ s ∧ 13 ≤ w :=
    ⟨by rw [← sq, hw_sq], by omega, hs7, hw13⟩
  simp only [hcond, and_self, ↓reduceIte, decide_eq_true_eq] at hm_ok
  rcases hm_ok with ⟨_, rfl, hs_val⟩
  have hx21 : x = 21 := by omega
  have hw17 : w * w = 289 := by linarith
  have hw_eq : w = 17 := by nlinarith
  have hz10 : z = 10 := by omega
  subst hx21; subst hz10
  have ht210 : Nat.choose 21 2 = 210 := by decide
  exact ⟨rfl, rfl, hc2.symm.trans ht210⟩

/-- Specialization of `col2_eq_col4_unique_le_10_pow_100` to `t ≤ 10 ^ 30`. -/
theorem col2_eq_col4_unique_le_10_pow_30 {x z t : ℕ} (hx : 4 ≤ x) (hz : 8 ≤ z)
    (hc2 : Nat.choose x 2 = t) (hc4 : Nat.choose z 4 = t) (ht : t ≤ 10 ^ 30) :
    x = 21 ∧ z = 10 ∧ t = 210 :=
  col2_eq_col4_unique_le_10_pow_100 hx hz hc2 hc4
    (le_trans ht (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Unconditional exclusion of columns `{2, 3, 4}` alone from producing `binomMult t ≥ 7`
anywhere up to `10 ^ 100`: `210` is not in column `3` (`C(11, 3) = 165 < 210 < 220 = C(12, 3)`). -/
theorem no_col234_triple_le_10_pow_100 {x y z t : ℕ} (hx : 4 ≤ x) (hy : 6 ≤ y) (hz : 8 ≤ z)
    (hc2 : Nat.choose x 2 = t) (hc3 : Nat.choose y 3 = t) (hc4 : Nat.choose z 4 = t) :
    10 ^ 100 < t := by
  by_contra hle
  have h210 := col2_eq_col4_unique_le_10_pow_100 hx hz hc2 hc4 (by omega)
  rcases h210 with ⟨_, _, rfl⟩
  have hc11 : Nat.choose 11 3 = 165 := by decide
  have hc12 : Nat.choose 12 3 = 220 := by decide
  rcases le_or_gt y 11 with hy11 | hy12
  · rcases eq_or_lt_of_le hy11 with rfl | hlt
    · omega
    · have := choose_strictMono_col (k := 3) (by omega) (by omega) hlt; omega
  · rcases eq_or_lt_of_le (show 12 ≤ y by omega) with rfl | hlt
    · omega
    · have := choose_strictMono_col (k := 3) (by omega) (by omega) hlt; omega

/-! ## 5. Prong 2: Zero-Float `N(t) ≤ 6` Soundness Theorem & Unconditional `t ≤ 10^6` Proof -/

/-- For `t ≤ 10 ^ 30`, exact integer square-root test for `k = 2` (`∃ x ≥ 4, Nat.choose x 2 = t`). -/
def hasCol2Bool (t : ℕ) : Bool :=
  let sr := isqrtAux (8 * t + 1) 54 0
  decide (sr * sr = 8 * t + 1 ∧ 7 ≤ sr)

lemma hasCol2Bool_true_of_choose {x t : ℕ} (hx : 4 ≤ x) (h : Nat.choose x 2 = t)
    (ht : t ≤ 10 ^ 30) :
    hasCol2Bool t = true := by
  have hsq := (col2_iff_sq (by omega)).mp h
  unfold hasCol2Bool
  have hsr_lt : 2 * x - 1 < 1 <<< 54 := by
    refine lt_of_sq_lt_sq_nat ?_
    have hbd : 8 * 10 ^ 30 + 1 < (1 <<< 54) ^ 2 := by decide
    omega
  have hsr : isqrtAux (8 * t + 1) 54 0 = 2 * x - 1 := by
    rw [← hsq, sq, isqrtAux_sq hsr_lt]
  rw [hsr, decide_eq_true_eq]
  exact ⟨by rw [← sq, hsq], by omega⟩

/-- Binary-search helper for the column-3 test. For `t ≤ 10 ^ 30`, the call with target `6 * t`, fuel 36
and lower endpoint 6 lets `hasCol3Bool` test `∃ y ≥ 6, Nat.choose y 3 = t` exactly. -/
def findCol3RowAux (target : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | fuel + 1, lo =>
    let step := 1 <<< fuel
    let mid := lo + step
    if mid * (mid - 1) * (mid - 2) ≤ target then
      findCol3RowAux target fuel mid
    else
      findCol3RowAux target fuel lo

def hasCol3Bool (t : ℕ) : Bool :=
  let y := findCol3RowAux (6 * t) 36 6
  decide (6 ≤ y ∧ y * (y - 1) * (y - 2) = 6 * t)

lemma findCol3_invariant (target fuel lo : ℕ)
    (hlo : lo * (lo - 1) * (lo - 2) ≤ target)
    (hhi : target < (lo + (1 <<< fuel)) * (lo + (1 <<< fuel) - 1) * (lo + (1 <<< fuel) - 2)) :
    let y := findCol3RowAux target fuel lo
    lo ≤ y ∧ y * (y - 1) * (y - 2) ≤ target ∧ target < (y + 1) * y * (y - 1) := by
  induction fuel generalizing lo with
  | zero =>
    simp only [findCol3RowAux, Nat.shiftLeft_zero] at hhi ⊢
    have h1 : lo + 1 - 1 = lo := by omega
    have h2 : lo + 1 - 2 = lo - 1 := by
      rcases lo with _ | _ | _
      · simp at hhi
      · simp at hhi
      · omega
    rw [h1, h2] at hhi
    exact ⟨le_rfl, hlo, hhi⟩
  | succ f ih =>
    simp only [findCol3RowAux]
    have hshift : 1 <<< (f + 1) = (1 <<< f) + (1 <<< f) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ]; omega
    split_ifs with hmid
    · obtain ⟨hle1, hle2, hgt⟩ := ih (lo + (1 <<< f)) hmid
        (by rwa [show lo + (1 <<< f) + (1 <<< f) = lo + (1 <<< (f + 1)) by omega])
      exact ⟨le_trans (Nat.le_add_right lo (1 <<< f)) hle1, hle2, hgt⟩
    · exact ih lo hlo (by omega)

lemma hasCol3Bool_true_of_choose {y t : ℕ} (hy : 6 ≤ y) (h : Nat.choose y 3 = t)
    (ht : t ≤ 10 ^ 30) :
    hasCol3Bool t = true := by
  have hfall := (col3_iff_falling (by omega)).mp h
  unfold hasCol3Bool
  have hlo : 6 * (6 - 1) * (6 - 2) ≤ 6 * t := by
    have hc6 : Nat.choose 6 3 = 20 := by decide
    have hge : 20 ≤ t := by
      rw [← h, ← hc6]; exact choose_mono_col hy
    omega
  have hhi : 6 * t < (6 + (1 <<< 36)) * (6 + (1 <<< 36) - 1) * (6 + (1 <<< 36) - 2) := by
    have hbound : 6 * 10 ^ 30 <
        (6 + (1 <<< 36)) * (6 + (1 <<< 36) - 1) * (6 + (1 <<< 36) - 2) := by decide
    omega
  obtain ⟨h6_le, hle, hgt⟩ := findCol3_invariant (6 * t) 36 6 hlo hhi
  set y₀ := findCol3RowAux (6 * t) 36 6
  have hy_eq : y₀ = y := by
    have hmon : ∀ a b : ℕ, 2 ≤ a → a < b → a * (a - 1) * (a - 2) < b * (b - 1) * (b - 2) := by
      intro a b ha2 hab
      have ha : ((a * (a - 1) * (a - 2) : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) * ((a : ℤ) - 2) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub ha2]; rfl
      have hb : ((b * (b - 1) * (b - 2) : ℕ) : ℤ) = (b : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) - 2) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (by omega : 2 ≤ b)]; rfl
      have hdiff :
          (b : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) - 2) - (a : ℤ) * ((a : ℤ) - 1) * ((a : ℤ) - 2) =
          ((b : ℤ) - (a : ℤ)) * (((b : ℤ) - (a : ℤ)) ^ 2 +
            3 * ((b : ℤ) - (a : ℤ)) * ((a : ℤ) - 2) + 3 * ((a : ℤ) - 2) ^ 2 +
            3 * ((b : ℤ) - (a : ℤ)) + 6 * ((a : ℤ) - 2) + 2) := by ring
      have hba : (1 : ℤ) ≤ (b : ℤ) - (a : ℤ) := by omega
      have ha2_z : (0 : ℤ) ≤ (a : ℤ) - 2 := by omega
      have hpos : ((a * (a - 1) * (a - 2) : ℕ) : ℤ) < ((b * (b - 1) * (b - 2) : ℕ) : ℤ) := by
        rw [ha, hb]; nlinarith
      exact Int.ofNat_lt.mp hpos
    rcases lt_trichotomy y₀ y with hlt | rfl | hgt_y
    · rcases eq_or_lt_of_le (show y₀ + 1 ≤ y by omega) with rfl | hlt2
      · have hsub1 : y₀ + 1 - 1 = y₀ := by omega
        rw [hsub1] at hfall
        have hsub2 : y₀ + 1 - 2 = y₀ - 1 := by omega
        rw [hsub2] at hfall
        omega
      · have := hmon (y₀ + 1) y (by omega) hlt2
        have hsub1 : y₀ + 1 - 1 = y₀ := by omega
        have hsub2 : y₀ + 1 - 2 = y₀ - 1 := by omega
        rw [hsub1, hsub2] at this
        omega
    · rfl
    · have := hmon y y₀ (by omega) hgt_y; omega
  rw [hy_eq, decide_eq_true_eq]
  exact ⟨hy, hfall⟩

/-- For `t ≤ 10 ^ 30`, exact integer double-square test for `k = 4` (`∃ z ≥ 8, Nat.choose z 4 = t`). -/
def hasCol4Bool (t : ℕ) : Bool :=
  let u := isqrtAux (24 * t + 1) 54 0
  let w := isqrtAux (4 * u + 5) 30 0
  decide (u * u = 24 * t + 1 ∧ w * w = 4 * u + 5 ∧ (w + 3) % 2 = 0 ∧ 13 ≤ w)

lemma hasCol4Bool_true_of_choose {z t : ℕ} (hz : 8 ≤ z) (h : Nat.choose z 4 = t)
    (ht : t ≤ 10 ^ 30) :
    hasCol4Bool t = true := by
  obtain ⟨u, hu1, hu2⟩ := (col4_iff_double_sq (by omega)).mp h
  unfold hasCol4Bool
  have hu_lt : u < 1 <<< 54 := by
    refine lt_of_sq_lt_sq_nat ?_
    have hbd : 24 * 10 ^ 30 + 1 < (1 <<< 54) ^ 2 := by decide
    omega
  have hu_sq : isqrtAux (24 * t + 1) 54 0 = u := by
    rw [← hu1, sq, isqrtAux_sq hu_lt]
  rw [hu_sq]
  dsimp only
  have hw_lt : 2 * z - 3 < 1 <<< 30 := by
    refine lt_of_sq_lt_sq_nat ?_
    have hbd : 4 * (1 <<< 54) + 5 < (1 <<< 30) ^ 2 := by decide
    omega
  have hw_sq : isqrtAux (4 * u + 5) 30 0 = 2 * z - 3 := by
    rw [← hu2, sq, isqrtAux_sq hw_lt]
  rw [hw_sq, decide_eq_true_eq]
  exact ⟨by rw [← sq, hu1], by rw [← sq, hu2], by omega, by omega⟩

/-- Transparent finite certificate predicate for the `k ≥ 5` left-half box up to `T`:
1. `T < C(2*(Kmax + 1), Kmax + 1)` (hence `k ≤ Kmax` whenever `k ≥ 5`, `2*k ≤ n` and `C(n,k) ≤ T`);
2. For each `5 ≤ k ≤ Kmax`, `2 * k ≤ rowCap k` and `T < C(rowCap k + 1, k)`;
3. Every pair `(n, k)` in that finite box (`5 ≤ k ≤ Kmax`, `2k ≤ n ≤ rowCap k`) with
   `c := C(n, k) ≤ T` and `c ≠ 3003` hits at most `2` left-half columns in `{2, 3, 4} ∪ [5, Kmax]`. -/
def HighColSieveCert (T Kmax : ℕ) (rowCap : ℕ → ℕ) : Prop :=
  T < Nat.choose (2 * (Kmax + 1)) (Kmax + 1) ∧
  (∀ k : ℕ, 5 ≤ k → k ≤ Kmax → 2 * k ≤ rowCap k ∧ T < Nat.choose (rowCap k + 1) k) ∧
  (∀ k n : ℕ, 5 ≤ k → k ≤ Kmax → 2 * k ≤ n → n ≤ rowCap k →
    let c := Nat.choose n k
    c ≤ T → c ≠ 3003 →
      (if hasCol2Bool c then 1 else 0) +
      (if hasCol3Bool c then 1 else 0) +
      (if hasCol4Bool c then 1 else 0) +
      ((Finset.Icc 5 Kmax).filter (fun k' =>
        (listIcc (2 * k') (rowCap k')).any (fun n' => decide (Nat.choose n' k' = c)))).card ≤ 2)

/-- **Theorem 3.2 (`zero_float_mult_cap_sound` — Prong 2 Zero-Float Multiplicity Soundness):**
For any bound `T ≤ 10 ^ 30`, if `HighColSieveCert T Kmax rowCap` holds, then **every** integer
`2 ≤ t ≤ T` with `t ≠ 3003` satisfies `binomMult t ≤ 6` (and no `t ≤ T` has `binomMult t = 7`). -/
theorem zero_float_mult_cap_sound {T Kmax : ℕ} {rowCap : ℕ → ℕ}
    (hT30 : T ≤ 10 ^ 30) (hcert : HighColSieveCert T Kmax rowCap) :
    ∀ t : ℕ, 2 ≤ t → t ≠ 3003 → t ≤ T → binomMult t ≤ 6 := by
  rcases hcert with ⟨hk_cap, hrow_cap, hbox⟩
  intro t _ hne3003 ht_le
  have ht30 : t ≤ 10 ^ 30 := le_trans ht_le hT30
  by_contra hgt6
  obtain ⟨k₁, k₂, k₃, n₁, n₂, n₃, hk₁_ge, hk12, hk23, hn₁, hn₂, hn₃, hc₁, hc₂, hc₃⟩ :=
    three_left_cols_of_binomMult_ge_seven (t := t) (by omega)
  rcases le_or_gt k₃ 4 with hk₃_small | hk₃_ge5
  · -- Case 2 (k₃ ≤ 4): forces (k₁, k₂, k₃) = (2, 3, 4), killed by Z[√3] Pell descent!
    have hk₁_eq : k₁ = 2 := by omega
    have hk₂_eq : k₂ = 3 := by omega
    have hk₃_eq : k₃ = 4 := by omega
    subst hk₁_eq; subst hk₂_eq; subst hk₃_eq
    have hgt100 := no_col234_triple_le_10_pow_100 hn₁ hn₂ hn₃ hc₁ hc₂ hc₃
    have h30_100 : 10 ^ 30 ≤ 10 ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · -- Case 1 (k₃ ≥ 5): (n₃, k₃) lies inside the verified high-column sieve box!
    have hk₃_le : k₃ ≤ Kmax := by
      by_contra hgt_k
      have h1 : Nat.choose (2 * (Kmax + 1)) (Kmax + 1) ≤ Nat.choose (2 * k₃) k₃ := by
        rcases eq_or_lt_of_le (show Kmax + 1 ≤ k₃ by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (centralBinom_strictMono hlt)
      have h2 := centralBinom_le_choose_of_two_mul_le hn₃
      omega
    have hn₃_le : n₃ ≤ rowCap k₃ := by
      obtain ⟨_, hcap⟩ := hrow_cap k₃ hk₃_ge5 hk₃_le
      by_contra hgt_n
      have hmon : Nat.choose (rowCap k₃ + 1) k₃ ≤ Nat.choose n₃ k₃ :=
        choose_mono_col (by omega)
      omega
    have hcount_le := hbox k₃ n₃ hk₃_ge5 hk₃_le hn₃ hn₃_le (hc₃.symm ▸ ht_le)
      (hc₃.symm ▸ hne3003)
    rw [hc₃] at hcount_le
    set F5 := (Finset.Icc 5 Kmax).filter (fun k' =>
      (listIcc (2 * k') (rowCap k')).any (fun n' => decide (Nat.choose n' k' = t)))
    have hmem_F5 : ∀ k n : ℕ, 5 ≤ k → 2 * k ≤ n → Nat.choose n k = t → k ∈ F5 := by
      intro k n hk5 h2k hch
      have hkle : k ≤ Kmax := by
        by_contra hgt_k
        have h1 : Nat.choose (2 * (Kmax + 1)) (Kmax + 1) ≤ Nat.choose (2 * k) k := by
          rcases eq_or_lt_of_le (show Kmax + 1 ≤ k by omega) with rfl | hlt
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
      · exact Or.inl ⟨rfl, by simp [hasCol2Bool_true_of_choose (by omega) hch ht30]⟩
      · exact Or.inr (Or.inl ⟨rfl, by simp [hasCol3Bool_true_of_choose (by omega) hch ht30]⟩)
      · exact Or.inr (Or.inr ⟨rfl, by simp [hasCol4Bool_true_of_choose (by omega) hch ht30]⟩)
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

/-- Exact `10 ^ 30` specialization (`Kmax = 51`):
under `HighColSieveCert (10 ^ 30) 51 rowCap`, `binomMult t ≤ 6` for all `3003 < t ≤ 10 ^ 30`
and all `2 ≤ t < 3003`. -/
theorem zero_float_mult_cap_10_pow_30 {rowCap : ℕ → ℕ}
    (hcert : HighColSieveCert (10 ^ 30) 51 rowCap) :
    ∀ t : ℕ, 2 ≤ t → t ≠ 3003 → t ≤ 10 ^ 30 → binomMult t ≤ 6 :=
  zero_float_mult_cap_sound le_rfl hcert

/-! ### Unconditional In-Kernel Verification up to `t ≤ 1,000,000` (`88` High-Column Pairs) -/

/-- Exact row caps for `T = 10 ^ 6` across `5 ≤ k ≤ 11`. -/
def rowCapMillion : ℕ → ℕ
  | 5 => 43
  | 6 => 32
  | 7 => 27
  | 8 => 24
  | 9 => 23
  | 10 => 22
  | 11 => 22
  | k => 2 * k

/-- Computable boolean checker for `HighColSieveCert`. -/
def checkHighColSieveBool (T Kmax : ℕ) (rowCap : ℕ → ℕ) : Bool :=
  decide (T < Nat.choose (2 * (Kmax + 1)) (Kmax + 1)) &&
  (listIcc 5 Kmax).all (fun k =>
    decide (2 * k ≤ rowCap k ∧ T < Nat.choose (rowCap k + 1) k)) &&
  (listIcc 5 Kmax).all (fun k =>
    (listIcc (2 * k) (rowCap k)).all (fun n =>
      let c := Nat.choose n k
      if decide (c ≤ T ∧ c ≠ 3003) then
        decide (
          (if hasCol2Bool c then 1 else 0) +
          (if hasCol3Bool c then 1 else 0) +
          (if hasCol4Bool c then 1 else 0) +
          ((Finset.Icc 5 Kmax).filter (fun k' =>
            (listIcc (2 * k') (rowCap k')).any
              (fun n' => decide (Nat.choose n' k' = c)))).card ≤ 2)
      else true))

theorem highColSieveCert_of_bool {T Kmax : ℕ} {rowCap : ℕ → ℕ}
    (h : checkHighColSieveBool T Kmax rowCap = true) :
    HighColSieveCert T Kmax rowCap := by
  unfold checkHighColSieveBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hk_cap, hcaps⟩, hbox⟩
  refine ⟨hk_cap, ?_, ?_⟩
  · intro k hk5 hkle
    have hmem : k ∈ listIcc 5 Kmax := mem_listIcc.mpr ⟨hk5, hkle⟩
    exact of_decide_eq_true (List.all_eq_true.mp hcaps k hmem)
  · intro k n hk5 hkle hn_lo hn_hi c hc_le hc_ne
    have hk_mem : k ∈ listIcc 5 Kmax := mem_listIcc.mpr ⟨hk5, hkle⟩
    have hn_mem : n ∈ listIcc (2 * k) (rowCap k) := mem_listIcc.mpr ⟨hn_lo, hn_hi⟩
    have hrow := List.all_eq_true.mp (List.all_eq_true.mp hbox k hk_mem) n hn_mem
    have hcond : (Nat.choose n k ≤ T ∧ Nat.choose n k ≠ 3003) = True := eq_true ⟨hc_le, hc_ne⟩
    simp only [hcond, ↓reduceIte, decide_eq_true_eq] at hrow
    exact hrow

set_option maxRecDepth 200000 in
theorem checkHighColSieveMillion_true :
    checkHighColSieveBool (10 ^ 6) 11 rowCapMillion = true := by
  decide

/-- **Unconditional In-Kernel Multiplicity Theorem up to `1,000,000`:**
Every integer `2 ≤ t ≤ 10 ^ 6` with `t ≠ 3003` satisfies `binomMult t ≤ 6` (proved 100%
unconditionally in the Lean kernel with zero `native_decide`). -/
theorem binomMult_le_six_of_le_million {t : ℕ} (ht2 : 2 ≤ t) (hne : t ≠ 3003)
    (ht : t ≤ 10 ^ 6) :
    binomMult t ≤ 6 :=
  zero_float_mult_cap_sound (Nat.pow_le_pow_right (by omega) (by omega))
    (highColSieveCert_of_bool checkHighColSieveMillion_true) t ht2 hne ht

/-- Specialization of `binomMult_le_six_of_le_million` to `t ≤ 5000`. -/
theorem binomMult_le_six_of_le_5000 {t : ℕ} (ht2 : 2 ≤ t) (hne : t ≠ 3003)
    (ht : t ≤ 5000) :
    binomMult t ≤ 6 :=
  binomMult_le_six_of_le_million ht2 hne (by omega)

/-- `3003` is unconditionally the **unique** integer in `[2, 10 ^ 6]` with `binomMult t ≥ 7`. -/
theorem unique_mult_ge_seven_le_million {t : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ 10 ^ 6) :
    7 ≤ binomMult t ↔ t = 3003 := by
  constructor
  · intro h7
    by_contra hne
    have h6 := binomMult_le_six_of_le_million ht2 hne ht
    omega
  · rintro rfl
    rw [binomMult_3003]
    omega

/-- Exact multiplicity `6` for the classic small `OEIS A003015` values `120` and `210`. -/
theorem binomMult_120 : binomMult 120 = 6 := by
  have hle : binomMult 120 ≤ 6 := binomMult_le_six_of_le_million (by omega) (by omega) (by omega)
  let S : Finset (ℕ × ℕ) := {(120, 1), (120, 119), (16, 2), (16, 14), (10, 3), (10, 7)}
  have hsub : (↑S : Set (ℕ × ℕ)) ⊆ binomSolutions 120 := by
    intro p hp
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega, by dsimp only; exact Nat.choose_one_right _⟩
    · exact ⟨by omega, by omega, by
        dsimp only
        rw [show (119 : ℕ) = 120 - 1 by rfl, Nat.choose_symm (by omega)]
        exact Nat.choose_one_right _⟩
    · exact ⟨by omega, by omega, by dsimp only; decide⟩
    · exact ⟨by omega, by omega, by dsimp only; decide⟩
    · exact ⟨by omega, by omega, by dsimp only; decide⟩
    · exact ⟨by omega, by omega, by dsimp only; decide⟩
  have hcard : S.card = 6 := by decide
  have hge : 6 ≤ binomMult 120 := by
    rw [binomMult, ← hcard, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (binomSolutions_finite 120)
  omega

theorem binomMult_210 : binomMult 210 = 6 := by
  have hle : binomMult 210 ≤ 6 := binomMult_le_six_of_le_million (by omega) (by omega) (by omega)
  let S : Finset (ℕ × ℕ) := {(210, 1), (210, 209), (21, 2), (21, 19), (10, 4), (10, 6)}
  have hsub : (↑S : Set (ℕ × ℕ)) ⊆ binomSolutions 210 := by
    intro p hp
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega, by dsimp only; exact Nat.choose_one_right _⟩
    · exact ⟨by omega, by omega, by
        dsimp only
        rw [show (209 : ℕ) = 210 - 1 by rfl, Nat.choose_symm (by omega)]
        exact Nat.choose_one_right _⟩
    · exact ⟨by omega, by omega, by dsimp only; decide⟩
    · exact ⟨by omega, by omega, by dsimp only; decide⟩
    · exact ⟨by omega, by omega, by dsimp only; decide⟩
    · exact ⟨by omega, by omega, by dsimp only; decide⟩
  have hcard : S.card = 6 := by decide
  have hge : 6 ≤ binomMult 210 := by
    rw [binomMult, ← hcard, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (binomSolutions_finite 210)
  omega

end SingmasterMultiplicity
