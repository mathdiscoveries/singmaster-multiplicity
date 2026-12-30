/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SingmasterMultiplicity.Defs
public import SingmasterMultiplicity.FibonacciAndSlope

import Mathlib.Tactic

/-!
# Siegel-Free Diagonal Runge Invariant `W_g(m, k)` — All-`g ≥ 2` Finiteness & `2 ≤ g ≤ 10` Emptiness

Formalizes the Siegel-free diagonal Runge barrier, shift-ratio monotonicity, and all-`g`
degree-jump exclusions:

1. **Diagonal Runge Quadratic Invariant `W_g(m, k)` & `g = 1` Pell Equivalence:**
   - `W g m k := 2 * (m^2 - m * k - k^2) - (5 * g - 1) * m - 2 * k`;
   - At `g = 1`: `W 1 m k = -2 * shiftPolyZ 1 1 m k`, giving
     `W 1 m k = 0 ↔ IsShiftSolution 1 1 m k` for all `1 ≤ k`, `2 ≤ m`;
   - Exact four-value mod-`12` fractional spectrum:
     `12 * wLo g ≤ -(g - 1) * (25 * g + 1)` and `-(g - 1) * (25 * g + 1) + 3 ≤ 12 * wHi g`,
     proving `wHi g - limitLg g ≥ 1 / 4` for **every** natural number `g`.
2. **Universal Shift-Ratio Monotonicity (`shiftRatio_strictMono` & Bracket Lemma):**
   - For all `d, e ≥ 1` and real `k > 0`, `m ↦ R_{d,e,k}(m)` is strictly increasing on
     `[d + e - 1, ∞)`, yielding sign
     separation and the integer bracket criterion `shiftPolyZ_ne_zero_of_bracket`.
3. **All-`g ≥ 2` Explicit Siegel-Free Runge Finiteness (`diagonal_runge_finite_all_g`):**
   - Purely algebraic proof (zero Siegel, zero Chabauty, zero logarithms, zero derivatives!) via
     symmetric midpoint pairing, exact Faulhaber identities, elementary
     Weierstrass product inequalities, and manifestly positive remainder polynomials at
     `k ≥ 5 * g ^ 3`: for **every** `g ≥ 2` and `IsShiftSolution g g m k`, `k < 5 * g ^ 3` and
     `m < 16 * g ^ 3`, so `{ (m, k) : ℕ × ℕ | IsShiftSolution g g m k }` is unconditionally
     `Set.Finite`.
4. **Complete Zero-Solution Emptiness for `2 ≤ g ≤ 10` (`diagonal_shift_empty_2_to_10`) &
   All-`g ≥ 2` Small-Column Degree-Jump (`diagonal_col1_empty_all_g`, `diagonal_col2_empty_all_g`):**
   - Verified quadratic-surd norm + Taylor-shift positivity certificate over `List ℤ` paired with
     exact small-`k` integer brackets (`K_0 = 2, 3, 6, 19, 8, 38, 26, 23, 41`), proving
     `¬ IsShiftSolution g g m k` across **all** `2 ≤ g ≤ 10` and **all** `m, k : ℕ` in the kernel
     (zero `native_decide`);
   - Degree-jump column obstruction: `¬ IsShiftSolution g g m k` for all `g ≥ (k + 1) * 2 ^ k - k`, which
     together with `2 ≤ g ≤ 10` proves complete emptiness of columns `k = 1` and `k = 2` across
     **every** `g ≥ 2`.
-/

@[expose] public section

namespace SingmasterMultiplicity

/-! ## 1. Diagonal Runge Quadratic Invariant `W_g(m, k)` and `1/4` Fractional Gap -/

/-- Real-valued extension of `W_g(m, k)` along continuous curves `m_*(k)`. -/
def WReal (g : ℕ) (m k : ℝ) : ℝ :=
  2 * (m ^ 2 - m * k - k ^ 2) - (5 * (g : ℝ) - 1) * m - 2 * k

theorem WReal_intCast (g : ℕ) (m k : ℤ) :
    WReal g (m : ℝ) (k : ℝ) = (W g m k : ℝ) := by
  simp [WReal, W]

theorem WReal_natCast (g m k : ℕ) :
    WReal g (m : ℝ) (k : ℝ) = (W g (m : ℤ) (k : ℤ) : ℝ) := by
  simp [WReal, W]

/-- At `g = 1`, `W 1 m k = -2 * shiftPolyZ 1 1 m k` identically. -/
theorem W_one_eq_neg_two_mul_shiftPolyZ (m k : ℤ) :
    W 1 m k = -2 * shiftPolyZ 1 1 m k := by
  rw [W, shiftPolyZ_one_one]
  ring

/-- At `g = 1`, `W 1 m k = 0 ↔ IsShiftSolution 1 1 m k` for all `1 ≤ k`, `2 ≤ m`. -/
theorem W_one_eq_zero_iff_shift_1_1 {m k : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    W 1 (m : ℤ) (k : ℤ) = 0 ↔ IsShiftSolution 1 1 m k := by
  rw [isShiftSolution_iff_shiftPolyZ, W_one_eq_neg_two_mul_shiftPolyZ]
  constructor
  · intro hw
    exact ⟨hk, hm, by omega⟩
  · rintro ⟨_, _, hp⟩
    omega

/-- Asymptotic rational limit `L_g = -(g - 1) * (25 * g + 1) / 12` of `W_g(m_*(k), k)`. -/
def limitLg (g : ℕ) : ℚ :=
  (numLg g : ℚ) / 12

/-- Four-value mod-`12` spectrum: `numLg g % 12 ∈ {0, 1, 4, 9}` for every `g : ℕ`; in particular
`numLg g % 12 ≤ 9`, so `12 * wLo g ≤ numLg g` and `numLg g + 3 ≤ 12 * wHi g`. -/
theorem numLg_mod_twelve_spectrum (g : ℕ) :
    numLg g % 12 = 0 ∨ numLg g % 12 = 1 ∨ numLg g % 12 = 4 ∨ numLg g % 12 = 9 := by
  unfold numLg
  set z : ℤ := (g : ℤ)
  set q : ℤ := z / 12
  set r : ℤ := z % 12
  have hz : z = 12 * q + r := by omega
  have hmod : (-(z - 1) * (25 * z + 1)) % 12 = (1 - r ^ 2) % 12 := by
    have hdiff : -(z - 1) * (25 * z + 1) - (1 - r ^ 2) =
        12 * (-300 * q ^ 2 - 50 * q * r + 24 * q - 2 * r ^ 2 + 2 * r) := by
      rw [hz]
      ring
    omega
  rw [hmod]
  have hr0 : 0 ≤ r := Int.emod_nonneg z (by norm_num)
  have hr12 : r < 12 := Int.emod_lt_of_pos z (by norm_num)
  interval_cases r <;> decide

theorem twelve_mul_wLo_le_and_wHi_gap (g : ℕ) :
    12 * wLo g ≤ numLg g ∧ numLg g + 3 ≤ 12 * wHi g := by
  unfold wHi wLo
  have hspec := numLg_mod_twelve_spectrum g
  omega

theorem limitLg_sandwich_real (g : ℕ) :
    (wLo g : ℝ) ≤ (limitLg g : ℝ) ∧ (limitLg g : ℝ) + (1 : ℝ) / 4 ≤ (wHi g : ℝ) := by
  obtain ⟨h1, h2⟩ := twelve_mul_wLo_le_and_wHi_gap g
  have h1r : (12 : ℝ) * (wLo g : ℝ) ≤ (numLg g : ℝ) := by exact_mod_cast h1
  have h2r : (numLg g : ℝ) + 3 ≤ (12 : ℝ) * (wHi g : ℝ) := by exact_mod_cast h2
  have hlg : (limitLg g : ℝ) = (numLg g : ℝ) / 12 := by simp [limitLg]
  rw [hlg]
  constructor <;> linarith

/-! ## 2. Real Shift Polynomial `shiftPolyR`, Ratio Monotonicity, & Bracket Criterion -/

/-- Real-valued shift curve polynomial `P_{d,e}(m, k)`. -/
def shiftPolyR (d e : ℕ) (m k : ℝ) : ℝ :=
  (∏ i ∈ Finset.range d, (m + k - (i : ℝ))) * (∏ j ∈ Finset.range e, (k + (j : ℝ) + 1)) -
    (∏ r ∈ Finset.range (d + e), (m - (r : ℝ)))

theorem shiftPolyR_intCast (d e : ℕ) (m k : ℤ) :
    shiftPolyR d e (m : ℝ) (k : ℝ) = (shiftPolyZ d e m k : ℝ) := by
  simp [shiftPolyR, shiftPolyZ]

theorem shiftPolyR_natCast (d e m k : ℕ) :
    shiftPolyR d e (m : ℝ) (k : ℝ) = (shiftPolyZ d e (m : ℤ) (k : ℤ) : ℝ) := by
  simp [shiftPolyR, shiftPolyZ]

/-- Denominator `∏_{i < d} (m + k - i)` is strictly positive for `k > 0` and `m ≥ d - 1`. -/
lemma prod_add_sub_pos {d : ℕ} {m k : ℝ} (hk : 0 < k) (hm : (d : ℝ) - 1 ≤ m) :
    0 < ∏ i ∈ Finset.range d, (m + k - (i : ℝ)) := by
  refine Finset.prod_pos ?_
  intro i hi
  have hi_le : i + 1 ≤ d := Finset.mem_range.mp hi
  have hi_r : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hi_le
  linarith

/-- Rising product `∏_{j < e} (k + j + 1)` is strictly positive for `k ≥ 0`. -/
lemma prod_k_add_pos {e : ℕ} {k : ℝ} (hk : 0 ≤ k) :
    0 < ∏ j ∈ Finset.range e, (k + (j : ℝ) + 1) := by
  refine Finset.prod_pos ?_
  intro j _
  positivity

/-- Falling product `∏_{r < D} (m - r)` is strictly positive for `m > D - 1`. -/
lemma prod_m_sub_pos {D : ℕ} {m : ℝ} (hm : (D : ℝ) - 1 < m) :
    0 < ∏ r ∈ Finset.range D, (m - (r : ℝ)) := by
  refine Finset.prod_pos ?_
  intro r hr
  have hr_le : r + 1 ≤ D := Finset.mem_range.mp hr
  have hr_r : (r : ℝ) ≤ (D : ℝ) - 1 := by
    have : (r : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hr_le
    linarith
  linarith

/-- At `m = D - 1` (`D ≥ 1`), `∏_{r < D} (m - r) = 0`. -/
lemma prod_m_sub_at_boundary {D : ℕ} (hD : 1 ≤ D) :
    (∏ r ∈ Finset.range D, (((D : ℝ) - 1) - (r : ℝ))) = 0 := by
  refine Finset.prod_eq_zero (i := D - 1) (Finset.mem_range.mpr (by omega)) ?_
  have : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub hD, Nat.cast_one]
  linarith

/-- Helper: product of nonnegative bounded factors over a `Finset`. -/
lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f₁ f₂ : ι → ℝ}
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

/-- Helper: product of factors in `[0, 1]` is `≤ 1`. -/
lemma prod_le_one_of_unit {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  have h := prod_le_prod_of_nonneg s h0 h1
  simpa using h

/-- Helper: product of strictly increasing positive factors over `Finset.range`. -/
lemma prod_range_lt_prod_range_of_pos {n : ℕ} (hn : 1 ≤ n) {f₁ f₂ : ℕ → ℝ}
    (hpos : ∀ i ∈ Finset.range n, 0 < f₁ i)
    (hlt : ∀ i ∈ Finset.range n, f₁ i < f₂ i) :
    (∏ i ∈ Finset.range n, f₁ i) < ∏ i ∈ Finset.range n, f₂ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m with
  | zero =>
    simpa using hlt 0 (Finset.mem_range.mpr (by omega))
  | succ m ih =>
    rw [Finset.prod_range_succ _ (m + 1), Finset.prod_range_succ _ (m + 1)]
    have hsub : ∀ i ∈ Finset.range (m + 1), i ∈ Finset.range (m + 1 + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    have h_ih := ih (fun i hi => hpos i (hsub i hi)) (fun i hi => hlt i (hsub i hi))
    have hp_prod : 0 < ∏ i ∈ Finset.range (m + 1), f₁ i :=
      Finset.prod_pos (fun i hi => hpos i (hsub i hi))
    have hp_last : 0 < f₁ (m + 1) := hpos (m + 1) (Finset.mem_range.mpr (by omega))
    have hlt_last : f₁ (m + 1) < f₂ (m + 1) := hlt (m + 1) (Finset.mem_range.mpr (by omega))
    calc
      (∏ i ∈ Finset.range (m + 1), f₁ i) * f₁ (m + 1)
        < (∏ i ∈ Finset.range (m + 1), f₂ i) * f₁ (m + 1) :=
          mul_lt_mul_of_pos_right h_ih hp_last
      _ < (∏ i ∈ Finset.range (m + 1), f₂ i) * f₂ (m + 1) :=
          mul_lt_mul_of_pos_left hlt_last (lt_trans hp_prod h_ih)

/-- Universal strict monotonicity of the ratio
`R_{d,e,k}(m) = (∏_{r < d+e} (m - r)) / (∏_{i < d} (m + k - i))` on `[d + e - 1, ∞)`. -/
theorem shiftRatio_strictMono {d e : ℕ} (he : 1 ≤ e) {k m₁ m₂ : ℝ}
    (hk : 0 < k) (hm₁ : ((d + e : ℕ) : ℝ) - 1 ≤ m₁) (h12 : m₁ < m₂) :
    (∏ r ∈ Finset.range (d + e), (m₁ - (r : ℝ))) /
        (∏ i ∈ Finset.range d, (m₁ + k - (i : ℝ))) <
      (∏ r ∈ Finset.range (d + e), (m₂ - (r : ℝ))) /
        (∏ i ∈ Finset.range d, (m₂ + k - (i : ℝ))) := by
  have hd_le : (d : ℝ) - 1 ≤ m₁ := by
    have : (d : ℝ) ≤ ((d + e : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right d e
    linarith
  have hden₁ : 0 < ∏ i ∈ Finset.range d, (m₁ + k - (i : ℝ)) := prod_add_sub_pos hk hd_le
  have hden₂ : 0 < ∏ i ∈ Finset.range d, (m₂ + k - (i : ℝ)) :=
    prod_add_sub_pos hk (by linarith)
  have hnum₂ : 0 < ∏ r ∈ Finset.range (d + e), (m₂ - (r : ℝ)) :=
    prod_m_sub_pos (by linarith)
  rcases eq_or_lt_of_le hm₁ with hbound | hgt
  · rw [← hbound, prod_m_sub_at_boundary (by omega), zero_div]
    exact div_pos hnum₂ hden₂
  · -- Split range (d + e) into range d and tail of length e
    have hsplit : ∀ m : ℝ,
        (∏ r ∈ Finset.range (d + e), (m - (r : ℝ))) =
          (∏ i ∈ Finset.range d, (m - (i : ℝ))) *
            (∏ j ∈ Finset.range e, (m - ((d + j : ℕ) : ℝ))) := by
      intro m
      exact Finset.prod_range_add (fun r => m - (r : ℝ)) d e
    have hquot : ∀ m : ℝ, (d : ℝ) - 1 ≤ m →
        (∏ r ∈ Finset.range (d + e), (m - (r : ℝ))) /
            (∏ i ∈ Finset.range d, (m + k - (i : ℝ))) =
          (∏ i ∈ Finset.range d, ((m - (i : ℝ)) / (m + k - (i : ℝ)))) *
            (∏ j ∈ Finset.range e, (m - ((d + j : ℕ) : ℝ))) := by
      intro m hm
      rw [hsplit m, mul_div_right_comm, Finset.prod_div_distrib]
    rw [hquot m₁ hd_le, hquot m₂ (by linarith)]
    have htail_lt :
        (∏ j ∈ Finset.range e, (m₁ - ((d + j : ℕ) : ℝ))) <
          ∏ j ∈ Finset.range e, (m₂ - ((d + j : ℕ) : ℝ)) := by
      refine prod_range_lt_prod_range_of_pos he ?_ ?_
      · intro j hj
        have hj_le : d + j + 1 ≤ d + e := by
          have := Finset.mem_range.mp hj; omega
        have : ((d + j : ℕ) : ℝ) ≤ ((d + e : ℕ) : ℝ) - 1 := by
          have hcast : ((d + j : ℕ) : ℝ) + 1 ≤ ((d + e : ℕ) : ℝ) := by exact_mod_cast hj_le
          linarith
        linarith
      · intro j _
        linarith
    have hhead_le :
        (∏ i ∈ Finset.range d, ((m₁ - (i : ℝ)) / (m₁ + k - (i : ℝ)))) ≤
          ∏ i ∈ Finset.range d, ((m₂ - (i : ℝ)) / (m₂ + k - (i : ℝ))) := by
      refine prod_le_prod_of_nonneg (Finset.range d) ?_ ?_
      · intro i hi
        have hi_lt : i + 1 ≤ d + e := by
          have := Finset.mem_range.mp hi; omega
        have hi_r : (i : ℝ) ≤ ((d + e : ℕ) : ℝ) - 1 := by
          have hcast : (i : ℝ) + 1 ≤ ((d + e : ℕ) : ℝ) := by exact_mod_cast hi_lt
          linarith
        exact div_nonneg (by linarith) (by linarith)
      · intro i hi
        have hi_le : i + 1 ≤ d := Finset.mem_range.mp hi
        have hi_r : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hi_le
        have hd1 : 0 < m₁ + k - (i : ℝ) := by linarith
        have hd2 : 0 < m₂ + k - (i : ℝ) := by linarith
        rw [div_le_div_iff₀ hd1 hd2]
        nlinarith
    have hhead_pos :
        0 < ∏ i ∈ Finset.range d, ((m₂ - (i : ℝ)) / (m₂ + k - (i : ℝ))) := by
      refine Finset.prod_pos ?_
      intro i hi
      have hi_lt : i + 1 ≤ d + e := by
        have := Finset.mem_range.mp hi; omega
      have hi_r : (i : ℝ) ≤ ((d + e : ℕ) : ℝ) - 1 := by
        have hcast : (i : ℝ) + 1 ≤ ((d + e : ℕ) : ℝ) := by exact_mod_cast hi_lt
        linarith
      exact div_pos (by linarith) (by linarith)
    have htail_pos :
        0 < ∏ j ∈ Finset.range e, (m₁ - ((d + j : ℕ) : ℝ)) := by
      refine Finset.prod_pos ?_
      intro j hj
      have hj_le : d + j + 1 ≤ d + e := by
        have := Finset.mem_range.mp hj; omega
      have : ((d + j : ℕ) : ℝ) ≤ ((d + e : ℕ) : ℝ) - 1 := by
        have hcast : ((d + j : ℕ) : ℝ) + 1 ≤ ((d + e : ℕ) : ℝ) := by exact_mod_cast hj_le
        linarith
      linarith
    calc
      (∏ i ∈ Finset.range d, ((m₁ - (i : ℝ)) / (m₁ + k - (i : ℝ)))) *
          (∏ j ∈ Finset.range e, (m₁ - ((d + j : ℕ) : ℝ)))
        ≤ (∏ i ∈ Finset.range d, ((m₂ - (i : ℝ)) / (m₂ + k - (i : ℝ)))) *
            (∏ j ∈ Finset.range e, (m₁ - ((d + j : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hhead_le (le_of_lt htail_pos)
      _ < (∏ i ∈ Finset.range d, ((m₂ - (i : ℝ)) / (m₂ + k - (i : ℝ)))) *
            (∏ j ∈ Finset.range e, (m₂ - ((d + j : ℕ) : ℝ))) :=
          mul_lt_mul_of_pos_left htail_lt hhead_pos

/-- Sign-monotonicity corollary: on `[d + e - 1, ∞)` (`e ≥ 1, k > 0`), if `m₁ < m₂` and
`shiftPolyR d e m₂ k ≥ 0`, then `shiftPolyR d e m₁ k > 0`. -/
theorem shiftPolyR_pos_of_lt_of_nonneg {d e : ℕ} (he : 1 ≤ e) {k m₁ m₂ : ℝ}
    (hk : 0 < k) (hm₁ : ((d + e : ℕ) : ℝ) - 1 ≤ m₁) (h12 : m₁ < m₂)
    (h₂ : 0 ≤ shiftPolyR d e m₂ k) :
    0 < shiftPolyR d e m₁ k := by
  have hd_le : (d : ℝ) - 1 ≤ m₁ := by
    have : (d : ℝ) ≤ ((d + e : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right d e
    linarith
  have hden₁ : 0 < ∏ i ∈ Finset.range d, (m₁ + k - (i : ℝ)) := prod_add_sub_pos hk hd_le
  have hden₂ : 0 < ∏ i ∈ Finset.range d, (m₂ + k - (i : ℝ)) :=
    prod_add_sub_pos hk (by linarith)
  have hlt := shiftRatio_strictMono he hk hm₁ h12
  unfold shiftPolyR at h₂ ⊢
  have hrat₂ : (∏ r ∈ Finset.range (d + e), (m₂ - (r : ℝ))) /
      (∏ i ∈ Finset.range d, (m₂ + k - (i : ℝ))) ≤
      ∏ j ∈ Finset.range e, (k + (j : ℝ) + 1) := by
    rw [div_le_iff₀ hden₂, mul_comm]
    linarith
  have hrat₁ : (∏ r ∈ Finset.range (d + e), (m₁ - (r : ℝ))) /
      (∏ i ∈ Finset.range d, (m₁ + k - (i : ℝ))) <
      ∏ j ∈ Finset.range e, (k + (j : ℝ) + 1) := lt_of_lt_of_le hlt hrat₂
  rw [div_lt_iff₀ hden₁, mul_comm] at hrat₁
  linarith

/-- Contrapositive sign propagation: if `m₁ < m₂` on `[d + e - 1, ∞)` and
`shiftPolyR d e m₁ k ≤ 0`, then `shiftPolyR d e m₂ k < 0`. -/
theorem shiftPolyR_neg_of_lt_of_nonpos {d e : ℕ} (he : 1 ≤ e) {k m₁ m₂ : ℝ}
    (hk : 0 < k) (hm₁ : ((d + e : ℕ) : ℝ) - 1 ≤ m₁) (h12 : m₁ < m₂)
    (h₁ : shiftPolyR d e m₁ k ≤ 0) :
    shiftPolyR d e m₂ k < 0 := by
  by_contra hge
  have hnonneg : 0 ≤ shiftPolyR d e m₂ k := by linarith
  have hpos := shiftPolyR_pos_of_lt_of_nonneg he hk hm₁ h12 hnonneg
  linarith

/-- Integer bracket exclusion: if `d + e - 1 ≤ m₀`, `shiftPolyZ d e m₀ k > 0`, and
`shiftPolyZ d e (m₀ + 1) k < 0` (`e ≥ 1, k ≥ 1`), then `shiftPolyZ d e m k ≠ 0` for all
integers `m ≥ d + e`. -/
theorem shiftPolyZ_ne_zero_of_bracket {d e : ℕ} (he : 1 ≤ e) {k m₀ m : ℤ}
    (hk : 1 ≤ k) (hm₀ : ((d + e : ℕ) : ℤ) - 1 ≤ m₀)
    (hlo : 0 < shiftPolyZ d e m₀ k) (hhi : shiftPolyZ d e (m₀ + 1) k < 0)
    (hm : ((d + e : ℕ) : ℤ) ≤ m) :
    shiftPolyZ d e m k ≠ 0 := by
  intro hzero
  have hzr : shiftPolyR d e (m : ℝ) (k : ℝ) = 0 := by
    rw [shiftPolyR_intCast, hzero, Int.cast_zero]
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show (0 : ℤ) < k by omega)
  rcases le_or_gt m m₀ with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have hm_ge : ((d + e : ℕ) : ℝ) - 1 ≤ (m : ℝ) := by
        have : ((d + e : ℕ) : ℤ) - 1 ≤ m := by omega
        exact_mod_cast this
      have hlt_r : (m : ℝ) < (m₀ : ℝ) := by exact_mod_cast hlt
      have hneg := shiftPolyR_neg_of_lt_of_nonpos he hkr hm_ge hlt_r (by linarith)
      rw [shiftPolyR_intCast] at hneg
      have : shiftPolyZ d e m₀ k < 0 := by exact_mod_cast hneg
      omega
  · have hm1 : m₀ + 1 ≤ m := by omega
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · omega
    · have hm1_ge : ((d + e : ℕ) : ℝ) - 1 ≤ ((m₀ + 1 : ℤ) : ℝ) := by
        have : ((d + e : ℕ) : ℤ) - 1 ≤ m₀ + 1 := by omega
        exact_mod_cast this
      have hhi_r : shiftPolyR d e ((m₀ + 1 : ℤ) : ℝ) (k : ℝ) ≤ 0 := by
        rw [shiftPolyR_intCast]
        exact_mod_cast (le_of_lt hhi)
      have hlt_r : ((m₀ + 1 : ℤ) : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      have hneg := shiftPolyR_neg_of_lt_of_nonpos he hkr hm1_ge hlt_r hhi_r
      linarith

/-! ## 3. All-`g ≥ 2` Explicit Siegel-Free Runge Finiteness (`k < 5 * g ^ 3`) -/

/-- Symmetric midpoint pairing of `(∏_{i < g} (A - i))^2 = ∏_{i < g} (M^2 - δ_i^2)` where
`M = A - (g - 1) / 2` and `δ_i = (g - 1) / 2 - i`. -/
lemma prod_range_sub_sq_eq_midpoint (g : ℕ) (A : ℝ) :
    (∏ i ∈ Finset.range g, (A - (i : ℝ))) ^ 2 =
      ∏ i ∈ Finset.range g,
        ((A - ((g : ℝ) - 1) / 2) ^ 2 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2) := by
  have hrefl := Finset.prod_range_reflect (fun i => A - (i : ℝ)) g
  conv_lhs =>
    rw [sq]
    arg 2
    rw [← hrefl]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have hi_lt : i < g := Finset.mem_range.mp hi
  have hcast : ((g - 1 - i : ℕ) : ℝ) = (g : ℝ) - 1 - (i : ℝ) := by
    have h1 : i ≤ g - 1 := by omega
    have hg1 : 1 ≤ g := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub hg1, Nat.cast_one]
  rw [hcast]
  ring

/-- Symmetric midpoint pairing of `(∏_{j < g} (k + j + 1))^2 = ∏_{i < g} (M₂^2 - δ_i^2)` where
`M₂ = k + (g + 1) / 2`. -/
lemma prod_range_add_sq_eq_midpoint (g : ℕ) (k : ℝ) :
    (∏ j ∈ Finset.range g, (k + (j : ℝ) + 1)) ^ 2 =
      ∏ i ∈ Finset.range g,
        ((k + ((g : ℝ) + 1) / 2) ^ 2 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2) := by
  have hrefl := Finset.prod_range_reflect (fun j => k + (j : ℝ) + 1) g
  conv_lhs =>
    rw [sq]
    arg 2
    rw [← hrefl]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have hi_lt : i < g := Finset.mem_range.mp hi
  have hcast : ((g - 1 - i : ℕ) : ℝ) = (g : ℝ) - 1 - (i : ℝ) := by
    have h1 : i ≤ g - 1 := by omega
    have hg1 : 1 ≤ g := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub hg1, Nat.cast_one]
  rw [hcast]
  ring

/-- Symmetric midpoint pairing of `∏_{r < 2g} (m - r) = ∏_{s < g} (M_R^2 - h_s^2)` where
`M_R = m - (2g - 1) / 2` and `h_s = (2g - 1) / 2 - s`. -/
lemma prod_range_two_mul_eq_midpoint (g : ℕ) (m : ℝ) :
    (∏ r ∈ Finset.range (2 * g), (m - (r : ℝ))) =
      ∏ s ∈ Finset.range g,
        ((m - (2 * (g : ℝ) - 1) / 2) ^ 2 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2) := by
  have h2g : 2 * g = g + g := by omega
  rw [h2g, Finset.prod_range_add]
  have hrefl := Finset.prod_range_reflect (fun j => m - ((g + j : ℕ) : ℝ)) g
  rw [← hrefl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro s hs
  have hs_lt : s < g := Finset.mem_range.mp hs
  have hcast : ((g + (g - 1 - s) : ℕ) : ℝ) = 2 * (g : ℝ) - 1 - (s : ℝ) := by
    have h1 : s ≤ g - 1 := by omega
    have hg1 : 1 ≤ g := by omega
    rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_sub hg1, Nat.cast_one]
    ring
  rw [hcast]
  ring

/-- Exact Midpoint-Deficit Polynomial Identity:
`M_R^2 - M₁ * M₂ = W_g(m, k) / 2 + g * (5g - 4) / 4`. -/
theorem midpoint_deficit_identity (g : ℕ) (m k : ℝ) :
    (m - (2 * (g : ℝ) - 1) / 2) ^ 2 -
        (m + k - ((g : ℝ) - 1) / 2) * (k + ((g : ℝ) + 1) / 2) =
      WReal g m k / 2 + (g : ℝ) * (5 * (g : ℝ) - 4) / 4 := by
  unfold WReal
  ring

lemma sum_range_id_real (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

lemma sum_range_sq_real (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Exact Faulhaber sum `12 * ∑_{i < g} ((g - 1)/2 - i)^2 = g * (g^2 - 1)`. -/
lemma twelve_mul_sum_delta_sq (g : ℕ) :
    12 * (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2) =
      (g : ℝ) * ((g : ℝ) ^ 2 - 1) := by
  have hexp :
      (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2) =
        (∑ _i ∈ Finset.range g, (((g : ℝ) - 1) / 2) ^ 2) -
          ((g : ℝ) - 1) * (∑ i ∈ Finset.range g, (i : ℝ)) +
          (∑ i ∈ Finset.range g, (i : ℝ) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_range_id_real g, sum_range_sq_real g]
  ring

/-- Exact Faulhaber sum `12 * ∑_{s < g} ((2g - 1)/2 - s)^2 = g * (4g^2 - 1)`. -/
lemma twelve_mul_sum_h_sq (g : ℕ) :
    12 * (∑ s ∈ Finset.range g, ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2) =
      (g : ℝ) * (4 * (g : ℝ) ^ 2 - 1) := by
  have hexp :
      (∑ s ∈ Finset.range g, ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2) =
        (∑ _s ∈ Finset.range g, ((2 * (g : ℝ) - 1) / 2) ^ 2) -
          (2 * (g : ℝ) - 1) * (∑ s ∈ Finset.range g, (s : ℝ)) +
          (∑ s ∈ Finset.range g, (s : ℝ) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro s _
    ring
  rw [hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_range_id_real g, sum_range_sq_real g]
  ring

/-- Elementary Weierstrass lower bound: for `0 ≤ f i ≤ 1`, `1 - ∑ f i ≤ ∏ (1 - f i)`. -/
lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have h_ih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    calc
      1 - (f a + ∑ i ∈ t, f i)
        ≤ (1 - f a) * (1 - ∑ i ∈ t, f i) := by nlinarith
      _ ≤ (1 - f a) * ∏ i ∈ t, (1 - f i) :=
          mul_le_mul_of_nonneg_left h_ih (by linarith)

/-- Elementary Weierstrass upper-reciprocal bound: for `0 ≤ f i ≤ 1`,
`(∏ (1 - f i)) * (1 + ∑ f i) ≤ 1`. -/
lemma prod_one_sub_mul_one_add_sum_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, (1 - f i)) * (1 + ∑ i ∈ s, f i) ≤ 1 := by
  have h_add : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.prod_insert hat]
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
      have h_ih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      have hsum0 : 0 ≤ ∑ i ∈ t, f i :=
        Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      calc
        1 + (f a + ∑ i ∈ t, f i)
          ≤ (1 + f a) * (1 + ∑ i ∈ t, f i) := by nlinarith
        _ ≤ (1 + f a) * ∏ i ∈ t, (1 + f i) :=
            mul_le_mul_of_nonneg_left h_ih (by linarith)
  have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - f i) :=
    Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (h1 i hi))
  calc
    (∏ i ∈ s, (1 - f i)) * (1 + ∑ i ∈ s, f i)
      ≤ (∏ i ∈ s, (1 - f i)) * (∏ i ∈ s, (1 + f i)) :=
        mul_le_mul_of_nonneg_left h_add hprod_nonneg
    _ = ∏ i ∈ s, (1 - f i ^ 2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl ?_
        intro i _; ring
    _ ≤ 1 := by
        refine prod_le_one_of_unit s ?_ ?_
        · intro i hi
          have := h0 i hi; have := h1 i hi
          nlinarith
        · intro i _
          nlinarith [sq_nonneg (f i)]

/-- Bernoulli power specialization: for `0 ≤ z ≤ 1`, `1 - n * z ≤ (1 - z) ^ n` and
`(1 - z) ^ n * (1 + n * z) ≤ 1`. -/
lemma bernoulli_one_sub_bounds (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 - (n : ℝ) * z ≤ (1 - z) ^ n ∧ (1 - z) ^ n * (1 + (n : ℝ) * z) ≤ 1 := by
  have h1 := one_sub_sum_le_prod (Finset.range n) (fun _ => z)
    (fun _ _ => hz0) (fun _ _ => hz1)
  have h2 := prod_one_sub_mul_one_add_sum_le_one (Finset.range n) (fun _ => z)
    (fun _ _ => hz0) (fun _ _ => hz1)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.prod_const] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Exact Polynomial Quotients and Positive Remainders for `k ≥ 5 * g ^ 3` -/

/-- Exact quotient polynomial `LB_quo(g, k, m)` reducing the lower-bound numerator modulo
`24*(m^2 - m*k - k^2) - 12*(5g - 1)*m - 24*k + (g - 1)*(25g + 1)`. -/
def rungeLBQuo (g k m : ℝ) : ℝ :=
  -(944 * g ^ 7) - 3072 * g ^ 6 * k + 192 * g ^ 6 * m - 1633 * g ^ 6 - 4224 * g ^ 5 * k ^ 2 -
    1152 * g ^ 5 * k * m - 4320 * g ^ 5 * k - 384 * g ^ 5 * m ^ 2 - 36 * g ^ 5 -
    2688 * g ^ 4 * k ^ 2 - 2208 * g ^ 4 * k * m - 192 * g ^ 4 * k - 1416 * g ^ 4 * m ^ 2 -
    2064 * g ^ 4 * m + 411 * g ^ 4 + 3456 * g ^ 3 * k ^ 2 * m + 6144 * g ^ 3 * k ^ 2 +
    3456 * g ^ 3 * k * m ^ 2 + 6624 * g ^ 3 * k * m + 5616 * g ^ 3 * k + 1440 * g ^ 3 * m ^ 3 +
    3360 * g ^ 3 * m ^ 2 + 2016 * g ^ 3 * m + 744 * g ^ 3 + 1728 * g ^ 2 * k ^ 3 -
    1728 * g ^ 2 * k ^ 2 * m ^ 2 - 576 * g ^ 2 * k ^ 2 * m + 4368 * g ^ 2 * k ^ 2 -
    1728 * g ^ 2 * k * m ^ 3 - 2880 * g ^ 2 * k * m ^ 2 + 1248 * g ^ 2 * k * m +
    1968 * g ^ 2 * k - 576 * g ^ 2 * m ^ 4 - 1440 * g ^ 2 * m ^ 3 + 240 * g ^ 2 * m ^ 2 +
    1536 * g ^ 2 * m + 369 * g ^ 2 - 3456 * g * k ^ 2 * m - 3648 * g * k ^ 2 -
    3456 * g * k * m ^ 2 - 5472 * g * k * m - 3024 * g * k - 1440 * g * m ^ 3 -
    2976 * g * m ^ 2 - 2016 * g * m - 628 * g - 1728 * k ^ 3 + 1728 * k ^ 2 * m ^ 2 +
    576 * k ^ 2 * m - 1680 * k ^ 2 + 1728 * k * m ^ 3 + 2880 * k * m ^ 2 + 960 * k * m -
    432 * k + 576 * m ^ 4 + 1440 * m ^ 3 + 1176 * m ^ 2 + 336 * m - 11

def rungeLBC1 (g k : ℝ) : ℝ :=
  -(31488 * g ^ 8) - 173568 * g ^ 7 * k - 67644 * g ^ 7 - 331776 * g ^ 6 * k ^ 2 -
    268536 * g ^ 6 * k - 25524 * g ^ 6 - 221184 * g ^ 5 * k ^ 3 - 291456 * g ^ 5 * k ^ 2 +
    19008 * g ^ 5 * k + 34308 * g ^ 5 - 34560 * g ^ 4 * k ^ 3 + 243648 * g ^ 4 * k ^ 2 +
    194184 * g ^ 4 * k + 26316 * g ^ 4 + 248832 * g ^ 3 * k ^ 3 + 287424 * g ^ 3 * k ^ 2 +
    50688 * g ^ 3 * k - 4356 * g ^ 3 + 69120 * g ^ 2 * k ^ 4 + 120960 * g ^ 2 * k ^ 3 -
    60480 * g ^ 2 * k ^ 2 - 64008 * g ^ 2 * k - 10380 * g ^ 2 - 152064 * g * k ^ 3 -
    141120 * g * k ^ 2 - 41280 * g * k - 3780 * g - 69120 * k ^ 4 - 86400 * k ^ 3 -
    38016 * k ^ 2 - 6792 * k - 396

def rungeLBC0 (g k : ℝ) : ℝ :=
  16112 * g ^ 9 + 76800 * g ^ 8 * k + 18457 * g ^ 8 + 87552 * g ^ 7 * k ^ 2 +
    16224 * g ^ 7 * k - 22100 * g ^ 7 - 73728 * g ^ 6 * k ^ 3 - 177048 * g ^ 6 * k ^ 2 -
    171096 * g ^ 6 * k - 31420 * g ^ 6 - 147456 * g ^ 5 * k ^ 4 - 297216 * g ^ 5 * k ^ 3 -
    302688 * g ^ 5 * k ^ 2 - 79920 * g ^ 5 * k + 4332 * g ^ 5 - 23040 * g ^ 4 * k ^ 4 -
    29376 * g ^ 4 * k ^ 3 + 81720 * g ^ 4 * k ^ 2 + 94680 * g ^ 4 * k + 16746 * g ^ 4 +
    108288 * g ^ 3 * k ^ 4 + 245376 * g ^ 3 * k ^ 3 + 233856 * g ^ 3 * k ^ 2 +
    64512 * g ^ 3 * k + 3556 * g ^ 3 + 41472 * g ^ 2 * k ^ 5 + 115200 * g ^ 2 * k ^ 4 +
    134784 * g ^ 2 * k ^ 3 + 17784 * g ^ 2 * k ^ 2 - 16968 * g ^ 2 * k - 3556 * g ^ 2 -
    43776 * g * k ^ 4 - 114048 * g * k ^ 3 - 80928 * g * k ^ 2 - 21552 * g * k - 1900 * g -
    41472 * k ^ 5 - 92160 * k ^ 4 - 73152 * k ^ 3 - 26136 * k ^ 2 - 4152 * k - 227

def rungeUBQuo (g k m : ℝ) : ℝ :=
  -(944 * g ^ 7) - 3072 * g ^ 6 * k + 192 * g ^ 6 * m - 1055 * g ^ 6 - 4224 * g ^ 5 * k ^ 2 -
    1152 * g ^ 5 * k * m - 3360 * g ^ 5 * k - 384 * g ^ 5 * m ^ 2 - 1152 * g ^ 5 * m -
    852 * g ^ 5 + 2688 * g ^ 4 * k ^ 2 + 2208 * g ^ 4 * k * m + 2112 * g ^ 4 * k +
    1416 * g ^ 4 * m ^ 2 + 1584 * g ^ 4 * m + 585 * g ^ 4 - 3456 * g ^ 3 * k ^ 2 * m -
    1344 * g ^ 3 * k ^ 2 - 3456 * g ^ 3 * k * m ^ 2 - 3744 * g ^ 3 * k * m + 1032 * g ^ 3 * k -
    1440 * g ^ 3 * m ^ 3 - 2400 * g ^ 3 * m ^ 2 - 792 * g ^ 3 * m + 1080 * g ^ 3 -
    1728 * g ^ 2 * k ^ 3 + 1728 * g ^ 2 * k ^ 2 * m ^ 2 + 576 * g ^ 2 * k ^ 2 * m +
    3480 * g ^ 2 * k ^ 2 + 1728 * g ^ 2 * k * m ^ 3 + 2880 * g ^ 2 * k * m ^ 2 -
    528 * g ^ 2 * k * m + 4344 * g ^ 2 * k + 576 * g ^ 2 * m ^ 4 + 1440 * g ^ 2 * m ^ 3 +
    264 * g ^ 2 * m ^ 2 - 1080 * g ^ 2 * m + 906 * g ^ 2 + 12096 * g * k ^ 3 +
    7776 * g * k ^ 2 * m + 18528 * g * k ^ 2 + 5184 * g * k * m ^ 2 + 9216 * g * k * m +
    9024 * g * k + 1440 * g * m ^ 3 + 3648 * g * m ^ 2 + 2808 * g * m + 1472 * g +
    8640 * k ^ 4 + 5184 * k ^ 3 * m + 17280 * k ^ 3 + 7200 * k ^ 2 * m + 11760 * k ^ 2 -
    1728 * k * m ^ 3 - 1152 * k * m ^ 2 + 2640 * k * m + 3312 * k - 576 * m ^ 4 -
    1440 * m ^ 3 - 816 * m ^ 2 + 168 * m + 320

def rungeUBC1 (g k : ℝ) : ℝ :=
  -(31488 * g ^ 8) - 173568 * g ^ 7 * k - 56004 * g ^ 7 - 331776 * g ^ 6 * k ^ 2 -
    210696 * g ^ 6 * k - 32076 * g ^ 6 - 221184 * g ^ 5 * k ^ 3 - 187776 * g ^ 5 * k ^ 2 -
    65088 * g ^ 5 * k + 324 * g ^ 5 + 34560 * g ^ 4 * k ^ 3 - 36288 * g ^ 4 * k ^ 2 +
    69768 * g ^ 4 * k + 44748 * g ^ 4 - 110592 * g ^ 3 * k ^ 3 + 325440 * g ^ 3 * k ^ 2 +
    348480 * g ^ 3 * k + 74592 * g ^ 3 - 69120 * g ^ 2 * k ^ 4 + 763776 * g ^ 2 * k ^ 3 +
    1041984 * g ^ 2 * k ^ 2 + 422784 * g ^ 2 * k + 54816 * g ^ 2 + 829440 * g * k ^ 4 +
    1389312 * g * k ^ 3 + 821376 * g * k ^ 2 + 211584 * g * k + 19968 * g + 331776 * k ^ 5 +
    691200 * k ^ 4 + 539136 * k ^ 3 + 207360 * k ^ 2 + 39552 * k + 2880

def rungeUBC0 (g k : ℝ) : ℝ :=
  16112 * g ^ 9 + 76800 * g ^ 8 * k + 12647 * g ^ 8 + 87552 * g ^ 7 * k ^ 2 -
    7776 * g ^ 7 * k - 14852 * g ^ 7 - 73728 * g ^ 6 * k ^ 3 - 200808 * g ^ 6 * k ^ 2 -
    104232 * g ^ 6 * k - 20357 * g ^ 6 - 147456 * g ^ 5 * k ^ 4 - 274176 * g ^ 5 * k ^ 3 -
    133920 * g ^ 5 * k ^ 2 - 76968 * g ^ 5 * k - 24432 * g ^ 5 + 23040 * g ^ 4 * k ^ 4 +
    75456 * g ^ 4 * k ^ 3 - 151488 * g ^ 4 * k ^ 2 - 127584 * g ^ 4 * k - 15846 * g ^ 4 -
    16128 * g ^ 3 * k ^ 4 - 319104 * g ^ 3 * k ^ 3 - 230688 * g ^ 3 * k ^ 2 -
    3744 * g ^ 3 * k + 13312 * g ^ 3 - 41472 * g ^ 2 * k ^ 5 - 101376 * g ^ 2 * k ^ 4 +
    184320 * g ^ 2 * k ^ 3 + 353952 * g ^ 2 * k ^ 2 + 163680 * g ^ 2 * k + 23680 * g ^ 2 +
    290304 * g * k ^ 5 + 868608 * g * k ^ 4 + 976896 * g * k ^ 3 + 510336 * g * k ^ 2 +
    126720 * g * k + 12128 * g + 207360 * k ^ 6 + 622080 * k ^ 5 + 752256 * k ^ 4 +
    472320 * k ^ 3 + 163584 * k ^ 2 + 29568 * k + 2144

lemma rungeLB_poly_identity (g k m : ℝ) :
    let N₁ := 2 * m + 2 * k - g + 1
    let N₂ := 2 * k + g + 1
    let N_R := 2 * m - 2 * g + 1
    let An := 5 * g ^ 2 + 1
    let Bn := g ^ 2 - 1
    let En := 8 * g ^ 2 - 2
    let q₀ := 24 * (m ^ 2 - m * k - k ^ 2) - 12 * (5 * g - 1) * m - 24 * k +
      (g - 1) * (25 * g + 1)
    72 * (3 * N_R ^ 2 * ((En - An) * N₁ ^ 2 * N₂ ^ 2 - Bn * N_R ^ 2 * N₂ ^ 2 -
          Bn * N_R ^ 2 * N₁ ^ 2) -
        g * (An * N₁ ^ 2 * N₂ ^ 2 + Bn * N_R ^ 2 * N₂ ^ 2 + Bn * N_R ^ 2 * N₁ ^ 2) * En) =
      rungeLBQuo g k m * q₀ + rungeLBC1 g k * m + rungeLBC0 g k := by
  dsimp only [rungeLBQuo, rungeLBC1, rungeLBC0]
  ring

lemma rungeUB_poly_identity (g k m : ℝ) :
    let N₁ := 2 * m + 2 * k - g + 1
    let N₂ := 2 * k + g + 1
    let N_R := 2 * m - 2 * g + 1
    let Ahn := 5 * g ^ 2 + 4
    let Bn := g ^ 2 - 1
    let En := 8 * g ^ 2 - 2
    let qₕ := 24 * (m ^ 2 - m * k - k ^ 2) - 12 * (5 * g - 1) * m - 24 * k +
      (g - 1) * (25 * g + 1) - 3
    72 * (3 * N_R ^ 2 * ((Ahn - En) * N₁ ^ 2 * N₂ ^ 2 + Bn * N_R ^ 2 * N₂ ^ 2 +
          Bn * N_R ^ 2 * N₁ ^ 2) -
        g * (Ahn * N₁ ^ 2 * N₂ ^ 2 + Bn * N_R ^ 2 * N₂ ^ 2 + Bn * N_R ^ 2 * N₁ ^ 2) * En) =
      rungeUBQuo g k m * qₕ + rungeUBC1 g k * m + rungeUBC0 g k := by
  dsimp only [rungeUBQuo, rungeUBC1, rungeUBC0]
  ring

lemma rungeLBC1_pos {g k : ℝ} (hg : 2 ≤ g) (hk : 5 * g ^ 3 ≤ k) :
    0 < rungeLBC1 g k := by
  set gp : ℝ := g - 2
  set kp : ℝ := k - 5 * g ^ 3
  have hgp : 0 ≤ gp := by linarith
  have hkp : 0 ≤ kp := by linarith
  have hg_eq : g = gp + 2 := by linarith
  have hk_eq : k = kp + 5 * (gp + 2) ^ 3 := by rw [← hg_eq]; linarith
  have hexp : rungeLBC1 g k =
      134519778972 + 24429534552 * kp + 1300105728 * kp ^ 2 + 27630720 * kp ^ 3 +
      207360 * kp ^ 4 + 1055894216508 * gp + 146260096416 * gp * kp +
      5693637312 * gp * kp ^ 2 + 78520320 * gp * kp ^ 3 + 276480 * gp * kp ^ 4 +
      3763024046604 * gp ^ 2 + 391547613240 * gp ^ 2 * kp + 10680342336 * gp ^ 2 * kp ^ 2 +
      85387392 * gp ^ 2 * kp ^ 3 + 69120 * gp ^ 2 * kp ^ 4 + 8119949369556 * gp ^ 3 +
      621249883200 * gp ^ 3 * kp + 11272569408 * gp ^ 3 * kp ^ 2 +
      45038592 * gp ^ 3 * kp ^ 3 + 11899071344916 * gp ^ 4 + 650887747944 * gp ^ 4 * kp +
      7346271168 * gp ^ 4 * kp ^ 2 + 11577600 * gp ^ 4 * kp ^ 3 + 12560349755100 * gp ^ 5 +
      473675925024 * gp ^ 5 * kp + 3032877312 * gp ^ 5 * kp ^ 2 + 1161216 * gp ^ 5 * kp ^ 3 +
      9867158581044 * gp ^ 6 + 244622151432 * gp ^ 6 * kp + 775401984 * gp ^ 6 * kp ^ 2 +
      5868105948588 * gp ^ 7 + 89721981312 * gp ^ 7 * kp + 112285440 * gp ^ 7 * kp ^ 2 +
      2657331576912 * gp ^ 8 + 22915704960 * gp ^ 8 * kp + 7050240 * gp ^ 8 * kp ^ 2 +
      912458166120 * gp ^ 9 + 3882608640 * gp ^ 9 * kp + 233972160960 * gp ^ 10 +
      392774400 * gp ^ 10 * kp + 43458048000 * gp ^ 11 + 17971200 * gp ^ 11 * kp +
      5528217600 * gp ^ 12 + 431136000 * gp ^ 13 + 15552000 * gp ^ 14 := by
    rw [hg_eq, hk_eq]
    unfold rungeLBC1
    ring
  rw [hexp]
  positivity

lemma rungeLBC0_pos {g k : ℝ} (hg : 2 ≤ g) (hk : 5 * g ^ 3 ≤ k) :
    0 < rungeLBC0 g k := by
  set gp : ℝ := g - 2
  set kp : ℝ := k - 5 * g ^ 3
  have hgp : 0 ≤ gp := by linarith
  have hkp : 0 ≤ kp := by linarith
  have hg_eq : g = gp + 2 := by linarith
  have hk_eq : k = kp + 5 * (gp + 2) ^ 3 := by rw [← hg_eq]; linarith
  have hexp : rungeLBC0 g k =
      1843912172853 + 523402596936 * kp + 40297192200 * kp ^ 2 + 1347782976 * kp ^ 3 +
      20943360 * kp ^ 4 + 124416 * kp ^ 5 + 18406965757716 * gp + 4018353548400 * gp * kp +
      240649375680 * gp * kp ^ 2 + 5914346112 * gp * kp ^ 3 + 59685120 * gp * kp ^ 4 +
      165888 * gp * kp ^ 5 + 83724353180244 * gp ^ 2 + 14109915638232 * gp ^ 2 * kp +
      643964069304 * gp ^ 2 * kp ^ 2 + 11128116096 * gp ^ 2 * kp ^ 3 +
      65138688 * gp ^ 2 * kp ^ 4 + 41472 * gp ^ 2 * kp ^ 5 + 232686667222140 * gp ^ 3 +
      30139514710992 * gp ^ 3 * kp + 1022547684096 * gp ^ 3 * kp ^ 2 +
      11783864448 * gp ^ 3 * kp ^ 3 + 34460928 * gp ^ 3 * kp ^ 4 + 445172133889970 * gp ^ 4 +
      43856754881400 * gp ^ 4 * kp + 1072825628760 * gp ^ 4 * kp ^ 2 +
      7702726464 * gp ^ 4 * kp ^ 3 + 8870400 * gp ^ 4 * kp ^ 4 + 624608089070500 * gp ^ 5 +
      46064579823264 * gp ^ 5 * kp + 781987186944 * gp ^ 5 * kp ^ 2 +
      3187646208 * gp ^ 5 * kp ^ 3 + 889344 * gp ^ 5 * kp ^ 4 + 667282844241428 * gp ^ 6 +
      36057998711880 * gp ^ 6 * kp + 404456590440 * gp ^ 6 * kp ^ 2 +
      816187392 * gp ^ 6 * kp ^ 3 + 555461939745620 * gp ^ 7 + 21386684407824 * gp ^ 7 * kp +
      148525324992 * gp ^ 7 * kp ^ 2 + 118241280 * gp ^ 7 * kp ^ 3 + 365239730918833 * gp ^ 8 +
      9664211693280 * gp ^ 8 * kp + 37962604800 * gp ^ 8 * kp ^ 2 + 7418880 * gp ^ 8 * kp ^ 3 +
      190979339033432 * gp ^ 9 + 3312334527120 * gp ^ 9 * kp + 6432929280 * gp ^ 9 * kp ^ 2 +
      79469036815320 * gp ^ 10 + 847861571520 * gp ^ 10 * kp + 650419200 * gp ^ 10 * kp ^ 2 +
      26180226981600 * gp ^ 11 + 157196678400 * gp ^ 11 * kp + 29721600 * gp ^ 11 * kp ^ 2 +
      6747359394600 * gp ^ 12 + 19956902400 * gp ^ 12 * kp + 1332272980800 * gp ^ 13 +
      1552896000 * gp ^ 13 * kp + 194662368000 * gp ^ 14 + 55872000 * gp ^ 14 * kp +
      19835424000 * gp ^ 15 + 1258560000 * gp ^ 16 + 37440000 * gp ^ 17 := by
    rw [hg_eq, hk_eq]
    unfold rungeLBC0
    ring
  rw [hexp]
  positivity

lemma rungeUBC1_pos {g k : ℝ} (hg : 2 ≤ g) (hk : 5 * g ^ 3 ≤ k) :
    0 < rungeUBC1 g k := by
  set gp : ℝ := g - 2
  set kp : ℝ := k - 5 * g ^ 3
  have hgp : 0 ≤ gp := by linarith
  have hkp : 0 ≤ kp := by linarith
  have hg_eq : g = gp + 2 := by linarith
  have hk_eq : k = kp + 5 * (gp + 2) ^ 3 := by rw [← hg_eq]; linarith
  have hexp : rungeUBC1 g k =
      39183916002048 + 4771029911040 * kp + 232099582464 * kp ^ 2 + 5639155200 * kp ^ 3 +
      68428800 * kp ^ 4 + 331776 * kp ^ 5 + 286696948533696 * gp + 27923050235520 * gp * kp +
      1018668783744 * gp * kp ^ 2 + 16497914112 * gp * kp ^ 3 + 100085760 * gp * kp ^ 4 +
      981550635330816 * gp ^ 2 + 75157615656000 * gp ^ 2 * kp + 1996318544832 * gp ^ 2 * kp ^ 2 +
      20260278144 * gp ^ 2 * kp ^ 3 + 49697280 * gp ^ 2 * kp ^ 4 + 2085637093792800 * gp ^ 3 +
      122994834382464 * gp ^ 3 * kp + 2291868991296 * gp ^ 3 * kp ^ 2 +
      13353596928 * gp ^ 3 * kp ^ 3 + 8294400 * gp ^ 3 * kp ^ 4 + 3075551727634308 * gp ^ 4 +
      136271882943528 * gp ^ 4 * kp + 1698039473472 * gp ^ 4 * kp ^ 2 +
      4977227520 * gp ^ 4 * kp ^ 3 + 3333621220103172 * gp ^ 5 +
      107666853877728 * gp ^ 5 * kp + 841670330112 * gp ^ 5 * kp ^ 2 +
      993724416 * gp ^ 5 * kp ^ 3 + 2743422519469932 * gp ^ 6 + 62190329244792 * gp ^ 6 * kp +
      279009805824 * gp ^ 6 * kp ^ 2 + 82944000 * gp ^ 6 * kp ^ 3 + 1745310320912868 * gp ^ 7 +
      26456297453952 * gp ^ 7 * kp + 59625642240 * gp ^ 7 * kp ^ 2 + 865301100614832 * gp ^ 8 +
      8225122930560 * gp ^ 8 * kp + 7451274240 * gp ^ 8 * kp ^ 2 + 334293761469720 * gp ^ 9 +
      1822195491840 * gp ^ 9 * kp + 414720000 * gp ^ 9 * kp ^ 2 + 99803992330560 * gp ^ 10 +
      273007238400 * gp ^ 10 * kp + 22610419200000 * gp ^ 11 + 24832051200 * gp ^ 11 * kp +
      3762163929600 * gp ^ 12 + 1036800000 * gp ^ 12 * kp + 433994976000 * gp ^ 13 +
      31033152000 * gp ^ 14 + 1036800000 * gp ^ 15 := by
    rw [hg_eq, hk_eq]
    unfold rungeUBC1
    ring
  rw [hexp]
  positivity

lemma rungeUBC0_pos {g k : ℝ} (hg : 2 ≤ g) (hk : 5 * g ^ 3 ≤ k) :
    0 < rungeUBC0 g k := by
  set gp : ℝ := g - 2
  set kp : ℝ := k - 5 * g ^ 3
  have hgp : 0 ≤ gp := by linarith
  have hkp : 0 ≤ kp := by linarith
  have hg_eq : g = gp + 2 := by linarith
  have hk_eq : k = kp + 5 * (gp + 2) ^ 3 := by rw [← hg_eq]; linarith
  have hexp : rungeUBC0 g k =
      948624683776128 + 140003265404160 * kp + 8601775399296 * kp ^ 2 + 281614724352 * kp ^ 3 +
      5181604992 * kp ^ 4 + 50803200 * kp ^ 5 + 207360 * kp ^ 6 + 8383000770007776 * gp +
      1030870420140672 * gp * kp + 50662385580672 * gp * kp ^ 2 + 1243813722624 * gp * kp ^ 3 +
      15255053568 * gp * kp ^ 4 + 74774016 * gp * kp ^ 5 + 35049859688735424 * gp ^ 2 +
      3550503751113888 * gp ^ 2 * kp + 137167994864736 * gp ^ 2 * kp ^ 2 +
      2451556488960 * gp ^ 2 * kp ^ 3 + 18835508736 * gp ^ 2 * kp ^ 4 +
      37283328 * gp ^ 2 * kp ^ 5 + 92118068109842160 * gp ^ 3 +
      7586625887502624 * gp ^ 3 * kp + 225693015180768 * gp ^ 3 * kp ^ 2 +
      2828836761984 * gp ^ 3 * kp ^ 3 + 12468010752 * gp ^ 3 * kp ^ 4 +
      6220800 * gp ^ 3 * kp ^ 5 + 170524170313817358 * gp ^ 4 +
      11245875150751536 * gp ^ 4 * kp + 251286000453792 * gp ^ 4 * kp ^ 2 +
      2105025782976 * gp ^ 4 * kp ^ 3 + 4661038080 * gp ^ 4 * kp ^ 4 +
      236082115535902244 * gp ^ 5 + 12248019450120504 * gp ^ 5 * kp +
      199406499293952 * gp ^ 5 * kp ^ 2 + 1047122604288 * gp ^ 5 * kp ^ 3 +
      931935744 * gp ^ 5 * kp ^ 4 + 253304930536861043 * gp ^ 6 +
      10123538353965144 * gp ^ 6 * kp + 115617835560600 * gp ^ 6 * kp ^ 2 +
      348050921472 * gp ^ 6 * kp ^ 3 + 77760000 * gp ^ 6 * kp ^ 4 +
      215350255738377228 * gp ^ 7 + 6465533926504224 * gp ^ 7 * kp +
      49341207396672 * gp ^ 7 * kp ^ 2 + 74509562880 * gp ^ 7 * kp ^ 3 +
      147047600811460943 * gp ^ 8 + 3216506823507360 * gp ^ 8 * kp +
      15378709420800 * gp ^ 8 * kp ^ 2 + 9317882880 * gp ^ 8 * kp ^ 3 +
      81241535854758152 * gp ^ 9 + 1246279318769520 * gp ^ 9 * kp +
      3413269946880 * gp ^ 9 * kp ^ 2 + 518400000 * gp ^ 9 * kp ^ 3 +
      36399703859495520 * gp ^ 10 + 372975278713920 * gp ^ 10 * kp +
      511955251200 * gp ^ 10 * kp ^ 2 + 13193153190304800 * gp ^ 11 +
      84654728006400 * gp ^ 11 * kp + 46582041600 * gp ^ 11 * kp ^ 2 +
      3839341230624600 * gp ^ 12 + 14104125734400 * gp ^ 12 * kp +
      1944000000 * gp ^ 12 * kp ^ 2 + 884820583684800 * gp ^ 13 +
      1628185536000 * gp ^ 13 * kp + 157924037088000 * gp ^ 14 +
      116436672000 * gp ^ 14 * kp + 21061498464000 * gp ^ 15 + 3888000000 * gp ^ 15 * kp +
      1976261760000 * gp ^ 16 + 116418240000 * gp ^ 17 + 3240000000 * gp ^ 18 := by
    rw [hg_eq, hk_eq]
    unfold rungeUBC0
    ring
  rw [hexp]
  positivity

/-- Upper root `m_w^+(k) = (2k + 5g - 1 + √((2k + 5g - 1)^2 + 8*(2k^2 + 2k + w))) / 4`
of `WReal g m k = w`. -/
noncomputable def rungeUpperRoot (g : ℕ) (w k : ℝ) : ℝ :=
  ((2 * k + 5 * (g : ℝ) - 1) +
    Real.sqrt ((2 * k + 5 * (g : ℝ) - 1) ^ 2 + 8 * (2 * k ^ 2 + 2 * k + w))) / 4

lemma rungeUpperRoot_spec {g : ℕ} {w k : ℝ}
    (hdisc : 0 ≤ (2 * k + 5 * (g : ℝ) - 1) ^ 2 + 8 * (2 * k ^ 2 + 2 * k + w)) :
    WReal g (rungeUpperRoot g w k) k = w := by
  unfold WReal rungeUpperRoot
  set D := (2 * k + 5 * (g : ℝ) - 1) ^ 2 + 8 * (2 * k ^ 2 + 2 * k + w)
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc
  linear_combination hsq / 8

/-- Helper bounds for Weierstrass terms `((g - 1)/2 - i)^2 ≤ M^2` and `((2g - 1)/2 - s)^2 ≤ M^2`. -/
lemma delta_sq_le_sq {g i : ℕ} {M : ℝ} (hi : i < g) (hM : (g : ℝ) / 2 ≤ M) :
    (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 ≤ M ^ 2 := by
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi1 : (i : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hi
  nlinarith

lemma h_sq_le_sq {g s : ℕ} {M : ℝ} (hs : s < g) (hM : (g : ℝ) ≤ M) :
    ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 ≤ M ^ 2 := by
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hs1 : (s : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hs
  nlinarith

lemma eight_le_cube_of_two_le {x : ℝ} (hx : 2 ≤ x) : 8 ≤ x ^ 3 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 3
  norm_num at h
  exact h

lemma div_twelve_div_eq_half (X M : ℝ) : (X / 12) / M = (X / (6 * M)) / 2 := by
  rw [div_div, div_div]
  congr 1
  ring

lemma E_le_one_of_gt_g3 {g M : ℝ} (hg : 2 ≤ g) (hM : g ^ 3 < M) :
    g * (4 * g ^ 2 - 1) / (6 * M ^ 2) ≤ 1 := by
  have hg3 : 8 ≤ g ^ 3 := eight_le_cube_of_two_le hg
  have hM_pos : 0 < M := by linarith
  rw [div_le_one (by positivity)]
  have hM2 : g ^ 3 * g ^ 3 < M ^ 2 := by
    rw [sq]
    exact mul_lt_mul'' hM hM (by linarith) (by linarith)
  have h8g3 : 8 * g ^ 3 ≤ g ^ 3 * g ^ 3 :=
    mul_le_mul_of_nonneg_right hg3 (by linarith)
  have hnum : g * (4 * g ^ 2 - 1) = 4 * g ^ 3 - g := by ring
  linarith

/-- For `g ≥ 2`, `k ≥ 5 * g ^ 3` and `w ≥ -(g - 1) * (25 * g + 1) / 12`, the upper root satisfies
`k + 2 * g < rungeUpperRoot g w k`, and the discriminant under its square root is positive. -/
lemma gt_k_add_two_g_of_rungeUpperRoot {g : ℕ} (hg : 2 ≤ g) {w k : ℝ}
    (hk : 5 * (g : ℝ) ^ 3 ≤ k) (hw : -((g : ℝ) - 1) * (25 * (g : ℝ) + 1) / 12 ≤ w) :
    k + 2 * (g : ℝ) < rungeUpperRoot g w k ∧
      0 < (2 * k + 5 * (g : ℝ) - 1) ^ 2 + 8 * (2 * k ^ 2 + 2 * k + w) := by
  unfold rungeUpperRoot
  have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg3 : (8 : ℝ) ≤ (g : ℝ) ^ 3 := eight_le_cube_of_two_le hg2
  set D := (2 * k + 5 * (g : ℝ) - 1) ^ 2 + 8 * (2 * k ^ 2 + 2 * k + w)
  have hgt_sq : (2 * k + 3 * (g : ℝ) + 1) ^ 2 < D := by
    dsimp [D]
    nlinarith
  have hD_pos : 0 < D := lt_trans (sq_pos_of_pos (by linarith)) hgt_sq
  refine ⟨?_, hD_pos⟩
  have hlt_sqrt : 2 * k + 3 * (g : ℝ) + 1 < Real.sqrt D :=
    Real.lt_sqrt_of_sq_lt hgt_sq
  linarith

/-- Standalone rational inequality `(1 - A - B - C) * (1 + E) > 1` on `WReal g m k = limitLg g`. -/
lemma rungeLB_rational_gt_one {g : ℕ} {k m : ℝ} (hg : 2 ≤ g) (hk : 5 * (g : ℝ) ^ 3 ≤ k)
    (hm_gt : k + 2 * (g : ℝ) < m)
    (hW : WReal g m k = -((g : ℝ) - 1) * (25 * (g : ℝ) + 1) / 12) :
    let M₁ := m + k - ((g : ℝ) - 1) / 2
    let M₂ := k + ((g : ℝ) + 1) / 2
    let M_R := m - (2 * (g : ℝ) - 1) / 2
    let A := 2 * (g : ℝ) * ((5 * (g : ℝ) ^ 2 + 1) / (24 * M_R ^ 2))
    let B := (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (12 * M₁ ^ 2)
    let C := (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (12 * M₂ ^ 2)
    let E := (g : ℝ) * (4 * (g : ℝ) ^ 2 - 1) / (6 * M_R ^ 2)
    1 < (1 - A - B - C) * (1 + E) := by
  intro M₁ M₂ M_R A B C E
  have hg_r : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg3 : (8 : ℝ) ≤ (g : ℝ) ^ 3 := eight_le_cube_of_two_le hg_r
  have hk_pos : 0 < k := by linarith only [hg3, hk]
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith only [hm_gt, hk_pos, hg_r]
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; linarith only [hk_pos, hg_r]
  have hMR_pos : 0 < M_R := by dsimp [M_R]; linarith only [hm_gt, hk_pos, hg_r]
  set N₁ := 2 * m + 2 * k - (g : ℝ) + 1
  set N₂ := 2 * k + (g : ℝ) + 1
  set N_R := 2 * m - 2 * (g : ℝ) + 1
  have hN1 : N₁ = 2 * M₁ := by dsimp [N₁, M₁]; ring
  have hN2 : N₂ = 2 * M₂ := by dsimp [N₂, M₂]; ring
  have hNR : N_R = 2 * M_R := by dsimp [N_R, M_R]; ring
  have hN1_pos : 0 < N₁ := by linarith only [hN1, hM₁_pos]
  have hN2_pos : 0 < N₂ := by linarith only [hN2, hM₂_pos]
  have hNR_pos : 0 < N_R := by linarith only [hNR, hMR_pos]
  have hA_eq : A = (g : ℝ) * (5 * (g : ℝ) ^ 2 + 1) / (3 * N_R ^ 2) := by
    dsimp [A]; rw [hNR]; field_simp; ring
  have hB_eq : B = (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (3 * N₁ ^ 2) := by
    dsimp [B]; rw [hN1]; field_simp; ring
  have hC_eq : C = (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (3 * N₂ ^ 2) := by
    dsimp [C]; rw [hN2]; field_simp; ring
  have hE_eq : E = (g : ℝ) * (8 * (g : ℝ) ^ 2 - 2) / (3 * N_R ^ 2) := by
    dsimp [E]; rw [hNR]; field_simp; ring
  have hq0 : 24 * (m ^ 2 - m * k - k ^ 2) - 12 * (5 * (g : ℝ) - 1) * m - 24 * k +
      ((g : ℝ) - 1) * (25 * (g : ℝ) + 1) = 0 := by
    unfold WReal at hW
    linarith only [hW]
  have hid := rungeLB_poly_identity (g : ℝ) k m
  dsimp only at hid
  rw [hq0, mul_zero, zero_add] at hid
  have hc1 := rungeLBC1_pos hg_r hk
  have hc0 := rungeLBC0_pos hg_r hk
  have hm_pos : 0 < m := by linarith only [hm_gt, hk_pos, hg_r]
  have hrem_pos : 0 < rungeLBC1 (g : ℝ) k * m + rungeLBC0 (g : ℝ) k := by positivity
  have hnum_pos :
      0 < 3 * N_R ^ 2 *
            (((8 * (g : ℝ) ^ 2 - 2) - (5 * (g : ℝ) ^ 2 + 1)) * N₁ ^ 2 * N₂ ^ 2 -
              ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₂ ^ 2 -
              ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₁ ^ 2) -
          (g : ℝ) * ((5 * (g : ℝ) ^ 2 + 1) * N₁ ^ 2 * N₂ ^ 2 +
            ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₂ ^ 2 +
            ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₁ ^ 2) * (8 * (g : ℝ) ^ 2 - 2) := by
    linarith only [hid, hrem_pos]
  have hclear :
      9 * N_R ^ 4 * N₁ ^ 2 * N₂ ^ 2 * (((1 - A - B - C) * (1 + E)) - 1) =
        (g : ℝ) * (3 * N_R ^ 2 *
            (((8 * (g : ℝ) ^ 2 - 2) - (5 * (g : ℝ) ^ 2 + 1)) * N₁ ^ 2 * N₂ ^ 2 -
              ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₂ ^ 2 -
              ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₁ ^ 2) -
          (g : ℝ) * ((5 * (g : ℝ) ^ 2 + 1) * N₁ ^ 2 * N₂ ^ 2 +
            ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₂ ^ 2 +
            ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₁ ^ 2) * (8 * (g : ℝ) ^ 2 - 2)) := by
    rw [hA_eq, hB_eq, hC_eq, hE_eq]
    field_simp
    ring
  have hden_pos : 0 < 9 * N_R ^ 4 * N₁ ^ 2 * N₂ ^ 2 := by positivity
  have hrhs_pos : 0 < 9 * N_R ^ 4 * N₁ ^ 2 * N₂ ^ 2 * (((1 - A - B - C) * (1 + E)) - 1) := by
    rw [hclear]
    exact mul_pos (by positivity) hnum_pos
  have hpos := pos_of_mul_pos_right hrhs_pos (le_of_lt hden_pos)
  linarith only [hpos]

/-- Standalone rational inequality `(1 + Aₕ + B + C) * (1 - E) > 1` on `WReal g m k = limitLg g + 1/4`. -/
lemma rungeUB_rational_gt_one {g : ℕ} {k m : ℝ} (hg : 2 ≤ g) (hk : 5 * (g : ℝ) ^ 3 ≤ k)
    (hm_gt : k + 2 * (g : ℝ) < m)
    (hW : WReal g m k = -((g : ℝ) - 1) * (25 * (g : ℝ) + 1) / 12 + 1 / 4) :
    let M₁ := m + k - ((g : ℝ) - 1) / 2
    let M₂ := k + ((g : ℝ) + 1) / 2
    let M_R := m - (2 * (g : ℝ) - 1) / 2
    let Aₕ := 2 * (g : ℝ) * ((5 * (g : ℝ) ^ 2 + 4) / (24 * M_R ^ 2))
    let B := (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (12 * M₁ ^ 2)
    let C := (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (12 * M₂ ^ 2)
    let E := (g : ℝ) * (4 * (g : ℝ) ^ 2 - 1) / (6 * M_R ^ 2)
    1 < (1 + Aₕ + B + C) * (1 - E) := by
  intro M₁ M₂ M_R Aₕ B C E
  have hg_r : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg3 : (8 : ℝ) ≤ (g : ℝ) ^ 3 := eight_le_cube_of_two_le hg_r
  have hk_pos : 0 < k := by linarith only [hg3, hk]
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith only [hm_gt, hk_pos, hg_r]
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; linarith only [hk_pos, hg_r]
  have hMR_pos : 0 < M_R := by dsimp [M_R]; linarith only [hm_gt, hk_pos, hg_r]
  set N₁ := 2 * m + 2 * k - (g : ℝ) + 1
  set N₂ := 2 * k + (g : ℝ) + 1
  set N_R := 2 * m - 2 * (g : ℝ) + 1
  have hN1 : N₁ = 2 * M₁ := by dsimp [N₁, M₁]; ring
  have hN2 : N₂ = 2 * M₂ := by dsimp [N₂, M₂]; ring
  have hNR : N_R = 2 * M_R := by dsimp [N_R, M_R]; ring
  have hN1_pos : 0 < N₁ := by linarith only [hN1, hM₁_pos]
  have hN2_pos : 0 < N₂ := by linarith only [hN2, hM₂_pos]
  have hNR_pos : 0 < N_R := by linarith only [hNR, hMR_pos]
  have hA_eq : Aₕ = (g : ℝ) * (5 * (g : ℝ) ^ 2 + 4) / (3 * N_R ^ 2) := by
    dsimp [Aₕ]; rw [hNR]; field_simp; ring
  have hB_eq : B = (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (3 * N₁ ^ 2) := by
    dsimp [B]; rw [hN1]; field_simp; ring
  have hC_eq : C = (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (3 * N₂ ^ 2) := by
    dsimp [C]; rw [hN2]; field_simp; ring
  have hE_eq : E = (g : ℝ) * (8 * (g : ℝ) ^ 2 - 2) / (3 * N_R ^ 2) := by
    dsimp [E]; rw [hNR]; field_simp; ring
  have hqh : 24 * (m ^ 2 - m * k - k ^ 2) - 12 * (5 * (g : ℝ) - 1) * m - 24 * k +
      ((g : ℝ) - 1) * (25 * (g : ℝ) + 1) - 3 = 0 := by
    unfold WReal at hW
    linarith only [hW]
  have hid := rungeUB_poly_identity (g : ℝ) k m
  dsimp only at hid
  rw [hqh, mul_zero, zero_add] at hid
  have hc1 := rungeUBC1_pos hg_r hk
  have hc0 := rungeUBC0_pos hg_r hk
  have hm_pos : 0 < m := by linarith only [hm_gt, hk_pos, hg_r]
  have hrem_pos : 0 < rungeUBC1 (g : ℝ) k * m + rungeUBC0 (g : ℝ) k := by positivity
  have hnum_pos :
      0 < 3 * N_R ^ 2 *
            (((5 * (g : ℝ) ^ 2 + 4) - (8 * (g : ℝ) ^ 2 - 2)) * N₁ ^ 2 * N₂ ^ 2 +
              ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₂ ^ 2 +
              ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₁ ^ 2) -
          (g : ℝ) * ((5 * (g : ℝ) ^ 2 + 4) * N₁ ^ 2 * N₂ ^ 2 +
            ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₂ ^ 2 +
            ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₁ ^ 2) * (8 * (g : ℝ) ^ 2 - 2) := by
    linarith only [hid, hrem_pos]
  have hclear :
      9 * N_R ^ 4 * N₁ ^ 2 * N₂ ^ 2 * (((1 + Aₕ + B + C) * (1 - E)) - 1) =
        (g : ℝ) * (3 * N_R ^ 2 *
            (((5 * (g : ℝ) ^ 2 + 4) - (8 * (g : ℝ) ^ 2 - 2)) * N₁ ^ 2 * N₂ ^ 2 +
              ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₂ ^ 2 +
              ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₁ ^ 2) -
          (g : ℝ) * ((5 * (g : ℝ) ^ 2 + 4) * N₁ ^ 2 * N₂ ^ 2 +
            ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₂ ^ 2 +
            ((g : ℝ) ^ 2 - 1) * N_R ^ 2 * N₁ ^ 2) * (8 * (g : ℝ) ^ 2 - 2)) := by
    rw [hA_eq, hB_eq, hC_eq, hE_eq]
    field_simp
    ring
  have hden_pos : 0 < 9 * N_R ^ 4 * N₁ ^ 2 * N₂ ^ 2 := by positivity
  have hrhs_pos : 0 < 9 * N_R ^ 4 * N₁ ^ 2 * N₂ ^ 2 * (((1 + Aₕ + B + C) * (1 - E)) - 1) := by
    rw [hclear]
    exact mul_pos (by positivity) hnum_pos
  have hpos := pos_of_mul_pos_right hrhs_pos (le_of_lt hden_pos)
  linarith only [hpos]

/-- On `g ≥ 2` and `k ≥ 5 * g ^ 3`, evaluating `shiftPolyR g g` at `m_0 = rungeUpperRoot g L_g k`
gives `shiftPolyR g g m_0 k > 0`. -/
theorem shiftPolyR_pos_at_limitLg {g : ℕ} (hg : 2 ≤ g) {k : ℝ} (hk : 5 * (g : ℝ) ^ 3 ≤ k) :
    0 < shiftPolyR g g (rungeUpperRoot g (limitLg g : ℝ) k) k := by
  set w₀ : ℝ := (limitLg g : ℝ)
  have hw₀_eq : w₀ = -((g : ℝ) - 1) * (25 * (g : ℝ) + 1) / 12 := by
    simp [w₀, limitLg, numLg]
  obtain ⟨hm_gt, hD_pos⟩ :=
    gt_k_add_two_g_of_rungeUpperRoot (w := w₀) hg hk (le_of_eq hw₀_eq.symm)
  set m := rungeUpperRoot g w₀ k
  have hW : WReal g m k = w₀ := rungeUpperRoot_spec (le_of_lt hD_pos)
  have hg_r : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg3_ge : (8 : ℝ) ≤ (g : ℝ) ^ 3 := eight_le_cube_of_two_le hg_r
  have hk_pos : 0 < k := by linarith only [hg3_ge, hk]
  set M₁ := m + k - ((g : ℝ) - 1) / 2
  set M₂ := k + ((g : ℝ) + 1) / 2
  set M_R := m - (2 * (g : ℝ) - 1) / 2
  have hMR_gt : k + (g : ℝ) < M_R := by dsimp [M_R]; linarith only [hm_gt, hg_r]
  have hM₁_gt : 2 * k + (g : ℝ) < M₁ := by dsimp [M₁]; linarith only [hm_gt, hg_r]
  have hM₂_gt : k + (g : ℝ) / 2 < M₂ := by dsimp [M₂]; linarith only [hg_r]
  have hM₁_pos : 0 < M₁ := by linarith only [hM₁_gt, hk_pos, hg_r]
  have hM₂_pos : 0 < M₂ := by linarith only [hM₂_gt, hk_pos, hg_r]
  have hMR_pos : 0 < M_R := by linarith only [hMR_gt, hk_pos, hg_r]
  -- Midpoint deficit D₀ = M_R^2 - M₁*M₂ = (5g^2 + 1) / 24
  have hdef : M_R ^ 2 - M₁ * M₂ = (5 * (g : ℝ) ^ 2 + 1) / 24 := by
    have hm_id := midpoint_deficit_identity g m k
    dsimp [M_R, M₁, M₂]
    rw [hm_id, hW, hw₀_eq]
    ring
  set z := (5 * (g : ℝ) ^ 2 + 1) / (24 * M_R ^ 2)
  have hz_eq : M₁ * M₂ / M_R ^ 2 = 1 - z := by
    have hmr_ne : M_R ^ 2 ≠ 0 := by positivity
    dsimp [z]
    have : M₁ * M₂ = M_R ^ 2 - (5 * (g : ℝ) ^ 2 + 1) / 24 := by linarith only [hdef]
    rw [this]
    field_simp
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    dsimp [z]
    rw [div_le_one (by positivity)]
    have hg_lt_MR : (g : ℝ) < M_R := by linarith only [hMR_gt, hk_pos]
    nlinarith only [hg_r, hg_lt_MR]
  have hbern := (bernoulli_one_sub_bounds (2 * g) hz0 hz1).1
  set A := 2 * (g : ℝ) * z
  set B := (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (12 * M₁ ^ 2)
  set C := (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (12 * M₂ ^ 2)
  set E := (g : ℝ) * (4 * (g : ℝ) ^ 2 - 1) / (6 * M_R ^ 2)
  have hP1 : 1 - B ≤ ∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2) := by
    have hsum : (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2) = B := by
      have hS : (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2) =
          (g : ℝ) * ((g : ℝ) ^ 2 - 1) / 12 := by linarith only [twelve_mul_sum_delta_sq g]
      rw [← Finset.sum_div, hS, div_div]
    rw [← hsum]
    refine one_sub_sum_le_prod _ _ (fun _ _ => by positivity) (fun i hi => ?_)
    exact (div_le_one (by positivity)).mpr
      (delta_sq_le_sq (Finset.mem_range.mp hi) (by linarith only [hM₁_gt, hk_pos]))
  have hP2 : 1 - C ≤ ∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2) := by
    have hsum : (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2) = C := by
      have hS : (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2) =
          (g : ℝ) * ((g : ℝ) ^ 2 - 1) / 12 := by linarith only [twelve_mul_sum_delta_sq g]
      rw [← Finset.sum_div, hS, div_div]
    rw [← hsum]
    refine one_sub_sum_le_prod _ _ (fun _ _ => by positivity) (fun i hi => ?_)
    exact (div_le_one (by positivity)).mpr
      (delta_sq_le_sq (Finset.mem_range.mp hi) (by linarith only [hM₂_gt, hk_pos]))
  have hPR :
      (∏ s ∈ Finset.range g, (1 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2)) ^ 2 *
        (1 + E) ≤ 1 := by
    set PR := ∏ s ∈ Finset.range g, (1 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2)
    have hsum : (∑ s ∈ Finset.range g, ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2) =
        E / 2 := by
      have hS : (∑ s ∈ Finset.range g, ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2) =
          (g : ℝ) * (4 * (g : ℝ) ^ 2 - 1) / 12 := by linarith only [twelve_mul_sum_h_sq g]
      rw [← Finset.sum_div, hS]
      exact div_twelve_div_eq_half _ _
    have h1 : PR * (1 + E / 2) ≤ 1 := by
      rw [← hsum]
      refine prod_one_sub_mul_one_add_sum_le_one _ _ (fun _ _ => by positivity) (fun s hs => ?_)
      exact (div_le_one (by positivity)).mpr
        (h_sq_le_sq (Finset.mem_range.mp hs) (by linarith only [hMR_gt, hk_pos]))
    have hPR_nonneg : 0 ≤ PR := by
      refine Finset.prod_nonneg (fun s hs => sub_nonneg.mpr ?_)
      exact (div_le_one (by positivity)).mpr
        (h_sq_le_sq (Finset.mem_range.mp hs) (by linarith only [hMR_gt, hk_pos]))
    have hE_nonneg : 0 ≤ E := div_nonneg (by nlinarith only [hg_r]) (by positivity)
    have hsq_in : PR ^ 2 * (1 + E) ≤ (PR * (1 + E / 2)) ^ 2 := by
      have hid : (PR * (1 + E / 2)) ^ 2 - PR ^ 2 * (1 + E) = (PR * E / 2) ^ 2 := by ring
      have hnn := sq_nonneg (PR * E / 2)
      linarith only [hid, hnn]
    have h1_sq : (PR * (1 + E / 2)) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ PR * (1 + E / 2) := mul_nonneg hPR_nonneg (by linarith only [hE_nonneg])
      calc
        (PR * (1 + E / 2)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hnn h1 2
        _ = 1 := one_pow 2
    exact le_trans hsq_in h1_sq
  have hABC_pos : 1 < (1 - A - B - C) * (1 + E) :=
    rungeLB_rational_gt_one hg hk hm_gt (hW.trans hw₀_eq)
  have hE_pos : 0 < 1 + E := by
    have hEnn : 0 ≤ E := div_nonneg (by nlinarith only [hg_r]) (by positivity)
    linarith only [hEnn]
  have h1ABC_pos : 0 < 1 - A - B - C :=
    pos_of_mul_pos_left (lt_trans zero_lt_one hABC_pos) (le_of_lt hE_pos)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := div_nonneg (by nlinarith only [hg_r]) (by positivity)
  have hC0 : 0 ≤ C := div_nonneg (by nlinarith only [hg_r]) (by positivity)
  have hprod3 : 1 - A - B - C ≤ (1 - A) * (1 - B) * (1 - C) := by
    have hAB : 1 - A - B ≤ (1 - A) * (1 - B) := by nlinarith only [hA0, hB0]
    have hC1 : 0 ≤ 1 - C := by linarith only [h1ABC_pos, hA0, hB0]
    have hid : (1 - A - B) * (1 - C) - (1 - A - B - C) = (A + B) * C := by ring
    have hnn : 0 ≤ (A + B) * C := mul_nonneg (by linarith only [hA0, hB0]) hC0
    calc
      1 - A - B - C ≤ (1 - A - B) * (1 - C) := by linarith only [hid, hnn]
      _ ≤ (1 - A) * (1 - B) * (1 - C) := mul_le_mul_of_nonneg_right hAB hC1
  have hbern' : 1 - A ≤ (M₁ * M₂ / M_R ^ 2) ^ (2 * g) := by
    rw [hz_eq]
    simpa [A, Nat.cast_mul] using hbern
  set LHS := (∏ i ∈ Finset.range g, (m + k - (i : ℝ))) *
    (∏ j ∈ Finset.range g, (k + (j : ℝ) + 1))
  set RHS := ∏ r ∈ Finset.range (2 * g), (m - (r : ℝ))
  have hLHS_pos : 0 < LHS :=
    mul_pos (prod_add_sub_pos hk_pos (by linarith only [hm_gt, hk_pos, hg_r]))
      (prod_k_add_pos (le_of_lt hk_pos))
  have hRHS_pos : 0 < RHS := prod_m_sub_pos (by push_cast; linarith only [hm_gt, hk_pos])
  have hLHS_sq : LHS ^ 2 =
      (M₁ * M₂) ^ (2 * g) *
        (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2)) *
        (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2)) := by
    dsimp [LHS]
    rw [mul_pow, prod_range_sub_sq_eq_midpoint g (m + k), prod_range_add_sq_eq_midpoint g k]
    have hf1 : (∏ i ∈ Finset.range g, (M₁ ^ 2 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2)) =
        M₁ ^ (2 * g) * ∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2) := by
      have hm1_ne : M₁ ^ 2 ≠ 0 := by positivity
      rw [show M₁ ^ (2 * g) = ∏ _i ∈ Finset.range g, M₁ ^ 2 by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_); field_simp
    have hf2 : (∏ i ∈ Finset.range g, (M₂ ^ 2 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2)) =
        M₂ ^ (2 * g) * ∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2) := by
      have hm2_ne : M₂ ^ 2 ≠ 0 := by positivity
      rw [show M₂ ^ (2 * g) = ∏ _i ∈ Finset.range g, M₂ ^ 2 by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_); field_simp
    dsimp [M₁, M₂] at hf1 hf2 ⊢
    rw [hf1, hf2, mul_pow]; ring
  have hRHS_sq : RHS ^ 2 =
      M_R ^ (4 * g) *
        (∏ s ∈ Finset.range g, (1 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2)) ^ 2 := by
    dsimp [RHS]
    rw [prod_range_two_mul_eq_midpoint g m]
    have hfR : (∏ s ∈ Finset.range g, (M_R ^ 2 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2)) =
        M_R ^ (2 * g) *
          ∏ s ∈ Finset.range g, (1 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2) := by
      have hmr_ne : M_R ^ 2 ≠ 0 := by positivity
      rw [show M_R ^ (2 * g) = ∏ _s ∈ Finset.range g, M_R ^ 2 by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun s _ => ?_); field_simp
    dsimp [M_R] at hfR ⊢
    rw [hfR, mul_pow, ← pow_mul, show 2 * g * 2 = 4 * g by omega]
  have hLHS_ge :
      M_R ^ (4 * g) * ((1 - A) * (1 - B) * (1 - C)) ≤ LHS ^ 2 := by
    rw [hLHS_sq]
    have hmr_eq : (M₁ * M₂) ^ (2 * g) = M_R ^ (4 * g) * (M₁ * M₂ / M_R ^ 2) ^ (2 * g) := by
      have hmr_ne : M_R ^ 2 ≠ 0 := by positivity
      rw [div_pow, ← pow_mul, show 2 * (2 * g) = 4 * g by omega]
      field_simp
    rw [hmr_eq]
    have h1A0 : 0 ≤ 1 - A := by linarith only [h1ABC_pos, hB0, hC0]
    have h1B0 : 0 ≤ 1 - B := by linarith only [h1ABC_pos, hA0, hC0]
    have h1C0 : 0 ≤ 1 - C := by linarith only [h1ABC_pos, hA0, hB0]
    have hstep1 : (1 - A) * (1 - B) ≤
        (M₁ * M₂ / M_R ^ 2) ^ (2 * g) *
          (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2)) :=
      mul_le_mul hbern' hP1 h1B0 (le_trans h1A0 hbern')
    have hstep2 : (1 - A) * (1 - B) * (1 - C) ≤
        (M₁ * M₂ / M_R ^ 2) ^ (2 * g) *
          (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2)) *
          (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2)) :=
      mul_le_mul hstep1 hP2 h1C0 (le_trans (mul_nonneg h1A0 h1B0) hstep1)
    have hMR4_pos : 0 ≤ M_R ^ (4 * g) := by positivity
    calc
      M_R ^ (4 * g) * ((1 - A) * (1 - B) * (1 - C))
        ≤ M_R ^ (4 * g) * ((M₁ * M₂ / M_R ^ 2) ^ (2 * g) *
            (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2)) *
            (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2))) :=
          mul_le_mul_of_nonneg_left hstep2 hMR4_pos
      _ = _ := by ring
  have hRHS_le : RHS ^ 2 * (1 + E) ≤ M_R ^ (4 * g) := by
    rw [hRHS_sq, mul_assoc]
    calc
      M_R ^ (4 * g) *
          ((∏ s ∈ Finset.range g, (1 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2)) ^ 2 *
            (1 + E))
        ≤ M_R ^ (4 * g) * 1 := mul_le_mul_of_nonneg_left hPR (by positivity)
      _ = M_R ^ (4 * g) := mul_one _
  have hMR4_pos : 0 < M_R ^ (4 * g) := by positivity
  have hsq_lt : RHS ^ 2 * (1 + E) < LHS ^ 2 * (1 + E) := by
    calc
      RHS ^ 2 * (1 + E) ≤ M_R ^ (4 * g) := hRHS_le
      _ < M_R ^ (4 * g) * ((1 - A - B - C) * (1 + E)) :=
          lt_mul_of_one_lt_right hMR4_pos hABC_pos
      _ ≤ M_R ^ (4 * g) * (((1 - A) * (1 - B) * (1 - C)) * (1 + E)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hprod3 (le_of_lt hE_pos)) (le_of_lt hMR4_pos)
      _ = (M_R ^ (4 * g) * ((1 - A) * (1 - B) * (1 - C))) * (1 + E) := by ring
      _ ≤ LHS ^ 2 * (1 + E) := mul_le_mul_of_nonneg_right hLHS_ge (le_of_lt hE_pos)
  have hsq : RHS ^ 2 < LHS ^ 2 := lt_of_mul_lt_mul_right hsq_lt (le_of_lt hE_pos)
  have hlt_lr : RHS < LHS := by nlinarith only [hLHS_pos, hRHS_pos, hsq]
  unfold shiftPolyR
  rw [← Nat.two_mul]
  exact sub_pos.mpr hlt_lr

/-- On `g ≥ 2` and `k ≥ 5 * g ^ 3`, evaluating `shiftPolyR g g` at
`m_h = rungeUpperRoot g (limitLg g + 1/4) k` gives `shiftPolyR g g m_h k < 0`. -/
theorem shiftPolyR_neg_at_limitLg_add_quarter {g : ℕ} (hg : 2 ≤ g) {k : ℝ}
    (hk : 5 * (g : ℝ) ^ 3 ≤ k) :
    shiftPolyR g g (rungeUpperRoot g ((limitLg g : ℝ) + 1 / 4) k) k < 0 := by
  set wₕ : ℝ := (limitLg g : ℝ) + 1 / 4
  have hwₕ_eq : wₕ = -((g : ℝ) - 1) * (25 * (g : ℝ) + 1) / 12 + 1 / 4 := by
    simp [wₕ, limitLg, numLg]
  obtain ⟨hm_gt, hD_pos⟩ :=
    gt_k_add_two_g_of_rungeUpperRoot (w := wₕ) hg hk (by rw [hwₕ_eq]; linarith only [])
  set m := rungeUpperRoot g wₕ k
  have hW : WReal g m k = wₕ := rungeUpperRoot_spec (le_of_lt hD_pos)
  have hg_r : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg3_ge : (8 : ℝ) ≤ (g : ℝ) ^ 3 := eight_le_cube_of_two_le hg_r
  have hk_pos : 0 < k := by linarith only [hg3_ge, hk]
  set M₁ := m + k - ((g : ℝ) - 1) / 2
  set M₂ := k + ((g : ℝ) + 1) / 2
  set M_R := m - (2 * (g : ℝ) - 1) / 2
  have hMR_gt : k + (g : ℝ) < M_R := by dsimp [M_R]; linarith only [hm_gt, hg_r]
  have hM₁_gt : 2 * k + (g : ℝ) < M₁ := by dsimp [M₁]; linarith only [hm_gt, hg_r]
  have hM₂_gt : k + (g : ℝ) / 2 < M₂ := by dsimp [M₂]; linarith only [hg_r]
  have hM₁_pos : 0 < M₁ := by linarith only [hM₁_gt, hk_pos, hg_r]
  have hM₂_pos : 0 < M₂ := by linarith only [hM₂_gt, hk_pos, hg_r]
  have hMR_pos : 0 < M_R := by linarith only [hMR_gt, hk_pos, hg_r]
  have hdef : M_R ^ 2 - M₁ * M₂ = (5 * (g : ℝ) ^ 2 + 4) / 24 := by
    have hm_id := midpoint_deficit_identity g m k
    dsimp [M_R, M₁, M₂]
    rw [hm_id, hW, hwₕ_eq]; ring
  set z := (5 * (g : ℝ) ^ 2 + 4) / (24 * M_R ^ 2)
  have hz_eq : M₁ * M₂ / M_R ^ 2 = 1 - z := by
    have hmr_ne : M_R ^ 2 ≠ 0 := by positivity
    dsimp [z]
    have : M₁ * M₂ = M_R ^ 2 - (5 * (g : ℝ) ^ 2 + 4) / 24 := by linarith only [hdef]
    rw [this]; field_simp
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    dsimp [z]
    rw [div_le_one (by positivity)]
    have hg_lt_MR : (g : ℝ) < M_R := by linarith only [hMR_gt, hk_pos]
    nlinarith only [hg_r, hg_lt_MR]
  have hbern := (bernoulli_one_sub_bounds (2 * g) hz0 hz1).2
  set Aₕ := 2 * (g : ℝ) * z
  set B := (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (12 * M₁ ^ 2)
  set C := (g : ℝ) * ((g : ℝ) ^ 2 - 1) / (12 * M₂ ^ 2)
  set E := (g : ℝ) * (4 * (g : ℝ) ^ 2 - 1) / (6 * M_R ^ 2)
  have hP1 :
      (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2)) * (1 + B) ≤ 1 := by
    have hsum : (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2) = B := by
      have hS : (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2) =
          (g : ℝ) * ((g : ℝ) ^ 2 - 1) / 12 := by linarith only [twelve_mul_sum_delta_sq g]
      rw [← Finset.sum_div, hS, div_div]
    rw [← hsum]
    refine prod_one_sub_mul_one_add_sum_le_one _ _ (fun _ _ => by positivity) (fun i hi => ?_)
    exact (div_le_one (by positivity)).mpr
      (delta_sq_le_sq (Finset.mem_range.mp hi) (by linarith only [hM₁_gt, hk_pos]))
  have hP2 :
      (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2)) * (1 + C) ≤ 1 := by
    have hsum : (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2) = C := by
      have hS : (∑ i ∈ Finset.range g, (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2) =
          (g : ℝ) * ((g : ℝ) ^ 2 - 1) / 12 := by linarith only [twelve_mul_sum_delta_sq g]
      rw [← Finset.sum_div, hS, div_div]
    rw [← hsum]
    refine prod_one_sub_mul_one_add_sum_le_one _ _ (fun _ _ => by positivity) (fun i hi => ?_)
    exact (div_le_one (by positivity)).mpr
      (delta_sq_le_sq (Finset.mem_range.mp hi) (by linarith only [hM₂_gt, hk_pos]))
  have hPR :
      1 - E ≤ (∏ s ∈ Finset.range g, (1 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2)) ^ 2 := by
    set PR := ∏ s ∈ Finset.range g, (1 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2)
    have hsum : (∑ s ∈ Finset.range g, ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2) =
        E / 2 := by
      have hS : (∑ s ∈ Finset.range g, ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2) =
          (g : ℝ) * (4 * (g : ℝ) ^ 2 - 1) / 12 := by linarith only [twelve_mul_sum_h_sq g]
      rw [← Finset.sum_div, hS]
      exact div_twelve_div_eq_half _ _
    have h1 : 1 - E / 2 ≤ PR := by
      rw [← hsum]
      refine one_sub_sum_le_prod _ _ (fun _ _ => by positivity) (fun s hs => ?_)
      exact (div_le_one (by positivity)).mpr
        (h_sq_le_sq (Finset.mem_range.mp hs) (by linarith only [hMR_gt, hk_pos]))
    have hE1 : E ≤ 1 := E_le_one_of_gt_g3 hg_r (by linarith only [hMR_gt, hk, hg3_ge, hg_r])
    have h1E2 : 0 ≤ 1 - E / 2 := by linarith only [hE1]
    have hsq_in : 1 - E ≤ (1 - E / 2) ^ 2 := by
      have hid : (1 - E / 2) ^ 2 - (1 - E) = (E / 2) ^ 2 := by ring
      have hnn := sq_nonneg (E / 2)
      linarith only [hid, hnn]
    exact le_trans hsq_in (pow_le_pow_left₀ h1E2 h1 2)
  have hABC_pos : 1 < (1 + Aₕ + B + C) * (1 - E) :=
    rungeUB_rational_gt_one hg hk hm_gt (hW.trans hwₕ_eq)
  have hA0 : 0 ≤ Aₕ := by positivity
  have hB0 : 0 ≤ B := div_nonneg (by nlinarith only [hg_r]) (by positivity)
  have hC0 : 0 ≤ C := div_nonneg (by nlinarith only [hg_r]) (by positivity)
  have h1ABC_pos : 0 < 1 + Aₕ + B + C := by linarith only [hA0, hB0, hC0]
  have h1E_pos : 0 < 1 - E :=
    pos_of_mul_pos_right (lt_trans zero_lt_one hABC_pos) (le_of_lt h1ABC_pos)
  have hprod3 : 1 + Aₕ + B + C ≤ (1 + Aₕ) * (1 + B) * (1 + C) := by
    have hAB : 1 + Aₕ + B ≤ (1 + Aₕ) * (1 + B) := by nlinarith only [hA0, hB0]
    have hid : (1 + Aₕ + B) * (1 + C) - (1 + Aₕ + B + C) = (Aₕ + B) * C := by ring
    have hnn : 0 ≤ (Aₕ + B) * C := mul_nonneg (by linarith only [hA0, hB0]) hC0
    calc
      1 + Aₕ + B + C ≤ (1 + Aₕ + B) * (1 + C) := by linarith only [hid, hnn]
      _ ≤ (1 + Aₕ) * (1 + B) * (1 + C) := mul_le_mul_of_nonneg_right hAB (by linarith only [hC0])
  have hbern' : (M₁ * M₂ / M_R ^ 2) ^ (2 * g) * (1 + Aₕ) ≤ 1 := by
    rw [hz_eq]
    simpa [Aₕ, Nat.cast_mul] using hbern
  set LHS := (∏ i ∈ Finset.range g, (m + k - (i : ℝ))) *
    (∏ j ∈ Finset.range g, (k + (j : ℝ) + 1))
  set RHS := ∏ r ∈ Finset.range (2 * g), (m - (r : ℝ))
  have hLHS_pos : 0 < LHS :=
    mul_pos (prod_add_sub_pos hk_pos (by linarith only [hm_gt, hk_pos, hg_r]))
      (prod_k_add_pos (le_of_lt hk_pos))
  have hRHS_pos : 0 < RHS := prod_m_sub_pos (by push_cast; linarith only [hm_gt, hk_pos])
  have hLHS_sq : LHS ^ 2 =
      (M₁ * M₂) ^ (2 * g) *
        (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2)) *
        (∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2)) := by
    dsimp [LHS]
    rw [mul_pow, prod_range_sub_sq_eq_midpoint g (m + k), prod_range_add_sq_eq_midpoint g k]
    have hf1 : (∏ i ∈ Finset.range g, (M₁ ^ 2 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2)) =
        M₁ ^ (2 * g) * ∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2) := by
      have hm1_ne : M₁ ^ 2 ≠ 0 := by positivity
      rw [show M₁ ^ (2 * g) = ∏ _i ∈ Finset.range g, M₁ ^ 2 by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_); field_simp
    have hf2 : (∏ i ∈ Finset.range g, (M₂ ^ 2 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2)) =
        M₂ ^ (2 * g) * ∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2) := by
      have hm2_ne : M₂ ^ 2 ≠ 0 := by positivity
      rw [show M₂ ^ (2 * g) = ∏ _i ∈ Finset.range g, M₂ ^ 2 by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_); field_simp
    dsimp [M₁, M₂] at hf1 hf2 ⊢
    rw [hf1, hf2, mul_pow]; ring
  have hRHS_sq : RHS ^ 2 =
      M_R ^ (4 * g) *
        (∏ s ∈ Finset.range g, (1 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2)) ^ 2 := by
    dsimp [RHS]
    rw [prod_range_two_mul_eq_midpoint g m]
    have hfR : (∏ s ∈ Finset.range g, (M_R ^ 2 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2)) =
        M_R ^ (2 * g) *
          ∏ s ∈ Finset.range g, (1 - ((2 * (g : ℝ) - 1) / 2 - (s : ℝ)) ^ 2 / M_R ^ 2) := by
      have hmr_ne : M_R ^ 2 ≠ 0 := by positivity
      rw [show M_R ^ (2 * g) = ∏ _s ∈ Finset.range g, M_R ^ 2 by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun s _ => ?_); field_simp
    dsimp [M_R] at hfR ⊢
    rw [hfR, mul_pow, ← pow_mul, show 2 * g * 2 = 4 * g by omega]
  have hLHS_le : LHS ^ 2 * ((1 + Aₕ) * (1 + B) * (1 + C)) ≤ M_R ^ (4 * g) := by
    rw [hLHS_sq]
    have hmr_eq : (M₁ * M₂) ^ (2 * g) = M_R ^ (4 * g) * (M₁ * M₂ / M_R ^ 2) ^ (2 * g) := by
      have hmr_ne : M_R ^ 2 ≠ 0 := by positivity
      rw [div_pow, ← pow_mul, show 2 * (2 * g) = 4 * g by omega]
      field_simp
    rw [hmr_eq]
    set P0 := (M₁ * M₂ / M_R ^ 2) ^ (2 * g)
    set Q1 := ∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₁ ^ 2)
    set Q2 := ∏ i ∈ Finset.range g, (1 - (((g : ℝ) - 1) / 2 - (i : ℝ)) ^ 2 / M₂ ^ 2)
    have hP0_nn : 0 ≤ P0 := pow_nonneg (by rw [hz_eq]; linarith only [hz1]) _
    have hQ1_nn : 0 ≤ Q1 := by
      refine Finset.prod_nonneg (fun i hi => sub_nonneg.mpr ?_)
      exact (div_le_one (by positivity)).mpr
        (delta_sq_le_sq (Finset.mem_range.mp hi) (by linarith only [hM₁_gt, hk_pos]))
    have hQ2_nn : 0 ≤ Q2 := by
      refine Finset.prod_nonneg (fun i hi => sub_nonneg.mpr ?_)
      exact (div_le_one (by positivity)).mpr
        (delta_sq_le_sq (Finset.mem_range.mp hi) (by linarith only [hM₂_gt, hk_pos]))
    have hmul3 : (P0 * (1 + Aₕ)) * (Q1 * (1 + B)) * (Q2 * (1 + C)) ≤ 1 := by
      have h1B_nn : 0 ≤ 1 + B := by linarith only [hB0]
      have h1C_nn : 0 ≤ 1 + C := by linarith only [hC0]
      have hm12 : (P0 * (1 + Aₕ)) * (Q1 * (1 + B)) ≤ 1 * 1 :=
        mul_le_mul hbern' hP1 (mul_nonneg hQ1_nn h1B_nn) zero_le_one
      have hm12' : (P0 * (1 + Aₕ)) * (Q1 * (1 + B)) ≤ 1 := by linarith only [hm12]
      have hm123 : ((P0 * (1 + Aₕ)) * (Q1 * (1 + B))) * (Q2 * (1 + C)) ≤ 1 * 1 :=
        mul_le_mul hm12' hP2 (mul_nonneg hQ2_nn h1C_nn) zero_le_one
      linarith only [hm123]
    calc
      M_R ^ (4 * g) * P0 * Q1 * Q2 * ((1 + Aₕ) * (1 + B) * (1 + C))
        = M_R ^ (4 * g) * ((P0 * (1 + Aₕ)) * (Q1 * (1 + B)) * (Q2 * (1 + C))) := by ring
      _ ≤ M_R ^ (4 * g) * 1 := mul_le_mul_of_nonneg_left hmul3 (by positivity)
      _ = M_R ^ (4 * g) := mul_one _
  have hRHS_ge : M_R ^ (4 * g) * (1 - E) ≤ RHS ^ 2 := by
    rw [hRHS_sq]
    exact mul_le_mul_of_nonneg_left hPR (by positivity)
  have hMR4_pos : 0 < M_R ^ (4 * g) := by positivity
  have h3_pos : 0 < (1 + Aₕ) * (1 + B) * (1 + C) := by positivity
  have hsq_lt : LHS ^ 2 * ((1 + Aₕ) * (1 + B) * (1 + C)) <
      RHS ^ 2 * ((1 + Aₕ) * (1 + B) * (1 + C)) := by
    calc
      LHS ^ 2 * ((1 + Aₕ) * (1 + B) * (1 + C))
        ≤ M_R ^ (4 * g) := hLHS_le
      _ < M_R ^ (4 * g) * ((1 + Aₕ + B + C) * (1 - E)) :=
          lt_mul_of_one_lt_right hMR4_pos hABC_pos
      _ ≤ M_R ^ (4 * g) * (((1 + Aₕ) * (1 + B) * (1 + C)) * (1 - E)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hprod3 (le_of_lt h1E_pos)) (le_of_lt hMR4_pos)
      _ = (M_R ^ (4 * g) * (1 - E)) * ((1 + Aₕ) * (1 + B) * (1 + C)) := by ring
      _ ≤ RHS ^ 2 * ((1 + Aₕ) * (1 + B) * (1 + C)) :=
          mul_le_mul_of_nonneg_right hRHS_ge (le_of_lt h3_pos)
  have hsq : LHS ^ 2 < RHS ^ 2 := lt_of_mul_lt_mul_right hsq_lt (le_of_lt h3_pos)
  have hlt_lr : LHS < RHS := by nlinarith only [hLHS_pos, hRHS_pos, hsq]
  unfold shiftPolyR
  rw [← Nat.two_mul]
  exact sub_neg.mpr hlt_lr

/-- Strict monotonicity of `m ↦ WReal g m k` on `[k + 2g, ∞)` (in fact on `[k/2 + (5g - 1)/4, ∞)`). -/
lemma WReal_strictMono_m {g : ℕ} (k : ℝ) {m₁ m₂ : ℝ} (hg : 2 ≤ g)
    (hm₁ : k / 2 + (5 * (g : ℝ) - 1) / 4 ≤ m₁) (h12 : m₁ < m₂) :
    WReal g m₁ k < WReal g m₂ k := by
  unfold WReal
  have _ : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hdiff :
      (2 * (m₂ ^ 2 - m₂ * k - k ^ 2) - (5 * (g : ℝ) - 1) * m₂ - 2 * k) -
        (2 * (m₁ ^ 2 - m₁ * k - k ^ 2) - (5 * (g : ℝ) - 1) * m₁ - 2 * k) =
      (m₂ - m₁) * (2 * (m₁ + m₂) - 2 * k - (5 * (g : ℝ) - 1)) := by ring
  nlinarith

/-- **Explicit All-`g ≥ 2` Siegel-Free Runge Cutoff Theorem:**
For every `g ≥ 2`, there are **zero** diagonal shift solutions `IsShiftSolution g g m k` with
`k ≥ 5 * g ^ 3`; moreover every solution `(m, k)` satisfies `k < 5 * g ^ 3` and `m < 16 * g ^ 3`. -/
theorem diagonal_runge_cutoff_all_g {g m k : ℕ} (hg : 2 ≤ g)
    (hsol : IsShiftSolution g g m k) :
    k < 5 * g ^ 3 ∧ m < 16 * g ^ 3 := by
  rw [isShiftSolution_iff_shiftPolyZ] at hsol
  rcases hsol with ⟨hk1, hm_ge, hpoly0⟩
  have hpoly_r : shiftPolyR g g (m : ℝ) (k : ℝ) = 0 := by
    rw [shiftPolyR_natCast, hpoly0, Int.cast_zero]
  have hk_lt : k < 5 * g ^ 3 := by
    by_contra hk_ge_nat
    have hk_ge : 5 * (g : ℝ) ^ 3 ≤ (k : ℝ) := by
      have : 5 * g ^ 3 ≤ k := by omega
      exact_mod_cast this
    have hg_r : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hg3_ge : (8 : ℝ) ≤ (g : ℝ) ^ 3 := eight_le_cube_of_two_le hg_r
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    set m₀ := rungeUpperRoot g (limitLg g : ℝ) (k : ℝ)
    set mₕ := rungeUpperRoot g ((limitLg g : ℝ) + 1 / 4) (k : ℝ)
    have hp₀ : 0 < shiftPolyR g g m₀ (k : ℝ) := shiftPolyR_pos_at_limitLg hg hk_ge
    have hnₕ : shiftPolyR g g mₕ (k : ℝ) < 0 := shiftPolyR_neg_at_limitLg_add_quarter hg hk_ge
    have hw₀_eq : (limitLg g : ℝ) = -((g : ℝ) - 1) * (25 * (g : ℝ) + 1) / 12 := by
      simp [limitLg, numLg]
    obtain ⟨hm₀_gt, hD₀⟩ :=
      gt_k_add_two_g_of_rungeUpperRoot (w := (limitLg g : ℝ)) hg hk_ge (le_of_eq hw₀_eq.symm)
    obtain ⟨hmₕ_gt, hDₕ⟩ :=
      gt_k_add_two_g_of_rungeUpperRoot (w := (limitLg g : ℝ) + 1 / 4) hg hk_ge
        (by rw [hw₀_eq]; linarith)
    have hm₀_gt' : (k : ℝ) + 2 * (g : ℝ) < m₀ := hm₀_gt
    have hmₕ_gt' : (k : ℝ) + 2 * (g : ℝ) < mₕ := hmₕ_gt
    have hm_bound : ((g + g : ℕ) : ℝ) - 1 ≤ (m : ℝ) := by
      have : (g + g : ℕ) ≤ m := hm_ge
      have hcast : ((g + g : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hm₀_lt_m : m₀ < (m : ℝ) := by
      rcases lt_trichotomy m₀ (m : ℝ) with hlt | heq | hgt
      · exact hlt
      · rw [heq] at hp₀; linarith
      · have := shiftPolyR_pos_of_lt_of_nonneg (by omega) hk_pos hm_bound hgt (le_of_lt hp₀)
        linarith
    have hm_lt_mₕ : (m : ℝ) < mₕ := by
      rcases lt_trichotomy (m : ℝ) mₕ with hlt | heq | hgt
      · exact hlt
      · rw [← heq] at hnₕ; linarith
      · have hmₕ_bound : ((g + g : ℕ) : ℝ) - 1 ≤ mₕ := by push_cast; linarith [hmₕ_gt', hk_pos]
        have := shiftPolyR_neg_of_lt_of_nonpos (by omega) hk_pos hmₕ_bound hgt (le_of_lt hnₕ)
        linarith
    have hW_lo : (wLo g : ℝ) < (W g (m : ℤ) (k : ℤ) : ℝ) := by
      have h1 := (limitLg_sandwich_real g).1
      have hW0 : WReal g m₀ (k : ℝ) = (limitLg g : ℝ) := rungeUpperRoot_spec (le_of_lt hD₀)
      have hmon := WReal_strictMono_m (k : ℝ) hg (by linarith [hm₀_gt', hk_pos, hg_r]) hm₀_lt_m
      rw [WReal_natCast] at hmon
      linarith
    have hW_hi : (W g (m : ℤ) (k : ℤ) : ℝ) < (wHi g : ℝ) := by
      have h2 := (limitLg_sandwich_real g).2
      have hWh : WReal g mₕ (k : ℝ) = (limitLg g : ℝ) + 1 / 4 :=
        rungeUpperRoot_spec (le_of_lt hDₕ)
      have hmon := WReal_strictMono_m (k : ℝ) hg
        (by linarith [hm₀_gt', hm₀_lt_m, hk_pos, hg_r]) hm_lt_mₕ
      rw [WReal_natCast] at hmon
      linarith
    have hlo_z : wLo g < W g (m : ℤ) (k : ℤ) := by exact_mod_cast hW_lo
    have hhi_z : W g (m : ℤ) (k : ℤ) < wLo g + 1 := by exact_mod_cast hW_hi
    omega
  refine ⟨hk_lt, ?_⟩
  -- Bound m ≤ 3*k + 4*g < 16*g^3 from shiftPolyR g g (3*k + 4*g) k < 0
  have hneg_cap : shiftPolyR g g ((3 * k + 4 * g : ℕ) : ℝ) (k : ℝ) < 0 := by
    unfold shiftPolyR
    set M := ((3 * k + 4 * g : ℕ) : ℝ)
    have hM : M = 3 * (k : ℝ) + 4 * (g : ℝ) := by dsimp [M]; push_cast; ring
    have hrhs_split :
        (∏ r ∈ Finset.range (g + g), (M - (r : ℝ))) =
          (∏ i ∈ Finset.range g, (M - (i : ℝ))) *
            (∏ j ∈ Finset.range g, (M - ((g + j : ℕ) : ℝ))) :=
      Finset.prod_range_add (fun r => M - (r : ℝ)) g g
    rw [hrhs_split, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hlt_prod :
        (∏ x ∈ Finset.range g, ((M + (k : ℝ) - (x : ℝ)) * ((k : ℝ) + (x : ℝ) + 1))) <
          ∏ x ∈ Finset.range g, ((M - (x : ℝ)) * (M - ((g + x : ℕ) : ℝ))) := by
      refine prod_range_lt_prod_range_of_pos (by omega) ?_ ?_
      · intro x hx
        have hx_lt : (x : ℝ) < (g : ℝ) := by exact_mod_cast Finset.mem_range.mp hx
        rw [hM]
        exact mul_pos (by linarith) (by positivity)
      · intro x hx
        have hx_le : x + 1 ≤ g := Finset.mem_range.mp hx
        have hx_r : (x : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hx_le
        have hgx : ((g + x : ℕ) : ℝ) = (g : ℝ) + (x : ℝ) := by push_cast; rfl
        rw [hgx, hM]
        -- (3k + 4g - x)*(3k + 3g - x) > (4k + 4g - x)*(k + x + 1) since 0 ≤ x ≤ g - 1
        have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
        nlinarith
    linarith
  have hm_le : m ≤ 3 * k + 4 * g := by
    by_contra hgt
    have hlt_r : ((3 * k + 4 * g : ℕ) : ℝ) < (m : ℝ) := by
      have : 3 * k + 4 * g < m := by omega
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hcap_ge : ((g + g : ℕ) : ℝ) - 1 ≤ ((3 * k + 4 * g : ℕ) : ℝ) := by
      have : g + g ≤ 3 * k + 4 * g := by omega
      have hcast : ((g + g : ℕ) : ℝ) ≤ ((3 * k + 4 * g : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hneg_m := shiftPolyR_neg_of_lt_of_nonpos (by omega) hk_pos hcap_ge hlt_r
      (le_of_lt hneg_cap)
    linarith
  have hg4 : 4 * g ≤ g ^ 3 := by
    have hg2 : 4 ≤ g ^ 2 := by nlinarith
    calc 4 * g = g * 4 := by ring
      _ ≤ g * g ^ 2 := Nat.mul_le_mul_left g hg2
      _ = g ^ 3 := by ring
  omega

/-- **Theorem 1.4(1) (`diagonal_runge_finite_all_g`):**
For **every** integer `g ≥ 2`, the set of positive-integer diagonal shift solutions
`{ (m, k) : ℕ × ℕ | IsShiftSolution g g m k }` is unconditionally `Set.Finite` (proved with
zero reliance on Siegel's or Chabauty's theorems). -/
theorem diagonal_runge_finite_all_g {g : ℕ} (hg : 2 ≤ g) :
    { p : ℕ × ℕ | IsShiftSolution g g p.1 p.2 }.Finite := by
  let box : Finset (ℕ × ℕ) := Finset.range (16 * g ^ 3) ×ˢ Finset.range (5 * g ^ 3)
  refine Set.Finite.subset box.finite_toSet ?_
  intro ⟨m, k⟩ hsol
  obtain ⟨hk, hm⟩ := diagonal_runge_cutoff_all_g hg hsol
  simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
  exact ⟨hm, hk⟩

/-- Exact diagonal shift dichotomy (`g ≥ 1`): `{ (m, k) | IsShiftSolution g g m k }` is infinite
if and only if `g = 1`. -/
theorem diagonal_shift_infinite_iff_eq_one {g : ℕ} (hg : 1 ≤ g) :
    { p : ℕ × ℕ | IsShiftSolution g g p.1 p.2 }.Infinite ↔ g = 1 := by
  constructor
  · intro hinf
    rcases eq_or_lt_of_le hg with rfl | hgt
    · rfl
    · exact absurd (diagonal_runge_finite_all_g hgt) hinf
  · rintro rfl
    exact shift_1_1_infinite

/-- Unconditional Siegel-Free Uniqueness of `(1, 1)` Among All Quadratic-Slope Shifts:
Across all `(d, e) ∈ ℕ_{≥ 1}^2`, `(1, 1)` is the **unique** fixed shift whose asymptotic slope
has degree `[ℚ(θ_{d,e}) : ℚ] ≤ 2` and which admits infinitely many positive-integer solutions. -/
theorem unique_quadratic_slope_infinite_shift {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    (Module.finrank ℚ (IntermediateField.adjoin ℚ ({slopeRoot d e} : Set ℝ)) ≤ 2 ∧
      { p : ℕ × ℕ | IsShiftSolution d e p.1 p.2 }.Infinite) ↔
    (d = 1 ∧ e = 1) := by
  constructor
  · rintro ⟨hdeg, hinf⟩
    have hde : d = e := (slope_quadratic_iff_diag hd he).mp hdeg
    subst hde
    have hd1 : d = 1 := (diagonal_shift_infinite_iff_eq_one hd).mp hinf
    exact ⟨hd1, hd1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(slope_quadratic_iff_diag le_rfl le_rfl).mpr rfl, shift_1_1_infinite⟩

/-! ## 4. Complete Zero-Solution Emptiness for `2 ≤ g ≤ 10` (`diagonal_shift_empty_2_to_10`) -/

/-- Univariate polynomial in `ℤ[k]` stored as low-to-high coefficients `List ℤ`. -/
def zpolyEval : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, x => c + x * zpolyEval cs x

/-- Real evaluation of a `List ℤ` polynomial. -/
def zpolyEvalR : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * zpolyEvalR cs x

lemma zpolyEvalR_intCast (p : List ℤ) (k : ℤ) :
    zpolyEvalR p (k : ℝ) = (zpolyEval p k : ℝ) := by
  induction p with
  | nil => simp [zpolyEvalR, zpolyEval]
  | cons c cs ih => simp [zpolyEvalR, zpolyEval, ih]

lemma continuous_zpolyEvalR (p : List ℤ) : Continuous (zpolyEvalR p) := by
  induction p with
  | nil =>
    have : zpolyEvalR [] = fun _ => 0 := rfl
    rw [this]; exact continuous_const
  | cons c cs ih =>
    have : zpolyEvalR (c :: cs) = fun x => (c : ℝ) + x * zpolyEvalR cs x := rfl
    rw [this]
    exact continuous_const.add (continuous_id.mul ih)

def zpolyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: zpolyAdd as bs

lemma zpolyEvalR_add (p q : List ℤ) (x : ℝ) :
    zpolyEvalR (zpolyAdd p q) x = zpolyEvalR p x + zpolyEvalR q x := by
  induction p generalizing q with
  | nil => simp [zpolyAdd, zpolyEvalR]
  | cons a as ih =>
    cases q with
    | nil => simp [zpolyAdd, zpolyEvalR]
    | cons b bs =>
      simp only [zpolyAdd, zpolyEvalR, Int.cast_add, ih]
      ring

def zpolyNeg (p : List ℤ) : List ℤ :=
  p.map (- ·)

lemma zpolyEvalR_neg (p : List ℤ) (x : ℝ) :
    zpolyEvalR (zpolyNeg p) x = -zpolyEvalR p x := by
  induction p with
  | nil => simp [zpolyNeg, zpolyEvalR]
  | cons a as ih =>
    simp only [zpolyNeg] at ih ⊢
    simp only [List.map_cons, zpolyEvalR, Int.cast_neg, ih]
    ring

def zpolySub (p q : List ℤ) : List ℤ :=
  zpolyAdd p (zpolyNeg q)

lemma zpolyEvalR_sub (p q : List ℤ) (x : ℝ) :
    zpolyEvalR (zpolySub p q) x = zpolyEvalR p x - zpolyEvalR q x := by
  rw [zpolySub, zpolyEvalR_add, zpolyEvalR_neg, sub_eq_add_neg]

def zpolyScale (c : ℤ) (p : List ℤ) : List ℤ :=
  p.map (c * ·)

lemma zpolyEvalR_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    zpolyEvalR (zpolyScale c p) x = (c : ℝ) * zpolyEvalR p x := by
  induction p with
  | nil => simp [zpolyScale, zpolyEvalR]
  | cons a as ih =>
    simp only [zpolyScale] at ih ⊢
    simp only [List.map_cons, zpolyEvalR, Int.cast_mul, ih]
    ring

def zpolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => zpolyAdd (zpolyScale a q) (0 :: zpolyMul as q)

lemma zpolyEvalR_mul (p q : List ℤ) (x : ℝ) :
    zpolyEvalR (zpolyMul p q) x = zpolyEvalR p x * zpolyEvalR q x := by
  induction p with
  | nil => simp [zpolyMul, zpolyEvalR]
  | cons a as ih =>
    simp only [zpolyMul, zpolyEvalR_add, zpolyEvalR_scale, zpolyEvalR, Int.cast_zero,
      zero_add, ih]
    ring

/-- Taylor shift `p(t + k₀)` in `ℤ[t]`. -/
def zpolyShift : List ℤ → ℤ → List ℤ
  | [], _ => []
  | c :: cs, k₀ => zpolyAdd [c] (zpolyMul [k₀, 1] (zpolyShift cs k₀))

lemma zpolyEvalR_shift (p : List ℤ) (k₀ : ℤ) (t : ℝ) :
    zpolyEvalR (zpolyShift p k₀) t = zpolyEvalR p (t + (k₀ : ℝ)) := by
  induction p with
  | nil => simp [zpolyShift, zpolyEvalR]
  | cons c cs ih =>
    simp only [zpolyShift, zpolyEvalR_add, zpolyEvalR_mul, zpolyEvalR, ih, Int.cast_one]
    ring

/-- Check whether `p` has positive constant term and all nonnegative coefficients. -/
def allPosCoeffs : List ℤ → Bool
  | [] => false
  | c :: cs => decide (0 < c) && cs.all (fun v => decide (0 ≤ v))

/-- Check whether `p` has negative constant term and all nonpositive coefficients. -/
def allNegCoeffs : List ℤ → Bool
  | [] => false
  | c :: cs => decide (c < 0) && cs.all (fun v => decide (v ≤ 0))

lemma zpolyEvalR_nonneg_of_all_nonneg {cs : List ℤ}
    (h : cs.all (fun v => decide (0 ≤ v)) = true) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ zpolyEvalR cs t := by
  induction cs with
  | nil => simp [zpolyEvalR]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    have has := ih h.2
    simp only [zpolyEvalR]
    positivity

lemma zpolyEvalR_pos_of_allPosCoeffs {p : List ℤ} (h : allPosCoeffs p = true)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < zpolyEvalR p t := by
  cases p with
  | nil => simp [allPosCoeffs] at h
  | cons c cs =>
    simp only [allPosCoeffs, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.1
    have hcs := zpolyEvalR_nonneg_of_all_nonneg h.2 ht
    simp only [zpolyEvalR]
    nlinarith

lemma zpolyEvalR_nonpos_of_all_nonpos {cs : List ℤ}
    (h : cs.all (fun v => decide (v ≤ 0)) = true) {t : ℝ} (ht : 0 ≤ t) :
    zpolyEvalR cs t ≤ 0 := by
  induction cs with
  | nil => simp [zpolyEvalR]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : (a : ℝ) ≤ 0 := by exact_mod_cast h.1
    have has := ih h.2
    simp only [zpolyEvalR]
    nlinarith

lemma zpolyEvalR_neg_of_allNegCoeffs {p : List ℤ} (h : allNegCoeffs p = true)
    {t : ℝ} (ht : 0 ≤ t) :
    zpolyEvalR p t < 0 := by
  cases p with
  | nil => simp [allNegCoeffs] at h
  | cons c cs =>
    simp only [allNegCoeffs, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (c : ℝ) < 0 := by exact_mod_cast h.1
    have hcs := zpolyEvalR_nonpos_of_all_nonpos h.2 ht
    simp only [zpolyEvalR]
    nlinarith

def sameSignNonzero (p : List ℤ) : Bool :=
  allPosCoeffs p || allNegCoeffs p

lemma zpolyEvalR_ne_zero_of_sameSign {p : List ℤ} (h : sameSignNonzero p = true)
    {t : ℝ} (ht : 0 ≤ t) :
    zpolyEvalR p t ≠ 0 := by
  simp only [sameSignNonzero, Bool.or_eq_true] at h
  rcases h with hp | hn
  · exact ne_of_gt (zpolyEvalR_pos_of_allPosCoeffs hp ht)
  · exact ne_of_lt (zpolyEvalR_neg_of_allNegCoeffs hn ht)

/-! ### Quadratic-Surd Reduction `4^{2g} * P_{g,g}(m_w(k), k) = C_w(k) + A_w(k) √Δ_w(k)` -/

def surdMul (d : List ℤ) (x y : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (zpolyAdd (zpolyMul x.1 y.1) (zpolyMul (zpolyMul x.2 y.2) d),
    zpolyAdd (zpolyMul x.1 y.2) (zpolyMul x.2 y.1))

lemma surdMul_evalR {d : List ℤ} (x y : List ℤ × List ℤ) {k s : ℝ}
    (hs : s ^ 2 = zpolyEvalR d k) :
    zpolyEvalR (surdMul d x y).1 k + zpolyEvalR (surdMul d x y).2 k * s =
      (zpolyEvalR x.1 k + zpolyEvalR x.2 k * s) *
        (zpolyEvalR y.1 k + zpolyEvalR y.2 k * s) := by
  simp only [surdMul, zpolyEvalR_add, zpolyEvalR_mul, ← hs]
  ring

def rungeDiscPoly (g : ℕ) (w : ℤ) : List ℤ :=
  zpolyAdd (zpolyMul [5 * (g : ℤ) - 1, 2] [5 * (g : ℤ) - 1, 2]) [8 * w, 16, 16]

lemma rungeDiscPoly_evalR (g : ℕ) (w : ℤ) (k : ℝ) :
    zpolyEvalR (rungeDiscPoly g w) k =
      (2 * k + 5 * (g : ℝ) - 1) ^ 2 + 8 * (2 * k ^ 2 + 2 * k + (w : ℝ)) := by
  simp only [rungeDiscPoly, zpolyEvalR_add, zpolyEvalR_mul, zpolyEvalR, Int.cast_mul,
    Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
  ring

def surdProdLHS1 (g : ℕ) (d : List ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([1], [])
  | n + 1 => surdMul d (surdProdLHS1 g d n) ([5 * (g : ℤ) - 1 - 4 * (n : ℤ), 6], [1])

def surdProdK : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => zpolyMul (surdProdK n) [4 * ((n : ℤ) + 1), 4]

def surdProdRHS (g : ℕ) (d : List ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([1], [])
  | n + 1 => surdMul d (surdProdRHS g d n) ([5 * (g : ℤ) - 1 - 4 * (n : ℤ), 2], [1])

/-- Build `(C_w, A_w, Δ_w, N_w)` such that `4^{2g} P_{g,g}(m_w(k), k) = C_w(k) + A_w(k) √Δ_w(k)`
and `N_w = C_w^2 - A_w^2 * Δ_w`. -/
def buildDiagSurd (g : ℕ) (w : ℤ) : List ℤ × List ℤ × List ℤ × List ℤ :=
  let d := rungeDiscPoly g w
  let lhs1 := surdProdLHS1 g d g
  let kp := surdProdK g
  let la := zpolyMul lhs1.1 kp
  let lb := zpolyMul lhs1.2 kp
  let rhs := surdProdRHS g d (g + g)
  let cw := zpolySub la rhs.1
  let aw := zpolySub lb rhs.2
  let nw := zpolySub (zpolyMul cw cw) (zpolyMul (zpolyMul aw aw) d)
  (cw, aw, d, nw)

lemma four_pow_mul_shiftPolyR_rungeUpperRoot (g : ℕ) (w : ℤ) {k : ℝ}
    (hdisc : 0 ≤ zpolyEvalR (rungeDiscPoly g w) k) :
    let (cw, aw, d, _) := buildDiagSurd g w
    (4 : ℝ) ^ (2 * g) * shiftPolyR g g (rungeUpperRoot g (w : ℝ) k) k =
      zpolyEvalR cw k + zpolyEvalR aw k * Real.sqrt (zpolyEvalR d k) := by
  dsimp only [buildDiagSurd]
  set d := rungeDiscPoly g w
  set s := Real.sqrt (zpolyEvalR d k)
  have hs_sq : s ^ 2 = zpolyEvalR d k := Real.sq_sqrt hdisc
  have hm_eq : 4 * rungeUpperRoot g (w : ℝ) k = (2 * k + 5 * (g : ℝ) - 1) + s := by
    unfold rungeUpperRoot
    rw [← rungeDiscPoly_evalR g w k]
    dsimp [s, d]
    ring
  have hlhs1 : ∀ n : ℕ,
      zpolyEvalR (surdProdLHS1 g d n).1 k + zpolyEvalR (surdProdLHS1 g d n).2 k * s =
        ∏ i ∈ Finset.range n, (4 * (rungeUpperRoot g (w : ℝ) k + k - (i : ℝ))) := by
    intro n
    induction n with
    | zero => simp [surdProdLHS1, zpolyEvalR]
    | succ n ih =>
      rw [surdProdLHS1, surdMul_evalR _ _ hs_sq, ih, Finset.prod_range_succ]
      congr 1
      simp only [zpolyEvalR, mul_zero, add_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_one]
      linarith
  have hkp : ∀ n : ℕ,
      zpolyEvalR (surdProdK n) k = ∏ j ∈ Finset.range n, (4 * (k + (j : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => simp [surdProdK, zpolyEvalR]
    | succ n ih =>
      rw [surdProdK, zpolyEvalR_mul, ih, Finset.prod_range_succ]
      congr 1
      simp only [zpolyEvalR, mul_zero, add_zero, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_one]
      ring
  have hrhs : ∀ n : ℕ,
      zpolyEvalR (surdProdRHS g d n).1 k + zpolyEvalR (surdProdRHS g d n).2 k * s =
        ∏ r ∈ Finset.range n, (4 * (rungeUpperRoot g (w : ℝ) k - (r : ℝ))) := by
    intro n
    induction n with
    | zero => simp [surdProdRHS, zpolyEvalR]
    | succ n ih =>
      rw [surdProdRHS, surdMul_evalR _ _ hs_sq, ih, Finset.prod_range_succ]
      congr 1
      simp only [zpolyEvalR, mul_zero, add_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_one]
      linarith
  simp only [zpolyEvalR_sub, zpolyEvalR_mul]
  have hcomb1 :
      zpolyEvalR (surdProdLHS1 g d g).1 k * zpolyEvalR (surdProdK g) k +
        zpolyEvalR (surdProdLHS1 g d g).2 k * zpolyEvalR (surdProdK g) k * s =
      (∏ i ∈ Finset.range g, (4 * (rungeUpperRoot g (w : ℝ) k + k - (i : ℝ)))) *
        (∏ j ∈ Finset.range g, (4 * (k + (j : ℝ) + 1))) := by
    rw [← hlhs1 g, ← hkp g]; ring
  have hcomb2 := hrhs (g + g)
  have h4_lhs :
      (∏ i ∈ Finset.range g, (4 * (rungeUpperRoot g (w : ℝ) k + k - (i : ℝ)))) *
        (∏ j ∈ Finset.range g, (4 * (k + (j : ℝ) + 1))) =
      (4 : ℝ) ^ (2 * g) *
        ((∏ i ∈ Finset.range g, (rungeUpperRoot g (w : ℝ) k + k - (i : ℝ))) *
          (∏ j ∈ Finset.range g, (k + (j : ℝ) + 1))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      show 2 * g = g + g by omega, pow_add]
    ring
  have h4_rhs :
      (∏ r ∈ Finset.range (g + g), (4 * (rungeUpperRoot g (w : ℝ) k - (r : ℝ)))) =
      (4 : ℝ) ^ (2 * g) *
        (∏ r ∈ Finset.range (g + g), (rungeUpperRoot g (w : ℝ) k - (r : ℝ))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      show 2 * g = g + g by omega]
  unfold shiftPolyR
  dsimp [s, d] at hcomb1 hcomb2 ⊢
  linarith

/-- Exact integer test for `c + a * √d > 0` (given `d > 0`). -/
def surdPosBool (c a d : ℤ) : Bool :=
  if 0 ≤ c && 0 ≤ a then decide (0 < c || 0 < a)
  else if c ≤ 0 && a ≤ 0 then false
  else if 0 < c then decide (a * a * d < c * c)
  else decide (c * c < a * a * d)

/-- Exact integer test for `c + a * √d < 0` (given `d > 0`). -/
def surdNegBool (c a d : ℤ) : Bool :=
  surdPosBool (-c) (-a) d

lemma surdPos_of_surdPosBool {c a d : ℤ} (hd : 0 < (d : ℝ))
    (h : surdPosBool c a d = true) :
    0 < (c : ℝ) + (a : ℝ) * Real.sqrt (d : ℝ) := by
  unfold surdPosBool at h
  have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd
  have hs_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd)
  by_cases h1 : (decide (0 ≤ c) && decide (0 ≤ a)) = true
  · simp only [h1, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h1 h
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1.1
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1.2
    rcases h with hc_pos | ha_pos
    · have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      nlinarith
    · have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      nlinarith
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (decide (c ≤ 0) && decide (a ≤ 0)) = true
    · simp only [h2, ↓reduceIte] at h
      cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : 0 < c
      · simp only [h3, ↓reduceIte, decide_eq_true_eq] at h
        have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h3
        have hsq : (a : ℝ) ^ 2 * (d : ℝ) < (c : ℝ) ^ 2 := by
          have hcast : ((a * a * d : ℤ) : ℝ) < ((c * c : ℤ) : ℝ) := by exact_mod_cast h
          push_cast at hcast; linarith
        rcases le_or_gt 0 (a : ℝ) with ha0 | ha_neg
        · nlinarith
        · have hprod_nn : 0 ≤ (-a : ℝ) * Real.sqrt (d : ℝ) := by nlinarith
          have hsq2 : ((-a : ℝ) * Real.sqrt (d : ℝ)) ^ 2 < (c : ℝ) ^ 2 := by
            calc ((-a : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (a : ℝ) ^ 2 * Real.sqrt (d : ℝ) ^ 2 := by ring
              _ = (a : ℝ) ^ 2 * (d : ℝ) := by rw [hs_sq]
              _ < (c : ℝ) ^ 2 := hsq
          nlinarith
      · simp only [h3, ↓reduceIte, decide_eq_true_eq] at h
        have hc0 : c ≤ 0 := by omega
        have hc_le : (c : ℝ) ≤ 0 := by exact_mod_cast hc0
        have ha_gt : 0 < (a : ℝ) := by
          have ha0 : 0 < a := by
            by_contra ha_le
            have ha_le' : a ≤ 0 := by omega
            simp [hc0, ha_le'] at h2
          exact_mod_cast ha0
        have hsq : (c : ℝ) ^ 2 < (a : ℝ) ^ 2 * (d : ℝ) := by
          have hcast : ((c * c : ℤ) : ℝ) < ((a * a * d : ℤ) : ℝ) := by exact_mod_cast h
          push_cast at hcast; linarith
        have hsq2 : (-c : ℝ) ^ 2 < ((a : ℝ) * Real.sqrt (d : ℝ)) ^ 2 := by
          calc (-c : ℝ) ^ 2 = (c : ℝ) ^ 2 := by ring
            _ < (a : ℝ) ^ 2 * (d : ℝ) := hsq
            _ = ((a : ℝ) * Real.sqrt (d : ℝ)) ^ 2 := by rw [mul_pow, hs_sq]
        have has_pos : 0 < (a : ℝ) * Real.sqrt (d : ℝ) := mul_pos ha_gt hs_pos
        nlinarith

lemma surdNeg_of_surdNegBool {c a d : ℤ} (hd : 0 < (d : ℝ))
    (h : surdNegBool c a d = true) :
    (c : ℝ) + (a : ℝ) * Real.sqrt (d : ℝ) < 0 := by
  unfold surdNegBool at h
  have hp := surdPos_of_surdPosBool hd h
  push_cast at hp
  linarith

/-- Boundary polynomial `W_g(2g - 1, k) - w_lo = -2k^2 - 4gk - (2g - 1)*(g + 1) - w_lo`. -/
def boundaryQPoly (g : ℕ) (w : ℤ) : List ℤ :=
  [2 * (2 * (g : ℤ) - 1) ^ 2 - (5 * (g : ℤ) - 1) * (2 * (g : ℤ) - 1) - w,
    -2 * (2 * (g : ℤ) - 1) - 2, -2]

lemma boundaryQPoly_evalR (g : ℕ) (w : ℤ) (k : ℝ) :
    zpolyEvalR (boundaryQPoly g w) k = WReal g (2 * (g : ℝ) - 1) k - (w : ℝ) := by
  unfold boundaryQPoly WReal
  simp only [zpolyEvalR, mul_zero, add_zero, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_one, Int.cast_neg]
  ring

/-- Direct structural product `∏_{i < n} f i` over `ℤ` for fast kernel `decide` evaluation. -/
def intProdRange (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => intProdRange f n * f n

lemma intProdRange_eq_prod (f : ℕ → ℤ) (n : ℕ) :
    intProdRange f n = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [intProdRange]
  | succ n ih => rw [intProdRange, Finset.prod_range_succ, ih]

/-- Fast `Finset`-free mirror of `shiftPolyZ` for kernel `decide` bracket verification. -/
def shiftPolyZFast (d e : ℕ) (m k : ℤ) : ℤ :=
  intProdRange (fun i => m + k - (i : ℤ)) d * intProdRange (fun j => k + (j : ℤ) + 1) e -
    intProdRange (fun r => m - (r : ℤ)) (d + e)

lemma shiftPolyZFast_eq (d e : ℕ) (m k : ℤ) :
    shiftPolyZFast d e m k = shiftPolyZ d e m k := by
  simp [shiftPolyZFast, shiftPolyZ, intProdRange_eq_prod]

/-- Computable boolean certificate verifying `2 ≤ g ≤ 10` across ALL `k ≥ 1` and `m ≥ 2g`:
1. Taylor-shifted surd norms `N_{w_lo}(t + k₀)` and `N_{w_hi}(t + k₀)` are uniform-sign non-zero,
   discriminants `Δ_{w}(t + k₀) > 0`, `W_g(2g - 1, t + k₀) < w_lo`, and at `k = k₀`
   `P_{g,g}(m_{w_lo}(k₀), k₀) > 0 > P_{g,g}(m_{w_hi}(k₀), k₀)`;
2. For each `1 ≤ k < k₀`, `m₀ = brackets[k - 1]` satisfies `2g - 1 ≤ m₀` and
   `P_{g,g}(m₀, k) > 0 > P_{g,g}(m₀ + 1, k)`. -/
def checkDiagCompleteCert (g k₀ : ℕ) (brackets : List ℕ) : Bool :=
  let w_lo := wLo g
  let w_hi := wHi g
  let (c_lo, a_lo, d_lo, n_lo) := buildDiagSurd g w_lo
  let (c_hi, a_hi, d_hi, n_hi) := buildDiagSurd g w_hi
  let qb := boundaryQPoly g w_lo
  let tail_ok :=
    decide (1 ≤ k₀) &&
    allPosCoeffs (zpolyShift d_lo (k₀ : ℤ)) &&
    allPosCoeffs (zpolyShift d_hi (k₀ : ℤ)) &&
    allNegCoeffs (zpolyShift qb (k₀ : ℤ)) &&
    sameSignNonzero (zpolyShift n_lo (k₀ : ℤ)) &&
    sameSignNonzero (zpolyShift n_hi (k₀ : ℤ)) &&
    surdPosBool (zpolyEval c_lo (k₀ : ℤ)) (zpolyEval a_lo (k₀ : ℤ)) (zpolyEval d_lo (k₀ : ℤ)) &&
    surdNegBool (zpolyEval c_hi (k₀ : ℤ)) (zpolyEval a_hi (k₀ : ℤ)) (zpolyEval d_hi (k₀ : ℤ))
  let head_ok :=
    decide (brackets.length + 1 = k₀) &&
    (List.range (k₀ - 1)).all (fun idx =>
      let k := idx + 1
      let m₀ := brackets.getD idx 0
      decide (2 * g - 1 ≤ m₀) &&
      decide (0 < shiftPolyZFast g g (m₀ : ℤ) (k : ℤ)) &&
      decide (shiftPolyZFast g g ((m₀ : ℤ) + 1) (k : ℤ) < 0))
  tail_ok && head_ok

/-- Soundness of `checkDiagCompleteCert`: if `checkDiagCompleteCert g k₀ brackets = true` (`g ≥ 2`),
then `¬ IsShiftSolution g g m k` for **all** `m, k : ℕ`. -/
theorem no_shiftSolution_of_checkDiagCompleteCert {g k₀ : ℕ} {brackets : List ℕ}
    (hg : 2 ≤ g) (hcert : checkDiagCompleteCert g k₀ brackets = true) :
    ∀ m k : ℕ, ¬ IsShiftSolution g g m k := by
  intro m k hsol
  rw [isShiftSolution_iff_shiftPolyZ] at hsol
  rcases hsol with ⟨hk1, hm_ge, hpoly0⟩
  unfold checkDiagCompleteCert at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨hk₀1_b, hd_lo_b⟩, hd_hi_b⟩, hqb_b⟩, hn_lo_b⟩, hn_hi_b⟩,
    hs_lo_b⟩, hs_hi_b⟩, hlen_b, hall_b⟩
  have hk₀1 : 1 ≤ k₀ := of_decide_eq_true hk₀1_b
  rcases lt_or_ge k k₀ with hk_small | hk_large
  · -- Small k: 1 ≤ k < k₀, killed by exact integer bracket!
    have _hlen : brackets.length + 1 = k₀ := of_decide_eq_true hlen_b
    have hidx_mem : k - 1 ∈ List.range (k₀ - 1) := List.mem_range.mpr (by omega)
    have hidx_ok := List.all_eq_true.mp hall_b (k - 1) hidx_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, shiftPolyZFast_eq] at hidx_ok
    rcases hidx_ok with ⟨⟨hm₀_ge, hlo⟩, hhi⟩
    have hk_sub : k - 1 + 1 = k := by omega
    rw [hk_sub] at hlo hhi
    set m₀ := brackets.getD (k - 1) 0
    have hm₀_z : ((g + g : ℕ) : ℤ) - 1 ≤ (m₀ : ℤ) := by
      have : g + g - 1 ≤ m₀ := by omega
      omega
    have hm_z : ((g + g : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge
    exact shiftPolyZ_ne_zero_of_bracket (by omega) (by exact_mod_cast hk1) hm₀_z hlo hhi hm_z hpoly0
  · -- Large k: k ≥ k₀, trapped strictly between wLo g and wHi g = wLo g + 1!
    set w_lo := wLo g
    set w_hi := wHi g
    set c_lo := (buildDiagSurd g w_lo).1
    set a_lo := (buildDiagSurd g w_lo).2.1
    set d_lo := (buildDiagSurd g w_lo).2.2.1
    set n_lo := (buildDiagSurd g w_lo).2.2.2
    set c_hi := (buildDiagSurd g w_hi).1
    set a_hi := (buildDiagSurd g w_hi).2.1
    set d_hi := (buildDiagSurd g w_hi).2.2.1
    set n_hi := (buildDiagSurd g w_hi).2.2.2
    -- Continuity and non-vanishing of surd functions on [k₀, k]
    have ht_ge : ∀ x : ℝ, (k₀ : ℝ) ≤ x → 0 ≤ x - (k₀ : ℝ) := fun x hx => by linarith
    have hd_lo_pos : ∀ x : ℝ, (k₀ : ℝ) ≤ x → 0 < zpolyEvalR d_lo x := by
      intro x hx
      have hsh := zpolyEvalR_pos_of_allPosCoeffs hd_lo_b (ht_ge x hx)
      rw [zpolyEvalR_shift] at hsh
      have : x - (k₀ : ℝ) + ((k₀ : ℤ) : ℝ) = x := by push_cast; ring
      rwa [this] at hsh
    have hd_hi_pos : ∀ x : ℝ, (k₀ : ℝ) ≤ x → 0 < zpolyEvalR d_hi x := by
      intro x hx
      have hsh := zpolyEvalR_pos_of_allPosCoeffs hd_hi_b (ht_ge x hx)
      rw [zpolyEvalR_shift] at hsh
      have : x - (k₀ : ℝ) + ((k₀ : ℤ) : ℝ) = x := by push_cast; ring
      rwa [this] at hsh
    -- Surd functions F_lo(x) and F_hi(x) never vanish on [k₀, ∞)
    let F_lo : ℝ → ℝ := fun x => zpolyEvalR c_lo x + zpolyEvalR a_lo x * Real.sqrt (zpolyEvalR d_lo x)
    let F_hi : ℝ → ℝ := fun x => zpolyEvalR c_hi x + zpolyEvalR a_hi x * Real.sqrt (zpolyEvalR d_hi x)
    have hF_lo_ne : ∀ x : ℝ, (k₀ : ℝ) ≤ x → F_lo x ≠ 0 := by
      intro x hx hzero
      have hsh := zpolyEvalR_ne_zero_of_sameSign hn_lo_b (ht_ge x hx)
      rw [zpolyEvalR_shift] at hsh
      have hxe : x - (k₀ : ℝ) + ((k₀ : ℤ) : ℝ) = x := by push_cast; ring
      rw [hxe] at hsh
      have hnorm : zpolyEvalR n_lo x =
          F_lo x * (zpolyEvalR c_lo x - zpolyEvalR a_lo x * Real.sqrt (zpolyEvalR d_lo x)) := by
        have hsq : Real.sqrt (zpolyEvalR d_lo x) ^ 2 = zpolyEvalR d_lo x :=
          Real.sq_sqrt (le_of_lt (hd_lo_pos x hx))
        change zpolyEvalR (zpolySub (zpolyMul c_lo c_lo) (zpolyMul (zpolyMul a_lo a_lo) d_lo)) x =
          (zpolyEvalR c_lo x + zpolyEvalR a_lo x * Real.sqrt (zpolyEvalR d_lo x)) *
            (zpolyEvalR c_lo x - zpolyEvalR a_lo x * Real.sqrt (zpolyEvalR d_lo x))
        rw [zpolyEvalR_sub, zpolyEvalR_mul, zpolyEvalR_mul, zpolyEvalR_mul]
        linear_combination (zpolyEvalR a_lo x) ^ 2 * hsq
      rw [hzero, zero_mul] at hnorm
      exact hsh hnorm
    have hF_hi_ne : ∀ x : ℝ, (k₀ : ℝ) ≤ x → F_hi x ≠ 0 := by
      intro x hx hzero
      have hsh := zpolyEvalR_ne_zero_of_sameSign hn_hi_b (ht_ge x hx)
      rw [zpolyEvalR_shift] at hsh
      have hxe : x - (k₀ : ℝ) + ((k₀ : ℤ) : ℝ) = x := by push_cast; ring
      rw [hxe] at hsh
      have hnorm : zpolyEvalR n_hi x =
          F_hi x * (zpolyEvalR c_hi x - zpolyEvalR a_hi x * Real.sqrt (zpolyEvalR d_hi x)) := by
        have hsq : Real.sqrt (zpolyEvalR d_hi x) ^ 2 = zpolyEvalR d_hi x :=
          Real.sq_sqrt (le_of_lt (hd_hi_pos x hx))
        change zpolyEvalR (zpolySub (zpolyMul c_hi c_hi) (zpolyMul (zpolyMul a_hi a_hi) d_hi)) x =
          (zpolyEvalR c_hi x + zpolyEvalR a_hi x * Real.sqrt (zpolyEvalR d_hi x)) *
            (zpolyEvalR c_hi x - zpolyEvalR a_hi x * Real.sqrt (zpolyEvalR d_hi x))
        rw [zpolyEvalR_sub, zpolyEvalR_mul, zpolyEvalR_mul, zpolyEvalR_mul]
        linear_combination (zpolyEvalR a_hi x) ^ 2 * hsq
      rw [hzero, zero_mul] at hnorm
      exact hsh hnorm
    -- Sign at k₀: F_lo(k₀) > 0 and F_hi(k₀) < 0
    have hF_lo_k0 : 0 < F_lo (k₀ : ℝ) := by
      have hd0 : 0 < (zpolyEval d_lo (k₀ : ℤ) : ℝ) := by
        have := hd_lo_pos (k₀ : ℝ) le_rfl
        have heq := zpolyEvalR_intCast d_lo (k₀ : ℤ)
        push_cast at heq; linarith
      have hp := surdPos_of_surdPosBool hd0 hs_lo_b
      dsimp [F_lo]
      have hc := zpolyEvalR_intCast c_lo (k₀ : ℤ)
      have ha := zpolyEvalR_intCast a_lo (k₀ : ℤ)
      have hd := zpolyEvalR_intCast d_lo (k₀ : ℤ)
      push_cast at hc ha hd
      rw [hc, ha, hd]; exact hp
    have hF_hi_k0 : F_hi (k₀ : ℝ) < 0 := by
      have hd0 : 0 < (zpolyEval d_hi (k₀ : ℤ) : ℝ) := by
        have := hd_hi_pos (k₀ : ℝ) le_rfl
        have heq := zpolyEvalR_intCast d_hi (k₀ : ℤ)
        push_cast at heq; linarith
      have hn := surdNeg_of_surdNegBool hd0 hs_hi_b
      dsimp [F_hi]
      have hc := zpolyEvalR_intCast c_hi (k₀ : ℤ)
      have ha := zpolyEvalR_intCast a_hi (k₀ : ℤ)
      have hd := zpolyEvalR_intCast d_hi (k₀ : ℤ)
      push_cast at hc ha hd
      rw [hc, ha, hd]; exact hn
    -- By IVT on [k₀, k], F_lo(k) > 0 and F_hi(k) < 0!
    have hk_ge_r : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_large
    have hF_lo_k : 0 < F_lo (k : ℝ) := by
      by_contra hle
      have hcont : ContinuousOn F_lo (Set.Icc (k₀ : ℝ) (k : ℝ)) := by
        dsimp [F_lo]
        exact (continuous_zpolyEvalR c_lo).continuousOn.add
          ((continuous_zpolyEvalR a_lo).continuousOn.mul
            (Real.continuous_sqrt.comp (continuous_zpolyEvalR d_lo)).continuousOn)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (F_lo (k : ℝ)) (F_lo (k₀ : ℝ)) :=
        ⟨by linarith, le_of_lt hF_lo_k0⟩
      obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hk_ge_r hcont h0_mem
      exact hF_lo_ne z hz_mem.1 hz0
    have hF_hi_k : F_hi (k : ℝ) < 0 := by
      by_contra hge
      have hcont : ContinuousOn F_hi (Set.Icc (k₀ : ℝ) (k : ℝ)) := by
        dsimp [F_hi]
        exact (continuous_zpolyEvalR c_hi).continuousOn.add
          ((continuous_zpolyEvalR a_hi).continuousOn.mul
            (Real.continuous_sqrt.comp (continuous_zpolyEvalR d_hi)).continuousOn)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (F_hi (k₀ : ℝ)) (F_hi (k : ℝ)) :=
        ⟨le_of_lt hF_hi_k0, by linarith⟩
      obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc hk_ge_r hcont h0_mem
      exact hF_hi_ne z hz_mem.1 hz0
    -- Convert to shiftPolyR g g (m_lo) k > 0 > shiftPolyR g g (m_hi) k
    set m_lo := rungeUpperRoot g (w_lo : ℝ) (k : ℝ)
    set m_hi := rungeUpperRoot g (w_hi : ℝ) (k : ℝ)
    have hd_lo_k : 0 < (2 * (k : ℝ) + 5 * (g : ℝ) - 1) ^ 2 +
        8 * (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + (w_lo : ℝ)) := by
      have hd : 0 < zpolyEvalR (rungeDiscPoly g w_lo) (k : ℝ) := hd_lo_pos (k : ℝ) hk_ge_r
      rwa [rungeDiscPoly_evalR] at hd
    have hd_hi_k : 0 < (2 * (k : ℝ) + 5 * (g : ℝ) - 1) ^ 2 +
        8 * (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + (w_hi : ℝ)) := by
      have hd : 0 < zpolyEvalR (rungeDiscPoly g w_hi) (k : ℝ) := hd_hi_pos (k : ℝ) hk_ge_r
      rwa [rungeDiscPoly_evalR] at hd
    have hP_lo_pos : 0 < shiftPolyR g g m_lo (k : ℝ) := by
      have hid := four_pow_mul_shiftPolyR_rungeUpperRoot g w_lo (le_of_lt (hd_lo_pos (k : ℝ) hk_ge_r))
      dsimp only at hid
      have h4 : (0 : ℝ) < (4 : ℝ) ^ (2 * g) := by positivity
      have : 0 < (4 : ℝ) ^ (2 * g) * shiftPolyR g g m_lo (k : ℝ) := by
        rw [hid]; exact hF_lo_k
      exact pos_of_mul_pos_right this (le_of_lt h4)
    have hP_hi_neg : shiftPolyR g g m_hi (k : ℝ) < 0 := by
      have hid := four_pow_mul_shiftPolyR_rungeUpperRoot g w_hi (le_of_lt (hd_hi_pos (k : ℝ) hk_ge_r))
      dsimp only at hid
      have h4 : (0 : ℝ) < (4 : ℝ) ^ (2 * g) := by positivity
      have : (4 : ℝ) ^ (2 * g) * shiftPolyR g g m_hi (k : ℝ) < 0 := by
        rw [hid]; exact hF_hi_k
      exact neg_of_mul_neg_right this (le_of_lt h4)
    -- Show 2*g - 1 < m_lo < m_hi from boundaryQPoly(2g - 1, k) < 0
    have hqb_neg : WReal g (2 * (g : ℝ) - 1) (k : ℝ) < (w_lo : ℝ) := by
      have hsh := zpolyEvalR_neg_of_allNegCoeffs hqb_b (ht_ge (k : ℝ) hk_ge_r)
      rw [zpolyEvalR_shift] at hsh
      have hxe : (k : ℝ) - (k₀ : ℝ) + ((k₀ : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
      rw [hxe, boundaryQPoly_evalR] at hsh
      linarith
    have hW_mlo : WReal g m_lo (k : ℝ) = (w_lo : ℝ) := rungeUpperRoot_spec (le_of_lt hd_lo_k)
    have hW_mhi : WReal g m_hi (k : ℝ) = (w_hi : ℝ) := rungeUpperRoot_spec (le_of_lt hd_hi_k)
    have hmlo_gt_vertex : (k : ℝ) / 2 + (5 * (g : ℝ) - 1) / 4 < m_lo := by
      dsimp [m_lo, rungeUpperRoot]
      have hs := Real.sqrt_pos.mpr hd_lo_k
      linarith
    have hmlo_gt_2gm1 : 2 * (g : ℝ) - 1 < m_lo := by
      by_contra hle
      have hd_eq : (2 * (k : ℝ) + 5 * (g : ℝ) - 1) ^ 2 +
            8 * (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + (w_lo : ℝ)) -
            (4 * (2 * (g : ℝ) - 1) - (2 * (k : ℝ) + 5 * (g : ℝ) - 1)) ^ 2 =
          -8 * (WReal g (2 * (g : ℝ) - 1) (k : ℝ) - (w_lo : ℝ)) := by
        unfold WReal; ring
      set D := (2 * (k : ℝ) + 5 * (g : ℝ) - 1) ^ 2 +
        8 * (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + (w_lo : ℝ))
      set T := 4 * (2 * (g : ℝ) - 1) - (2 * (k : ℝ) + 5 * (g : ℝ) - 1)
      have hT_sq : T ^ 2 < D := by linarith
      have hT_lt : T < Real.sqrt D := by
        rcases le_or_gt T 0 with hT0 | _
        · exact lt_of_le_of_lt hT0 (Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg T) hT_sq))
        · exact Real.lt_sqrt_of_sq_lt hT_sq
      dsimp [m_lo, rungeUpperRoot, D, T] at hle hT_lt
      linarith
    -- Now m_lo < m < m_hi by shiftPolyR monotonicity!
    have hpoly_r : shiftPolyR g g (m : ℝ) (k : ℝ) = 0 := by
      rw [shiftPolyR_natCast, hpoly0, Int.cast_zero]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hm_ge_r : ((g + g : ℕ) : ℝ) - 1 ≤ (m : ℝ) := by
      have hcast : ((g + g : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith
    have hmlo_lt_m : m_lo < (m : ℝ) := by
      rcases lt_trichotomy m_lo (m : ℝ) with hlt | heq | hgt
      · exact hlt
      · rw [heq] at hP_lo_pos; linarith
      · have := shiftPolyR_pos_of_lt_of_nonneg (by omega) hk_pos hm_ge_r hgt (le_of_lt hP_lo_pos)
        linarith
    have hm_lt_mhi : (m : ℝ) < m_hi := by
      rcases lt_trichotomy (m : ℝ) m_hi with hlt | heq | hgt
      · exact hlt
      · rw [← heq] at hP_hi_neg; linarith
      · have hmhi_gt : ((g + g : ℕ) : ℝ) - 1 ≤ m_hi := by
          have hw_lt : (w_lo : ℝ) < (w_hi : ℝ) := by
            dsimp [w_lo, w_hi, wHi]; push_cast; linarith
          have hd1 : ((2 * (k : ℝ) + 5 * (g : ℝ) - 1) ^ 2 +
              8 * (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + (w_lo : ℝ))) <
              ((2 * (k : ℝ) + 5 * (g : ℝ) - 1) ^ 2 +
              8 * (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + (w_hi : ℝ))) := by linarith
          have hs_lt : m_lo < m_hi := by
            dsimp [m_lo, m_hi, rungeUpperRoot]
            have := Real.sqrt_lt_sqrt (le_of_lt hd_lo_k) hd1
            linarith
          push_cast; linarith
        have := shiftPolyR_neg_of_lt_of_nonpos (by omega) hk_pos hmhi_gt hgt (le_of_lt hP_hi_neg)
        linarith
    -- Strictly monotone WReal on [m_lo, m_hi] gives w_lo < W g m k < w_hi = w_lo + 1!
    have hW_gt : (w_lo : ℝ) < (W g (m : ℤ) (k : ℤ) : ℝ) := by
      have hmon := WReal_strictMono_m (k : ℝ) hg (le_of_lt hmlo_gt_vertex) hmlo_lt_m
      rw [hW_mlo, WReal_natCast] at hmon
      exact hmon
    have hW_lt : (W g (m : ℤ) (k : ℤ) : ℝ) < (w_hi : ℝ) := by
      have hmon := WReal_strictMono_m (k : ℝ) hg
        (le_of_lt (lt_trans hmlo_gt_vertex hmlo_lt_m)) hm_lt_mhi
      rw [hW_mhi, WReal_natCast] at hmon
      exact hmon
    have hz1 : wLo g < W g (m : ℤ) (k : ℤ) := by exact_mod_cast hW_gt
    have hz2 : W g (m : ℤ) (k : ℤ) < wLo g + 1 := by exact_mod_cast hW_lt
    omega

/-- Exact small-`k` bracket table for `2 ≤ g ≤ 10`. -/
def diagCertTable : List (ℕ × ℕ × List ℕ) :=
  [ (2, 2, [5]),
    (3, 3, [7, 8]),
    (4, 6, [9, 10, 12, 14, 15]),
    (5, 19, [11, 12, 14, 15, 17, 19, 20, 22, 23, 25, 27, 28, 30, 31, 33, 35, 36, 38]),
    (6, 8, [13, 14, 16, 17, 19, 21, 22]),
    (7, 38, [15, 16, 18, 19, 21, 22, 24, 26, 27, 29, 30, 32, 34, 35, 37, 38, 40, 42, 43,
             45, 46, 48, 50, 51, 53, 54, 56, 58, 59, 61, 63, 64, 66, 67, 69, 71, 72]),
    (8, 26, [17, 18, 20, 21, 23, 24, 26, 27, 29, 31, 32, 34, 35, 37, 39, 40, 42, 43, 45,
             47, 48, 50, 51, 53, 55]),
    (9, 23, [19, 20, 22, 23, 25, 26, 28, 29, 31, 33, 34, 36, 37, 39, 41, 42, 44, 45, 47,
             49, 50, 52]),
    (10, 41, [21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 38, 39, 41, 42, 44, 46, 47, 49,
              50, 52, 54, 55, 57, 58, 60, 62, 63, 65, 66, 68, 70, 71, 73, 75, 76, 78, 79,
              81, 83]) ]

theorem diagCert_g2 : checkDiagCompleteCert 2 2 [5] = true := by decide
theorem diagCert_g3 : checkDiagCompleteCert 3 3 [7, 8] = true := by decide
theorem diagCert_g4 : checkDiagCompleteCert 4 6 [9, 10, 12, 14, 15] = true := by decide
theorem diagCert_g5 : checkDiagCompleteCert 5 19
    [11, 12, 14, 15, 17, 19, 20, 22, 23, 25, 27, 28, 30, 31, 33, 35, 36, 38] = true := by decide
theorem diagCert_g6 : checkDiagCompleteCert 6 8
    [13, 14, 16, 17, 19, 21, 22] = true := by decide
set_option maxRecDepth 200000 in
theorem diagCert_g7 : checkDiagCompleteCert 7 38
    [15, 16, 18, 19, 21, 22, 24, 26, 27, 29, 30, 32, 34, 35, 37, 38, 40, 42, 43,
     45, 46, 48, 50, 51, 53, 54, 56, 58, 59, 61, 63, 64, 66, 67, 69, 71, 72] = true := by decide
set_option maxRecDepth 200000 in
theorem diagCert_g8 : checkDiagCompleteCert 8 26
    [17, 18, 20, 21, 23, 24, 26, 27, 29, 31, 32, 34, 35, 37, 39, 40, 42, 43, 45,
     47, 48, 50, 51, 53, 55] = true := by decide
set_option maxRecDepth 200000 in
theorem diagCert_g9 : checkDiagCompleteCert 9 23
    [19, 20, 22, 23, 25, 26, 28, 29, 31, 33, 34, 36, 37, 39, 41, 42, 44, 45, 47,
     49, 50, 52] = true := by decide
set_option maxRecDepth 200000 in
theorem diagCert_g10 : checkDiagCompleteCert 10 41
    [21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 38, 39, 41, 42, 44, 46, 47, 49,
     50, 52, 54, 55, 57, 58, 60, 62, 63, 65, 66, 68, 70, 71, 73, 75, 76, 78, 79,
     81, 83] = true := by decide

/-- **Theorem 1.4(2) (`diagonal_shift_empty_2_to_10`):**
Complete zero-solution emptiness for `2 ≤ g ≤ 10`: for every `2 ≤ g ≤ 10` and **all** `m, k : ℕ`,
`¬ IsShiftSolution g g m k` (proved unconditionally in the Lean kernel with zero `native_decide`). -/
theorem diagonal_shift_empty_2_to_10 {g m k : ℕ} (hg2 : 2 ≤ g) (hg10 : g ≤ 10) :
    ¬ IsShiftSolution g g m k := by
  interval_cases g
  · exact no_shiftSolution_of_checkDiagCompleteCert (by omega) diagCert_g2 m k
  · exact no_shiftSolution_of_checkDiagCompleteCert (by omega) diagCert_g3 m k
  · exact no_shiftSolution_of_checkDiagCompleteCert (by omega) diagCert_g4 m k
  · exact no_shiftSolution_of_checkDiagCompleteCert (by omega) diagCert_g5 m k
  · exact no_shiftSolution_of_checkDiagCompleteCert (by omega) diagCert_g6 m k
  · exact no_shiftSolution_of_checkDiagCompleteCert (by omega) diagCert_g7 m k
  · exact no_shiftSolution_of_checkDiagCompleteCert (by omega) diagCert_g8 m k
  · exact no_shiftSolution_of_checkDiagCompleteCert (by omega) diagCert_g9 m k
  · exact no_shiftSolution_of_checkDiagCompleteCert (by omega) diagCert_g10 m k

/-! ## 5. All-`g ≥ 2` Small-Column Degree-Jump Obstruction -/

/-- Degree-jump column obstruction: for **every** `k ≥ 1` and **every** `g ≥ (k + 1) * 2 ^ k - k`,
`¬ IsShiftSolution g g m k` across all `m : ℕ` (`m_*(k)` is trapped strictly in
`(2g + k, 2g + k + 1)`). -/
theorem diagonal_col_empty_of_degree_jump {g k m : ℕ} (hk : 1 ≤ k)
    (hg : (k + 1) * 2 ^ k - k ≤ g) :
    ¬ IsShiftSolution g g m k := by
  have hg1 : 2 ≤ g := by
    have hpow : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      simpa using this
    have hmul : 2 * k + 2 ≤ (k + 1) * 2 ^ k := by
      calc 2 * k + 2 = (k + 1) * 2 := by ring
        _ ≤ (k + 1) * 2 ^ k := Nat.mul_le_mul_left (k + 1) hpow
    omega
  intro hsol
  rw [isShiftSolution_iff_shiftPolyZ] at hsol
  rcases hsol with ⟨_, hm_ge, hpoly0⟩
  have hlo : 0 < shiftPolyZ g g ((2 * g + k : ℕ) : ℤ) (k : ℤ) := by
    unfold shiftPolyZ
    have hrhs :
        (∏ r ∈ Finset.range (g + g), (((2 * g + k : ℕ) : ℤ) - (r : ℤ))) =
          (∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) - (i : ℤ))) *
            (∏ j ∈ Finset.range g, ((k : ℤ) + (j : ℤ) + 1)) := by
      rw [Finset.prod_range_add]
      congr 1
      have hrefl := Finset.prod_range_reflect
        (fun j => ((2 * g + k : ℕ) : ℤ) - ((g + j : ℕ) : ℤ)) g
      rw [← hrefl]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj_lt : j < g := Finset.mem_range.mp hj
      have hsub : ((g - 1 - j : ℕ) : ℤ) = (g : ℤ) - 1 - (j : ℤ) := by omega
      push_cast; rw [hsub]; ring
    rw [hrhs]
    have hk_prod_pos : 0 < ∏ j ∈ Finset.range g, ((k : ℤ) + (j : ℤ) + 1) :=
      Finset.prod_pos (fun j _ => by positivity)
    have hlhs_gt :
        (∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) - (i : ℤ))) <
          ∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) + (k : ℤ) - (i : ℤ)) := by
      have hlt_r :
          (∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℝ) - (i : ℝ))) <
            ∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℝ) + (k : ℝ) - (i : ℝ)) := by
        refine prod_range_lt_prod_range_of_pos (by omega) ?_ ?_
        · intro i hi
          have hi_lt : (i : ℝ) < (g : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
          push_cast; linarith
        · intro i _
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          linarith
      exact_mod_cast hlt_r
    nlinarith
  have hhi : shiftPolyZ g g (((2 * g + k : ℕ) : ℤ) + 1) (k : ℤ) < 0 := by
    unfold shiftPolyZ
    have hrange : Finset.range g = Finset.range ((g - 1) + 1) :=
      congrArg Finset.range (by omega)
    have hk_split :
        (∏ j ∈ Finset.range g, ((k : ℤ) + (j : ℤ) + 1)) =
          ((k : ℤ) + 1) * ∏ j ∈ Finset.range (g - 1), ((k : ℤ) + (j : ℤ) + 2) := by
      rw [hrange, Finset.prod_range_succ', mul_comm]
      refine congrArg₂ (· * ·) (by push_cast; ring) ?_
      exact Finset.prod_congr rfl (fun j _ => by push_cast; ring)
    have hrhs_split :
        (∏ r ∈ Finset.range (g + g), (((2 * g + k : ℕ) : ℤ) + 1 - (r : ℤ))) =
          (∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) + 1 - (i : ℤ))) *
            (((g : ℤ) + (k : ℤ) + 1) *
              ∏ j ∈ Finset.range (g - 1), ((k : ℤ) + (j : ℤ) + 2)) := by
      rw [Finset.prod_range_add]
      refine congrArg₂ (· * ·) rfl ?_
      rw [hrange, Finset.prod_range_succ', mul_comm]
      refine congrArg₂ (· * ·) (by push_cast; ring) ?_
      have hrefl := Finset.prod_range_reflect
        (fun j => ((2 * g + k : ℕ) : ℤ) + 1 - ((g + (j + 1) : ℕ) : ℤ)) (g - 1)
      rw [← hrefl]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj_lt : j < g - 1 := Finset.mem_range.mp hj
      have hsub : ((g - 1 - 1 - j : ℕ) : ℤ) = (g : ℤ) - 2 - (j : ℤ) := by omega
      push_cast; rw [hsub]; ring
    rw [hk_split, hrhs_split]
    set P_common := ∏ j ∈ Finset.range (g - 1), ((k : ℤ) + (j : ℤ) + 2)
    have hP_pos : 0 < P_common := Finset.prod_pos (fun j _ => by positivity)
    have htelescope :
        (∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) + (k : ℤ) + 1 - (i : ℤ))) *
            (∏ j ∈ Finset.range k, ((g : ℤ) + (k : ℤ) + 2 + (j : ℤ))) =
          (∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) + 1 - (i : ℤ))) *
            (∏ j ∈ Finset.range k, (2 * (g : ℤ) + (k : ℤ) + 2 + (j : ℤ))) := by
      have hl :
          (∏ t ∈ Finset.range (g + k), (2 * (g : ℤ) + 2 * (k : ℤ) + 1 - (t : ℤ))) =
            (∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) + (k : ℤ) + 1 - (i : ℤ))) *
              (∏ j ∈ Finset.range k, ((g : ℤ) + (k : ℤ) + 2 + (j : ℤ))) := by
        rw [Finset.prod_range_add]
        congr 1
        · refine Finset.prod_congr rfl (fun i _ => by push_cast; ring)
        · have hrefl := Finset.prod_range_reflect
            (fun j => 2 * (g : ℤ) + 2 * (k : ℤ) + 1 - ((g + j : ℕ) : ℤ)) k
          rw [← hrefl]
          refine Finset.prod_congr rfl (fun j hj => ?_)
          have hj_lt : j < k := Finset.mem_range.mp hj
          have hsub : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - (j : ℤ) := by omega
          push_cast; rw [hsub]; ring
      have hr :
          (∏ t ∈ Finset.range (k + g), (2 * (g : ℤ) + 2 * (k : ℤ) + 1 - (t : ℤ))) =
            (∏ j ∈ Finset.range k, (2 * (g : ℤ) + (k : ℤ) + 2 + (j : ℤ))) *
              (∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) + 1 - (i : ℤ))) := by
        rw [Finset.prod_range_add]
        congr 1
        · have hrefl := Finset.prod_range_reflect
            (fun j => 2 * (g : ℤ) + 2 * (k : ℤ) + 1 - (j : ℤ)) k
          rw [← hrefl]
          refine Finset.prod_congr rfl (fun j hj => ?_)
          have hj_lt : j < k := Finset.mem_range.mp hj
          have hsub : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - (j : ℤ) := by omega
          rw [hsub]; ring
        · refine Finset.prod_congr rfl (fun i _ => by push_cast; ring)
      rw [show g + k = k + g by omega] at hl
      linarith
    have hpow2 :
        (∏ j ∈ Finset.range k, (2 * (g : ℤ) + (k : ℤ) + 2 + (j : ℤ))) <
          (2 : ℤ) ^ k * ∏ j ∈ Finset.range k, ((g : ℤ) + (k : ℤ) + 2 + (j : ℤ)) := by
      have h2prod :
          (2 : ℤ) ^ k * (∏ j ∈ Finset.range k, ((g : ℤ) + (k : ℤ) + 2 + (j : ℤ))) =
            ∏ j ∈ Finset.range k, (2 * ((g : ℤ) + (k : ℤ) + 2 + (j : ℤ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [h2prod]
      have hlt_r :
          (∏ j ∈ Finset.range k, (2 * (g : ℝ) + (k : ℝ) + 2 + (j : ℝ))) <
            ∏ j ∈ Finset.range k, (2 * ((g : ℝ) + (k : ℝ) + 2 + (j : ℝ))) :=
        prod_range_lt_prod_range_of_pos hk (fun _ _ => by positivity) (fun _ _ => by linarith)
      exact_mod_cast hlt_r
    have hg_ineq : ((k : ℤ) + 1) * (2 : ℤ) ^ k ≤ (g : ℤ) + (k : ℤ) + 1 := by
      have hnat : (k + 1) * 2 ^ k ≤ g + k := by omega
      have hcast : (((k + 1) * 2 ^ k : ℕ) : ℤ) ≤ ((g + k : ℕ) : ℤ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    set A₁ := ∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) + (k : ℤ) + 1 - (i : ℤ))
    set A₂ := ∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) + 1 - (i : ℤ))
    set B₁ := ∏ j ∈ Finset.range k, ((g : ℤ) + (k : ℤ) + 2 + (j : ℤ))
    set B₂ := ∏ j ∈ Finset.range k, (2 * (g : ℤ) + (k : ℤ) + 2 + (j : ℤ))
    have hA1_eq :
        (∏ i ∈ Finset.range g, (((2 * g + k : ℕ) : ℤ) + 1 + (k : ℤ) - (i : ℤ))) = A₁ := by
      dsimp [A₁]
      refine Finset.prod_congr rfl (fun i _ => by ring)
    rw [hA1_eq]
    have hA₂_pos : 0 < A₂ := by
      refine Finset.prod_pos (fun i hi => ?_)
      have hi_lt : (i : ℤ) < (g : ℤ) := by exact_mod_cast Finset.mem_range.mp hi
      push_cast; omega
    have hB₁_pos : 0 < B₁ := Finset.prod_pos (fun _ _ => by positivity)
    have hstep : ((k : ℤ) + 1) * A₁ * B₁ < ((g : ℤ) + (k : ℤ) + 1) * A₂ * B₁ := by
      calc
        ((k : ℤ) + 1) * A₁ * B₁ = ((k : ℤ) + 1) * (A₁ * B₁) := by ring
        _ = ((k : ℤ) + 1) * (A₂ * B₂) := by rw [htelescope]
        _ = A₂ * (((k : ℤ) + 1) * B₂) := by ring
        _ < A₂ * (((k : ℤ) + 1) * ((2 : ℤ) ^ k * B₁)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpow2 (by positivity)) hA₂_pos
        _ = A₂ * ((((k : ℤ) + 1) * (2 : ℤ) ^ k) * B₁) := by ring
        _ ≤ A₂ * (((g : ℤ) + (k : ℤ) + 1) * B₁) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hg_ineq (le_of_lt hB₁_pos)) (le_of_lt hA₂_pos)
        _ = ((g : ℤ) + (k : ℤ) + 1) * A₂ * B₁ := by ring
    have hstep2 : ((k : ℤ) + 1) * A₁ < ((g : ℤ) + (k : ℤ) + 1) * A₂ :=
      lt_of_mul_lt_mul_right hstep (le_of_lt hB₁_pos)
    nlinarith
  have hm₀_ge : ((g + g : ℕ) : ℤ) - 1 ≤ ((2 * g + k : ℕ) : ℤ) := by omega
  have hm_z : ((g + g : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge
  exact shiftPolyZ_ne_zero_of_bracket (by omega) (by exact_mod_cast hk) hm₀_ge hlo hhi hm_z hpoly0

/-- All-`g ≥ 2` exclusion of admissible diagonal shift solutions in column `k = 1`
(`¬ IsShiftSolution g g m 1`, requiring `m ≥ 2g` as a point on `C_{g,g}`; `g_cut(1) = 3` + `g = 2`). -/
theorem diagonal_col1_empty_all_g {g m : ℕ} (hg : 2 ≤ g) :
    ¬ IsShiftSolution g g m 1 := by
  rcases le_or_gt g 10 with hle | hgt
  · exact diagonal_shift_empty_2_to_10 hg hle
  · exact diagonal_col_empty_of_degree_jump le_rfl (by norm_num; omega)

/-- All-`g ≥ 2` exclusion of admissible diagonal shift solutions in column `k = 2`
(`¬ IsShiftSolution g g m 2`, requiring `m ≥ 2g` as a point on `C_{g,g}`; `g_cut(2) = 10` + `2..10`). -/
theorem diagonal_col2_empty_all_g {g m : ℕ} (hg : 2 ≤ g) :
    ¬ IsShiftSolution g g m 2 := by
  rcases le_or_gt g 10 with hle | hgt
  · exact diagonal_shift_empty_2_to_10 hg hle
  · exact diagonal_col_empty_of_degree_jump (by omega) (by norm_num; omega)

end SingmasterMultiplicity

