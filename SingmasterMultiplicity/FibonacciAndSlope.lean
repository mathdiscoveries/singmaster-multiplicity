/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Order.IntermediateValue
public import SingmasterMultiplicity.Defs

import Mathlib.Tactic

/-!
# Binomial Multiplicity `N(t)`, Infinite `(1, 1)` Family, & Asymptotic Slope Classification

Formalizes the unconditional foundations of Singmaster's Conjecture and fixed-shift
asymptotic slope classification:

1. **Singmaster Binomial Multiplicity `binomMult` (`N(t)`):**
   - Unrestricted set `binomSolutions t := { (n, k) : ℕ × ℕ | 1 ≤ k ∧ k ≤ n - 1 ∧ C(n, k) = t }`
     and `binomMult t := (binomSolutions t).ncard`;
   - Unconditional finiteness `binomSolutions_finite` for all `t : ℕ` via `n ≤ C(n, k) = t`,
     exact computable `Finset` reduction `binomMult_eq_card_finset`, strict row/column
     monotonicity on the left half `1 ≤ k ≤ n / 2`, and pure-kernel proof of
     `binomMult 3003 = 8` (zero `native_decide`).
2. **Lind–Singmaster–Tovey `(1, 1)` Infinite Family (`shift_1_1_iff_pell`, `shift_1_1_infinite`):**
   - Fixed-shift collision `IsShiftSolution d e m k`, exact polynomial curve equivalence
     `isShiftSolution_iff_shiftPolyZ`, and Pell hyperbola equivalence `shift_1_1_iff_pell`:
     `IsShiftSolution 1 1 m k ↔ 1 ≤ k ∧ 2 ≤ m ∧ 5 * (2*m - k - 2)^2 - (5*k + 4)^2 = 4`;
   - Explicit Fibonacci-Pell sequence `(pellM j, pellK j)` (`j ≥ 1`), Cassini/d'Ocagne
     identities, strict monotonicity `pellK j < pellK (j + 1)`, infinitude of `(1, 1)` solutions,
     and `6 ≤ binomMult (Nat.choose (pellM j + pellK j) (pellK j))` for all `j ≥ 1` (hence `j ≥ 2`).
3. **Asymptotic Slope Algebraic Degree Classification (`slope_no_rational_root`, `slope_quadratic_iff_eq`):**
   - Existence and uniqueness of the real root `θ_{d,e} > 1` of `t^{d+e} = (t + 1)^d` for all
     `d ≥ 1, e ≥ 1`;
   - Complete absence of rational roots across all `ℚ` (`slope_no_rational_root_all`,
     `slope_no_rational_root`, `slopeRoot_irrational`);
   - Exact Gauss-Lemma / integrally-closed minimal polynomial classification: `θ_{d,e}` satisfies
     a monic integer quadratic (equivalently `[ℚ(θ_{d,e}) : ℚ] ≤ 2`) if and only if `d = e`,
     in which case `θ_{g,g} = (1 + √5) / 2`.
-/

@[expose] public section

namespace SingmasterMultiplicity

open Polynomial

/-! ## 1. Singmaster Binomial Multiplicity `N(t)` and Strict Monotonicity -/

/-- Equivalent boundary phrasing `1 ≤ k ∧ k ≤ n - 1 ↔ 1 ≤ k ∧ k + 1 ≤ n`. -/
lemma interior_range_iff {n k : ℕ} :
    (1 ≤ k ∧ k ≤ n - 1) ↔ (1 ≤ k ∧ k + 1 ≤ n) := by
  omega

/-- Every interior binomial coefficient `Nat.choose n k` (`1 ≤ k`, `k + 1 ≤ n`) is at least `n`. -/
theorem le_choose_of_interior {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    n ≤ Nat.choose n k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rcases k with _ | k'
    · omega
    · rcases eq_or_lt_of_le hk1 with h1 | hk2
      · have hk0 : k' = 0 := by omega
        subst hk0
        simp
      · rcases eq_or_lt_of_le hkn with hkeq | hklt
        · have hkm : k' + 1 = m := by omega
          rw [hkm, Nat.choose_succ_self_right]
        · rw [Nat.choose_succ_succ']
          have h1 : m ≤ Nat.choose m (k' + 1) := ih (by omega) (by omega)
          have h2 : m ≤ Nat.choose m k' := ih (by omega) (by omega)
          omega

/-- Coordinate bounds for any `(n, k) ∈ binomSolutions t`: `2 ≤ n ≤ t`, `1 ≤ k`, `k + 1 ≤ n`. -/
theorem mem_binomSolutions_bounds {t n k : ℕ} (h : (n, k) ∈ binomSolutions t) :
    2 ≤ t ∧ 2 ≤ n ∧ n ≤ t ∧ 1 ≤ k ∧ k + 1 ≤ n := by
  rcases h with ⟨hk1, hkn1, hch⟩
  have hkn : k + 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnt : n ≤ t := hch ▸ le_choose_of_interior hk1 hkn
  exact ⟨by omega, hn2, hnt, hk1, hkn⟩

/-- Computable `Finset` of all interior binomial representations of `t`. -/
def binomRepFinset (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 t ×ˢ Finset.Icc 1 (t - 1)).filter
    (fun p => p.2 ≤ p.1 - 1 ∧ Nat.choose p.1 p.2 = t)

/-- `binomRepFinset t` coerces to the unrestricted solution set `binomSolutions t`. -/
theorem coe_binomRepFinset (t : ℕ) :
    (↑(binomRepFinset t) : Set (ℕ × ℕ)) = binomSolutions t := by
  ext ⟨n, k⟩
  simp only [Finset.mem_coe, binomRepFinset, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, binomSolutions, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hk1, _⟩, hk, hch⟩
    exact ⟨hk1, hk, hch⟩
  · intro h
    obtain ⟨_, hn2, hnt, hk1, hkn⟩ := mem_binomSolutions_bounds h
    exact ⟨⟨⟨hn2, hnt⟩, ⟨hk1, by omega⟩⟩, h.2.1, h.2.2⟩

/-- `binomSolutions t` is unconditionally finite for every `t : ℕ`. -/
theorem binomSolutions_finite (t : ℕ) : (binomSolutions t).Finite := by
  rw [← coe_binomRepFinset]
  exact Finset.finite_toSet _

/-- `binomMult t` equals the cardinality of `binomRepFinset t`. -/
theorem binomMult_eq_card_finset (t : ℕ) :
    binomMult t = (binomRepFinset t).card := by
  rw [binomMult, ← coe_binomRepFinset, Set.ncard_coe_finset]

@[simp]
theorem binomMult_zero : binomMult 0 = 0 := by
  rw [binomMult_eq_card_finset]
  decide

@[simp]
theorem binomMult_one : binomMult 1 = 0 := by
  rw [binomMult_eq_card_finset]
  decide

/-- Every `t ≥ 2` has at least the two edge representations `(t, 1)` and `(t, t - 1)` when `t ≥ 3`,
and `binomMult 2 = 1` (`C(2, 1) = 2`), while `binomMult t ≥ 2` for `t ≥ 3`. -/
theorem binomMult_two : binomMult 2 = 1 := by
  rw [binomMult_eq_card_finset]
  decide

theorem two_le_binomMult {t : ℕ} (ht : 3 ≤ t) : 2 ≤ binomMult t := by
  have hsub : ({(t, 1), (t, t - 1)} : Set (ℕ × ℕ)) ⊆ binomSolutions t := by
    intro p hp
    rcases hp with rfl | hp
    · refine ⟨le_rfl, by omega, Nat.choose_one_right t⟩
    · simp only [Set.mem_singleton_iff] at hp
      subst hp
      refine ⟨by omega, by omega, ?_⟩
      have hsymm := Nat.choose_symm (hk := show 1 ≤ t by omega)
      simpa using hsymm
  have hne : (t, 1) ≠ (t, t - 1) := by
    intro h
    have : 1 = t - 1 := Prod.mk.inj h |>.2
    omega
  have hcard : ({(t, 1), (t, t - 1)} : Set (ℕ × ℕ)).ncard = 2 := Set.ncard_pair hne
  rw [binomMult, ← hcard]
  exact Set.ncard_le_ncard hsub (binomSolutions_finite t)

/-- Adjacent left-half strict step in row `n`: for `2 * (k + 1) ≤ n`, `C(n, k) < C(n, k + 1)`. -/
lemma choose_lt_succ_of_two_mul_le {n k : ℕ} (hn : 2 * (k + 1) ≤ n) :
    Nat.choose n k < Nat.choose n (k + 1) := by
  have hrec := Nat.choose_succ_right_eq n k
  have hpos : 0 < Nat.choose n k := Nat.choose_pos (by omega)
  have hlt : Nat.choose n k * (k + 1) < Nat.choose n k * (n - k) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [← hrec] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Strict row monotonicity on the left half of Pascal's triangle:
if `k₁ < k₂` and `2 * k₂ ≤ n`, then `Nat.choose n k₁ < Nat.choose n k₂`. -/
theorem choose_strictMono_row_left {n k₁ k₂ : ℕ} (hk : k₁ < k₂) (hn : 2 * k₂ ≤ n) :
    Nat.choose n k₁ < Nat.choose n k₂ := by
  induction hk with
  | refl => exact choose_lt_succ_of_two_mul_le (by omega)
  | @step m hkm ih =>
    exact lt_trans (ih (by omega)) (choose_lt_succ_of_two_mul_le hn)

/-- Strict column monotonicity for fixed `k ≥ 1`: if `k ≤ n₁ < n₂`, `C(n₁, k) < C(n₂, k)`. -/
theorem choose_strictMono_col {k n₁ n₂ : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n₁) (hn : n₁ < n₂) :
    Nat.choose n₁ k < Nat.choose n₂ k := by
  induction hn with
  | refl =>
    rcases k with _ | k'
    · omega
    · rw [Nat.choose_succ_succ']
      have hpos : 0 < Nat.choose n₁ k' := Nat.choose_pos (by omega)
      omega
  | @step m hnm ih =>
    rcases k with _ | k'
    · omega
    · have hlt1 : Nat.choose n₁ (k' + 1) < Nat.choose m (k' + 1) := ih
      have hkm : k' ≤ m := by
        have hle : n₁ ≤ m := le_of_lt hnm
        omega
      rw [Nat.choose_succ_succ' m k']
      have hpos : 0 < Nat.choose m k' := Nat.choose_pos hkm
      omega

/-- Weak column monotonicity for `n₁ ≤ n₂`. -/
theorem choose_mono_col {k n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    Nat.choose n₁ k ≤ Nat.choose n₂ k :=
  Nat.choose_le_choose k h

/-- Central binomial coefficients `k ↦ C(2k, k)` are strictly increasing. -/
theorem centralBinom_strictMono {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    Nat.choose (2 * k₁) k₁ < Nat.choose (2 * k₂) k₂ := by
  refine strictMono_nat_of_lt_succ (f := fun m => Nat.choose (2 * m) m) (fun m => ?_) hk
  rcases m with _ | m'
  · decide
  · have h1 : Nat.choose (2 * (m' + 1)) (m' + 1) < Nat.choose (2 * (m' + 1) + 1) (m' + 1) :=
      choose_strictMono_col (by omega) (by omega) (by omega)
    have h2 : Nat.choose (2 * (m' + 1) + 1) (m' + 1) ≤ Nat.choose (2 * (m' + 2)) (m' + 2) := by
      have h3 : 2 * (m' + 2) = (2 * (m' + 1) + 1) + 1 := by omega
      rw [h3, Nat.choose_succ_succ' (2 * (m' + 1) + 1) (m' + 1)]
      omega
    exact lt_of_lt_of_le h1 h2

/-- Every left-half entry `2 * k ≤ n` satisfies `C(2k, k) ≤ C(n, k)`. -/
theorem centralBinom_le_choose_of_two_mul_le {n k : ℕ} (hn : 2 * k ≤ n) :
    Nat.choose (2 * k) k ≤ Nat.choose n k :=
  Nat.choose_le_choose k hn

/-! ### Exact Classification of `3003` (`binomMult 3003 = 8`) -/

/-- All left-half solutions `1 ≤ k`, `2 * k ≤ n`, `Nat.choose n k = 3003` are `(3003, 1)`,
`(78, 2)`, `(15, 5)`, and `(14, 6)`. -/
theorem left_solutions_3003 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hch : Nat.choose n k = 3003) :
    (n, k) = (3003, 1) ∨ (n, k) = (78, 2) ∨ (n, k) = (15, 5) ∨ (n, k) = (14, 6) := by
  have hk6 : k ≤ 6 := by
    by_contra hgt6
    have hk7 : 7 ≤ k := by omega
    have h14 : Nat.choose 14 7 ≤ Nat.choose (2 * k) k := by
      rcases eq_or_lt_of_le hk7 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (centralBinom_strictMono hlt)
    have hle : Nat.choose (2 * k) k ≤ Nat.choose n k := centralBinom_le_choose_of_two_mul_le hkn
    have hc14 : Nat.choose 14 7 = 3432 := by decide
    omega
  interval_cases k
  · simp only [Nat.choose_one_right] at hch
    exact Or.inl (Prod.ext hch rfl)
  · have hc78 : Nat.choose 78 2 = 3003 := by decide
    rcases lt_trichotomy n 78 with hlt | rfl | hgt
    · have := choose_strictMono_col (k := 2) (by omega) (by omega) hlt
      omega
    · exact Or.inr (Or.inl rfl)
    · have := choose_strictMono_col (k := 2) (by omega) (by omega) hgt
      omega
  · have hc27 : Nat.choose 27 3 = 2925 := by decide
    have hc28 : Nat.choose 28 3 = 3276 := by decide
    rcases le_or_gt n 27 with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := choose_strictMono_col (k := 3) (by omega) (by omega) hlt
        omega
    · have h28 : 28 ≤ n := hgt
      rcases eq_or_lt_of_le h28 with rfl | hlt
      · omega
      · have := choose_strictMono_col (k := 3) (by omega) (by omega) hlt
        omega
  · have hc17 : Nat.choose 17 4 = 2380 := by decide
    have hc18 : Nat.choose 18 4 = 3060 := by decide
    rcases le_or_gt n 17 with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := choose_strictMono_col (k := 4) (by omega) (by omega) hlt
        omega
    · have h18 : 18 ≤ n := hgt
      rcases eq_or_lt_of_le h18 with rfl | hlt
      · omega
      · have := choose_strictMono_col (k := 4) (by omega) (by omega) hlt
        omega
  · have hc15 : Nat.choose 15 5 = 3003 := by decide
    rcases lt_trichotomy n 15 with hlt | rfl | hgt
    · have := choose_strictMono_col (k := 5) (by omega) (by omega) hlt
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have := choose_strictMono_col (k := 5) (by omega) (by omega) hgt
      omega
  · have hc14 : Nat.choose 14 6 = 3003 := by decide
    rcases lt_trichotomy n 14 with hlt | rfl | hgt
    · have := choose_strictMono_col (k := 6) (by omega) (by omega) hlt
      omega
    · exact Or.inr (Or.inr (Or.inr rfl))
    · have := choose_strictMono_col (k := 6) (by omega) (by omega) hgt
      omega

/-- Exact 8-element `Finset` of all interior binomial representations of `3003`. -/
def solutions3003Finset : Finset (ℕ × ℕ) :=
  {(3003, 1), (3003, 3002), (78, 2), (78, 76), (15, 5), (15, 10), (14, 6), (14, 8)}

/-- `binomSolutions 3003` consists of exactly the 8 known pairs. -/
theorem binomSolutions_3003_eq :
    binomSolutions 3003 = (↑solutions3003Finset : Set (ℕ × ℕ)) := by
  ext p
  rcases p with ⟨n, k⟩
  constructor
  · intro h
    rcases h with ⟨hk1, hkn1, hch⟩
    have hkn : k + 1 ≤ n := by omega
    rcases le_or_gt (2 * k) n with hleft | hright
    · have h4 := left_solutions_3003 hk1 hleft hch
      simp only [solutions3003Finset, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases h4 with h1 | h2 | h3 | h4
      · simp [h1]
      · simp [h2]
      · simp [h3]
      · simp [h4]
    · have hk'1 : 1 ≤ n - k := by omega
      have hk'left : 2 * (n - k) ≤ n := by omega
      have hch' : Nat.choose n (n - k) = 3003 := by
        rw [Nat.choose_symm (by omega)]
        exact hch
      have h4 := left_solutions_3003 hk'1 hk'left hch'
      simp only [solutions3003Finset, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases h4 with h1 | h2 | h3 | h4
      · have hn : n = 3003 := Prod.mk.inj h1 |>.1
        have hnk : n - k = 1 := Prod.mk.inj h1 |>.2
        have hk : k = 3002 := by omega
        simp [hn, hk]
      · have hn : n = 78 := Prod.mk.inj h2 |>.1
        have hnk : n - k = 2 := Prod.mk.inj h2 |>.2
        have hk : k = 76 := by omega
        simp [hn, hk]
      · have hn : n = 15 := Prod.mk.inj h3 |>.1
        have hnk : n - k = 5 := Prod.mk.inj h3 |>.2
        have hk : k = 10 := by omega
        simp [hn, hk]
      · have hn : n = 14 := Prod.mk.inj h4 |>.1
        have hnk : n - k = 6 := Prod.mk.inj h4 |>.2
        have hk : k = 8 := by omega
        simp [hn, hk]
  · intro h
    simp only [solutions3003Finset, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, by omega, Nat.choose_one_right 3003⟩
    · refine ⟨by omega, by omega, ?_⟩
      simp
    · exact ⟨by omega, by omega, by decide⟩
    · refine ⟨by omega, by omega, ?_⟩
      have hsymm := Nat.choose_symm (n := 78) (k := 2) (by omega)
      have hc78 : Nat.choose 78 2 = 3003 := by decide
      simpa [hc78] using hsymm
    · exact ⟨by omega, by omega, by decide⟩
    · exact ⟨by omega, by omega, by decide⟩
    · exact ⟨by omega, by omega, by decide⟩
    · exact ⟨by omega, by omega, by decide⟩

/-- `3003` has Singmaster multiplicity `8`, proved unconditionally in the kernel. -/
theorem binomMult_3003 : binomMult 3003 = 8 := by
  rw [binomMult, binomSolutions_3003_eq, Set.ncard_coe_finset]
  decide

/-! ## 2. Fixed-Shift Collisions & Lind–Singmaster–Tovey `(1, 1)` Infinite Family -/

/-- Falling-factorial splitting `(n)! = (∏_{i < s} (n - i)) * (n - s)!` for `s ≤ n`. -/
lemma factorial_eq_prod_range_mul (n s : ℕ) (hs : s ≤ n) :
    (n.factorial : ℤ) =
      (∏ i ∈ Finset.range s, ((n : ℤ) - (i : ℤ))) * ((n - s).factorial : ℤ) := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    rcases n with _ | m
    · omega
    · rw [Finset.prod_range_succ']
      simp only [Nat.cast_succ, Nat.succ_sub_succ_eq_sub]
      have hrec : ((m + 1).factorial : ℤ) = ((m : ℤ) + 1) * (m.factorial : ℤ) := by
        push_cast [Nat.factorial_succ]
        ring
      rw [hrec, ih m (by omega)]
      have hprod :
          (∏ k ∈ Finset.range s, ((m : ℤ) + 1 - ((k : ℤ) + 1))) =
            ∏ k ∈ Finset.range s, ((m : ℤ) - (k : ℤ)) := by
        refine Finset.prod_congr rfl ?_
        intro k _
        ring
      rw [hprod]
      ring

/-- Rising-factorial splitting `(k + e)! = (∏_{j < e} (k + j + 1)) * k!`. -/
lemma factorial_add_eq_prod_range_mul (k e : ℕ) :
    ((k + e).factorial : ℤ) =
      (∏ j ∈ Finset.range e, ((k : ℤ) + (j : ℤ) + 1)) * (k.factorial : ℤ) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.add_succ, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    push_cast
    ring

/-- Lemma 1.1(1): `IsShiftSolution d e m k` holds iff `1 ≤ k`, `d + e ≤ m`, and
`shiftPolyZ d e m k = 0`. -/
theorem isShiftSolution_iff_shiftPolyZ (d e m k : ℕ) :
    IsShiftSolution d e m k ↔ 1 ≤ k ∧ d + e ≤ m ∧ shiftPolyZ d e (m : ℤ) (k : ℤ) = 0 := by
  unfold IsShiftSolution shiftPolyZ
  constructor
  · rintro ⟨hk, hm, hch⟩
    refine ⟨hk, hm, ?_⟩
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
    have hsub1 : m + k - k = m := Nat.add_sub_cancel_right m k
    rw [hsub1] at h1
    have hle2 : k + e ≤ m + k - d := by omega
    have h2 := Nat.choose_mul_factorial_mul_factorial hle2
    have hsub2 : m + k - d - (k + e) = m - (d + e) := by omega
    rw [hsub2] at h2
    have h1z : (Nat.choose (m + k) k : ℤ) * (k.factorial : ℤ) * (m.factorial : ℤ) =
        ((m + k).factorial : ℤ) := by exact_mod_cast h1
    have h2z : (Nat.choose (m + k - d) (k + e) : ℤ) * ((k + e).factorial : ℤ) *
        ((m - (d + e)).factorial : ℤ) = ((m + k - d).factorial : ℤ) := by exact_mod_cast h2
    have hf1 := factorial_eq_prod_range_mul (m + k) d (by omega)
    have hf2 := factorial_add_eq_prod_range_mul k e
    have hf3 := factorial_eq_prod_range_mul m (d + e) hm
    push_cast at hf1
    have hchz : (Nat.choose (m + k) k : ℤ) = (Nat.choose (m + k - d) (k + e) : ℤ) := by
      exact_mod_cast hch
    have hpos1 : ((m + k - d).factorial : ℤ) ≠ 0 := by positivity
    have hpos2 : (k.factorial : ℤ) ≠ 0 := by positivity
    have hpos3 : ((m - (d + e)).factorial : ℤ) ≠ 0 := by positivity
    -- Multiply h1z by (k+e)! * (m - (d+e))! and use h2z, hf1, hf2, hf3
    have key :
        ((∏ i ∈ Finset.range d, ((m : ℤ) + (k : ℤ) - (i : ℤ))) *
            (∏ j ∈ Finset.range e, ((k : ℤ) + (j : ℤ) + 1)) -
          (∏ r ∈ Finset.range (d + e), ((m : ℤ) - (r : ℤ)))) *
          ((m + k - d).factorial : ℤ) * (k.factorial : ℤ) * ((m - (d + e)).factorial : ℤ) = 0 := by
      calc
        ((∏ i ∈ Finset.range d, ((m : ℤ) + (k : ℤ) - (i : ℤ))) *
              (∏ j ∈ Finset.range e, ((k : ℤ) + (j : ℤ) + 1)) -
            (∏ r ∈ Finset.range (d + e), ((m : ℤ) - (r : ℤ)))) *
            ((m + k - d).factorial : ℤ) * (k.factorial : ℤ) *
            ((m - (d + e)).factorial : ℤ)
          = ((∏ i ∈ Finset.range d, ((m : ℤ) + (k : ℤ) - (i : ℤ))) *
                ((m + k - d).factorial : ℤ)) *
              ((∏ j ∈ Finset.range e, ((k : ℤ) + (j : ℤ) + 1)) * (k.factorial : ℤ)) *
              ((m - (d + e)).factorial : ℤ) -
            ((m + k - d).factorial : ℤ) * (k.factorial : ℤ) *
              ((∏ r ∈ Finset.range (d + e), ((m : ℤ) - (r : ℤ))) *
                ((m - (d + e)).factorial : ℤ)) := by ring
        _ = ((m + k).factorial : ℤ) * ((k + e).factorial : ℤ) * ((m - (d + e)).factorial : ℤ) -
              ((m + k - d).factorial : ℤ) * (k.factorial : ℤ) * (m.factorial : ℤ) := by
              rw [← hf1, ← hf2, ← hf3]
        _ = ((Nat.choose (m + k) k : ℤ) * (k.factorial : ℤ) * (m.factorial : ℤ)) *
              ((k + e).factorial : ℤ) * ((m - (d + e)).factorial : ℤ) -
            ((Nat.choose (m + k - d) (k + e) : ℤ) * ((k + e).factorial : ℤ) *
              ((m - (d + e)).factorial : ℤ)) * (k.factorial : ℤ) * (m.factorial : ℤ) := by
              rw [h1z, h2z]
        _ = 0 := by rw [hchz]; ring
    have k1 := mul_eq_zero.mp key
    rcases k1 with k1 | hfalse
    · rcases mul_eq_zero.mp k1 with k2 | hfalse
      · rcases mul_eq_zero.mp k2 with hzero | hfalse
        · exact hzero
        · exact absurd hfalse hpos1
      · exact absurd hfalse hpos2
    · exact absurd hfalse hpos3
  · rintro ⟨hk, hm, hpoly⟩
    refine ⟨hk, hm, ?_⟩
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel_right m k] at h1
    have hle2 : k + e ≤ m + k - d := by omega
    have h2 := Nat.choose_mul_factorial_mul_factorial hle2
    have hsub2 : m + k - d - (k + e) = m - (d + e) := by omega
    rw [hsub2] at h2
    have h1z : (Nat.choose (m + k) k : ℤ) * (k.factorial : ℤ) * (m.factorial : ℤ) =
        ((m + k).factorial : ℤ) := by exact_mod_cast h1
    have h2z : (Nat.choose (m + k - d) (k + e) : ℤ) * ((k + e).factorial : ℤ) *
        ((m - (d + e)).factorial : ℤ) = ((m + k - d).factorial : ℤ) := by exact_mod_cast h2
    have hf1 := factorial_eq_prod_range_mul (m + k) d (by omega)
    have hf2 := factorial_add_eq_prod_range_mul k e
    have hf3 := factorial_eq_prod_range_mul m (d + e) hm
    push_cast at hf1
    have heq_prod :
        (∏ i ∈ Finset.range d, ((m : ℤ) + (k : ℤ) - (i : ℤ))) *
          (∏ j ∈ Finset.range e, ((k : ℤ) + (j : ℤ) + 1)) =
        ∏ r ∈ Finset.range (d + e), ((m : ℤ) - (r : ℤ)) := sub_eq_zero.mp hpoly
    have hmul :
        ((Nat.choose (m + k) k : ℤ) - (Nat.choose (m + k - d) (k + e) : ℤ)) *
          ((k.factorial : ℤ) * (m.factorial : ℤ) *
            ((k + e).factorial : ℤ) * ((m - (d + e)).factorial : ℤ)) = 0 := by
      calc
        ((Nat.choose (m + k) k : ℤ) - (Nat.choose (m + k - d) (k + e) : ℤ)) *
            ((k.factorial : ℤ) * (m.factorial : ℤ) *
              ((k + e).factorial : ℤ) * ((m - (d + e)).factorial : ℤ))
          = ((Nat.choose (m + k) k : ℤ) * (k.factorial : ℤ) * (m.factorial : ℤ)) *
              ((k + e).factorial : ℤ) * ((m - (d + e)).factorial : ℤ) -
            ((Nat.choose (m + k - d) (k + e) : ℤ) * ((k + e).factorial : ℤ) *
              ((m - (d + e)).factorial : ℤ)) * (k.factorial : ℤ) * (m.factorial : ℤ) := by ring
        _ = ((m + k).factorial : ℤ) * ((k + e).factorial : ℤ) * ((m - (d + e)).factorial : ℤ) -
              ((m + k - d).factorial : ℤ) * (k.factorial : ℤ) * (m.factorial : ℤ) := by
              rw [h1z, h2z]
        _ = ((∏ i ∈ Finset.range d, ((m : ℤ) + (k : ℤ) - (i : ℤ))) *
                (∏ j ∈ Finset.range e, ((k : ℤ) + (j : ℤ) + 1)) -
              (∏ r ∈ Finset.range (d + e), ((m : ℤ) - (r : ℤ)))) *
              ((m + k - d).factorial : ℤ) * (k.factorial : ℤ) *
              ((m - (d + e)).factorial : ℤ) := by
              rw [hf1, hf2, hf3]; ring
        _ = 0 := by rw [heq_prod, sub_self, zero_mul, zero_mul, zero_mul]
    have hpos : (k.factorial : ℤ) * (m.factorial : ℤ) *
        ((k + e).factorial : ℤ) * ((m - (d + e)).factorial : ℤ) ≠ 0 := by positivity
    rcases mul_eq_zero.mp hmul with hsub | hfalse
    · exact_mod_cast sub_eq_zero.mp hsub
    · exact absurd hfalse hpos

/-- Explicit quadratic expansion of `shiftPolyZ 1 1 m k`. -/
theorem shiftPolyZ_one_one (m k : ℤ) :
    shiftPolyZ 1 1 m k = (m + k) * (k + 1) - m * (m - 1) := by
  simp [shiftPolyZ, Finset.prod_range_succ]

/-- Exact Pell hyperbola identity `5*(2m - k - 2)^2 - (5k + 4)^2 - 4 = -20 * P_{1,1}(m, k)`. -/
theorem pell_one_one_identity (m k : ℤ) :
    5 * (2 * m - k - 2) ^ 2 - (5 * k + 4) ^ 2 - 4 = -20 * shiftPolyZ 1 1 m k := by
  rw [shiftPolyZ_one_one]
  ring

/-- Exact Pell hyperbola characterization of `(d, e) = (1, 1)` shift collisions:
`IsShiftSolution 1 1 m k ↔ 1 ≤ k ∧ 2 ≤ m ∧ 5 * (2 * m - k - 2)^2 - (5 * k + 4)^2 = 4`. -/
theorem shift_1_1_iff_pell (m k : ℕ) :
    IsShiftSolution 1 1 m k ↔
      1 ≤ k ∧ 2 ≤ m ∧ 5 * (2 * (m : ℤ) - k - 2) ^ 2 - (5 * (k : ℤ) + 4) ^ 2 = 4 := by
  rw [isShiftSolution_iff_shiftPolyZ]
  have hid := pell_one_one_identity (m : ℤ) (k : ℤ)
  constructor
  · rintro ⟨hk, hm, hp⟩
    exact ⟨hk, hm, by omega⟩
  · rintro ⟨hk, hm, hp⟩
    exact ⟨hk, hm, by omega⟩

/-! ### Explicit Fibonacci–Pell Infinite Solution Family for `(1, 1)` -/

/-- `n_j = m_j + k_j = F_{2j+2} * F_{2j+3}` (`= F_{2j+1} * F_{2j+4} - 1`). -/
def pellN (j : ℕ) : ℕ :=
  pellM j + pellK j

theorem pellN_eq_fib_mul (j : ℕ) :
    pellN j = Nat.fib (2 * j + 2) * Nat.fib (2 * j + 3) := by
  unfold pellN pellM pellK
  have hfib : Nat.fib (2 * j + 2) = Nat.fib (2 * j) + Nat.fib (2 * j + 1) :=
    Nat.fib_add_two
  rw [hfib]
  ring

/-- Cassini's identity for Fibonacci numbers:
`F_{n+2} * F_n - F_{n+1}^2 = (-1)^{n+1}`. -/
theorem fib_cassini (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 =
      (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    push_cast [h1]
    have h2z : (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast h2
    calc
      ((Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ)) * (Nat.fib (m + 1) : ℤ) -
          (Nat.fib (m + 2) : ℤ) ^ 2
        = (Nat.fib (m + 1) : ℤ) ^ 2 +
            (Nat.fib (m + 2) : ℤ) * ((Nat.fib (m + 1) : ℤ) - (Nat.fib (m + 2) : ℤ)) := by ring
      _ = (Nat.fib (m + 1) : ℤ) ^ 2 - (Nat.fib (m + 2) : ℤ) * (Nat.fib m : ℤ) := by
            rw [show (Nat.fib (m + 1) : ℤ) - (Nat.fib (m + 2) : ℤ) = -(Nat.fib m : ℤ) by linarith]
            ring
      _ = -((Nat.fib (m + 2) : ℤ) * (Nat.fib m : ℤ) - (Nat.fib (m + 1) : ℤ) ^ 2) := by ring
      _ = -((-1 : ℤ) ^ (m + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (m + 2) := by rw [pow_succ]; ring

/-- Equivalent Tovey `- 1` formula: `pellK j = F_{2j+1} * F_{2j+2} - 1`. -/
theorem pellK_eq_fib_mul_sub_one (j : ℕ) :
    pellK j = Nat.fib (2 * j + 1) * Nat.fib (2 * j + 2) - 1 := by
  have hcas := fib_cassini (2 * j)
  have hpow : (-1 : ℤ) ^ (2 * j + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hpow] at hcas
  have hf3 : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := Nat.fib_add_two
  have hf3z : (Nat.fib (2 * j + 3) : ℤ) =
      (Nat.fib (2 * j + 1) : ℤ) + (Nat.fib (2 * j + 2) : ℤ) := by exact_mod_cast hf3
  have hf2 : Nat.fib (2 * j + 2) = Nat.fib (2 * j) + Nat.fib (2 * j + 1) := Nat.fib_add_two
  have hf2z : (Nat.fib (2 * j + 2) : ℤ) =
      (Nat.fib (2 * j) : ℤ) + (Nat.fib (2 * j + 1) : ℤ) := by exact_mod_cast hf2
  have h_z : (pellK j : ℤ) + 1 = (Nat.fib (2 * j + 1) : ℤ) * (Nat.fib (2 * j + 2) : ℤ) := by
    unfold pellK
    push_cast
    rw [hf3z, hf2z]
    rw [hf2z] at hcas
    linear_combination hcas
  have hpos : 1 ≤ Nat.fib (2 * j + 1) * Nat.fib (2 * j + 2) := by
    have h1 : 0 < Nat.fib (2 * j + 1) := Nat.fib_pos.mpr (by omega)
    have h2 : 0 < Nat.fib (2 * j + 2) := Nat.fib_pos.mpr (by omega)
    exact Nat.mul_pos h1 h2
  omega

/-- Equivalent Tovey `- 1` formula: `pellN j = F_{2j+1} * F_{2j+4} - 1`. -/
theorem pellN_eq_fib_mul_sub_one (j : ℕ) :
    pellN j = Nat.fib (2 * j + 1) * Nat.fib (2 * j + 4) - 1 := by
  have hcas := fib_cassini (2 * j + 1)
  have hpow : (-1 : ℤ) ^ (2 * j + 2) = 1 := by
    have : 2 * j + 2 = 2 * (j + 1) := by omega
    rw [this, pow_mul]
    norm_num
  have hidx3 : 2 * j + 1 + 2 = 2 * j + 3 := by omega
  have hidx2 : 2 * j + 1 + 1 = 2 * j + 2 := by omega
  rw [hidx2, hidx3, hpow] at hcas
  have hf4 : Nat.fib (2 * j + 4) = Nat.fib (2 * j + 2) + Nat.fib (2 * j + 3) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * j + 2)
  have hf4z : (Nat.fib (2 * j + 4) : ℤ) =
      (Nat.fib (2 * j + 2) : ℤ) + (Nat.fib (2 * j + 3) : ℤ) := by exact_mod_cast hf4
  have hf3 : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := Nat.fib_add_two
  have hf3z : (Nat.fib (2 * j + 3) : ℤ) =
      (Nat.fib (2 * j + 1) : ℤ) + (Nat.fib (2 * j + 2) : ℤ) := by exact_mod_cast hf3
  have h_z : (pellN j : ℤ) + 1 = (Nat.fib (2 * j + 1) : ℤ) * (Nat.fib (2 * j + 4) : ℤ) := by
    rw [pellN_eq_fib_mul]
    push_cast
    rw [hf4z]
    linear_combination -hcas + (Nat.fib (2 * j + 2) : ℤ) * hf3z
  have hpos : 1 ≤ Nat.fib (2 * j + 1) * Nat.fib (2 * j + 4) := by
    have h1 : 0 < Nat.fib (2 * j + 1) := Nat.fib_pos.mpr (by omega)
    have h2 : 0 < Nat.fib (2 * j + 4) := Nat.fib_pos.mpr (by omega)
    exact Nat.mul_pos h1 h2
  omega

/-- At `j = 1`, `(pellM 1, pellK 1, pellN 1) = (10, 5, 15)` (`C(15, 5) = C(14, 6) = 3003`). -/
theorem pell_values_one : (pellM 1, pellK 1, pellN 1) = (10, 5, 15) := by
  decide

/-- At `j = 2`, `(pellM 2, pellK 2, pellN 2) = (65, 39, 104)` (`C(104, 39) = C(103, 40)`). -/
theorem pell_values_two : (pellM 2, pellK 2, pellN 2) = (65, 39, 104) := by
  decide

/-- Lower bounds on `(pellM j, pellK j)` for every `j ≥ 1`:
`5 ≤ pellK j` and `pellK j + 5 ≤ pellM j`. -/
theorem pell_bounds {j : ℕ} (hj : 1 ≤ j) :
    5 ≤ pellK j ∧ pellK j + 5 ≤ pellM j := by
  have hf2 : 1 ≤ Nat.fib (2 * j) := Nat.fib_pos.mpr (by omega)
  have hf5 : 5 ≤ Nat.fib (2 * j + 3) := by
    have hmon := Nat.fib_mono (show 5 ≤ 2 * j + 3 by omega)
    have hc : Nat.fib 5 = 5 := by decide
    omega
  have hsub : Nat.fib (2 * j + 1) = Nat.fib (2 * j - 1) + Nat.fib (2 * j) := by
    have h2j : 2 * j + 1 = (2 * j - 1) + 2 := by omega
    rw [h2j, Nat.fib_add_two]
    have hsub1 : 2 * j - 1 + 1 = 2 * j := by omega
    rw [hsub1]
  have hf1 : 1 ≤ Nat.fib (2 * j - 1) := Nat.fib_pos.mpr (by omega)
  constructor
  · calc
      5 = 1 * 5 := by norm_num
      _ ≤ Nat.fib (2 * j) * Nat.fib (2 * j + 3) := Nat.mul_le_mul hf2 hf5
  · unfold pellK pellM
    rw [hsub, Nat.add_mul, Nat.add_comm]
    have : 5 ≤ Nat.fib (2 * j - 1) * Nat.fib (2 * j + 3) := by
      calc 5 = 1 * 5 := by norm_num
        _ ≤ Nat.fib (2 * j - 1) * Nat.fib (2 * j + 3) := Nat.mul_le_mul hf1 hf5
    omega

/-- Every Fibonacci-Pell pair `(pellM j, pellK j)` (`j ≥ 1`) solves `IsShiftSolution 1 1`. -/
theorem pell_isShiftSolution_1_1 {j : ℕ} (hj : 1 ≤ j) :
    IsShiftSolution 1 1 (pellM j) (pellK j) := by
  rw [isShiftSolution_iff_shiftPolyZ]
  obtain ⟨hk5, hmk⟩ := pell_bounds hj
  refine ⟨by omega, by omega, ?_⟩
  rw [shiftPolyZ_one_one]
  have hk_sub := pellK_eq_fib_mul_sub_one j
  have hk_pos : 1 ≤ Nat.fib (2 * j + 1) * Nat.fib (2 * j + 2) :=
    Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
  have hk1 : (pellK j : ℤ) + 1 = (Nat.fib (2 * j + 1) : ℤ) * (Nat.fib (2 * j + 2) : ℤ) := by
    have hnat : pellK j + 1 = Nat.fib (2 * j + 1) * Nat.fib (2 * j + 2) := by omega
    exact_mod_cast hnat
  have hm1 : (pellM j : ℤ) - 1 = (Nat.fib (2 * j + 2) : ℤ) ^ 2 := by
    have hcas := fib_cassini (2 * j + 1)
    have hpow : (-1 : ℤ) ^ (2 * j + 2) = 1 := by
      have : 2 * j + 2 = 2 * (j + 1) := by omega
      rw [this, pow_mul]; norm_num
    have hidx3 : 2 * j + 1 + 2 = 2 * j + 3 := by omega
    have hidx2 : 2 * j + 1 + 1 = 2 * j + 2 := by omega
    rw [hidx2, hidx3, hpow] at hcas
    unfold pellM
    push_cast
    linarith
  have hmk_sum : (pellM j : ℤ) + (pellK j : ℤ) =
      (Nat.fib (2 * j + 2) : ℤ) * (Nat.fib (2 * j + 3) : ℤ) := by
    exact_mod_cast pellN_eq_fib_mul j
  rw [hmk_sum, hk1, hm1]
  unfold pellM
  push_cast
  ring

/-- `pellK` is strictly increasing on `j ≥ 1`: `pellK j < pellK (j + 1)`. -/
theorem pellK_strictMono_step {j : ℕ} (hj : 1 ≤ j) :
    pellK j < pellK (j + 1) := by
  unfold pellK
  have h1 : Nat.fib (2 * j) < Nat.fib (2 * (j + 1)) := by
    have hf : Nat.fib (2 * (j + 1)) = Nat.fib (2 * j) + Nat.fib (2 * j + 1) := Nat.fib_add_two
    have hp : 0 < Nat.fib (2 * j + 1) := Nat.fib_pos.mpr (by omega)
    omega
  have h2 : Nat.fib (2 * j + 3) ≤ Nat.fib (2 * (j + 1) + 3) := Nat.fib_mono (by omega)
  have hp : 0 < Nat.fib (2 * j + 3) := Nat.fib_pos.mpr (by omega)
  calc
    Nat.fib (2 * j) * Nat.fib (2 * j + 3)
      < Nat.fib (2 * (j + 1)) * Nat.fib (2 * j + 3) := Nat.mul_lt_mul_of_pos_right h1 hp
    _ ≤ Nat.fib (2 * (j + 1)) * Nat.fib (2 * (j + 1) + 3) := Nat.mul_le_mul_left _ h2

/-- `pellK` is strictly monotone on `Set.Ici 1`. -/
theorem pellK_strictMonoOn : StrictMonoOn pellK (Set.Ici 1) := by
  have haux : ∀ {a b : ℕ}, 1 ≤ a → a < b → pellK a < pellK b := by
    intro a b ha1 hab
    induction hab with
    | refl => exact pellK_strictMono_step ha1
    | @step m ham ih =>
      exact lt_trans ih (pellK_strictMono_step (le_trans ha1 (le_of_lt ham)))
  intro a ha _ _ hab
  exact haux ha hab

/-- The fixed shift `(d, e) = (1, 1)` has infinitely many positive-integer solutions `(m, k)`. -/
theorem shift_1_1_infinite :
    { p : ℕ × ℕ | IsShiftSolution 1 1 p.1 p.2 }.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => (pellM (i + 1), pellK (i + 1))) ?_ ?_
  · intro i₁ i₂ heq
    have hk : pellK (i₁ + 1) = pellK (i₂ + 1) := Prod.mk.inj heq |>.2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := pellK_strictMonoOn (by simp) (by simp) (Nat.add_lt_add_right hlt 1)
      omega
    · rfl
    · have := pellK_strictMonoOn (by simp) (by simp) (Nat.add_lt_add_right hgt 1)
      omega
  · intro i
    exact pell_isShiftSolution_1_1 (Nat.succ_pos i)

/-- Every Fibonacci-Pell binomial value `C(pellM j + pellK j, pellK j)` (`j ≥ 1`) has
Singmaster multiplicity at least `6`. -/
theorem six_le_binomMult_pell {j : ℕ} (hj : 1 ≤ j) :
    6 ≤ binomMult (Nat.choose (pellM j + pellK j) (pellK j)) := by
  set m := pellM j
  set k := pellK j
  set n := m + k
  set t := Nat.choose n k
  obtain ⟨hk5, hmk⟩ := pell_bounds hj
  have hsol : IsShiftSolution 1 1 m k := pell_isShiftSolution_1_1 hj
  have hch_adj : Nat.choose (n - 1) (k + 1) = t := hsol.2.2.symm
  have hn15 : 15 ≤ n := by omega
  have htn : n < t := by
    have h2k : 2 * k ≤ n := by omega
    have hle1 : Nat.choose n 2 < Nat.choose n k :=
      choose_strictMono_row_left (by omega) h2k
    have hc2 : n ≤ Nat.choose n 2 := le_choose_of_interior (by omega) (by omega)
    omega
  let S : Finset (ℕ × ℕ) :=
    {(t, 1), (t, t - 1), (n, k), (n, m), (n - 1, k + 1), (n - 1, m - 2)}
  have hsub : (↑S : Set (ℕ × ℕ)) ⊆ binomSolutions t := by
    intro p hp
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, by omega, Nat.choose_one_right t⟩
    · refine ⟨by omega, by omega, ?_⟩
      have hsymm := Nat.choose_symm (n := t) (k := 1) (by omega)
      simpa using hsymm
    · exact ⟨by omega, by omega, rfl⟩
    · refine ⟨by omega, by omega, ?_⟩
      have hnm : m = n - k := by omega
      rw [hnm, Nat.choose_symm (by omega)]
    · exact ⟨by omega, by omega, hch_adj⟩
    · refine ⟨by omega, by omega, ?_⟩
      have hsub_eq : m - 2 = (n - 1) - (k + 1) := by omega
      rw [hsub_eq, Nat.choose_symm (by omega)]
      exact hch_adj
  have hcard : S.card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
  rw [binomMult, ← hcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (binomSolutions_finite t)

/-- Specialization of `six_le_binomMult_pell` to `j ≥ 2` (above `3003`). -/
theorem six_le_binomMult_pell_ge_two {j : ℕ} (hj : 2 ≤ j) :
    6 ≤ binomMult (Nat.choose (pellM j + pellK j) (pellK j)) :=
  six_le_binomMult_pell (by omega)

/-- Infinitely many integers `t` satisfy `binomMult t ≥ 6` (Lind 1968 / Singmaster 1975). -/
theorem infinitely_many_binomMult_ge_six :
    { t : ℕ | 6 ≤ binomMult t }.Infinite := by
  let f : ℕ → ℕ := fun i => Nat.choose (pellM (i + 1) + pellK (i + 1)) (pellK (i + 1))
  have hf_strict : StrictMono f := by
    refine strictMono_nat_of_lt_succ ?_
    intro i
    dsimp [f]
    set j := i + 1
    have hj : 1 ≤ j := Nat.succ_pos i
    obtain ⟨hk_j, hmk_j⟩ := pell_bounds hj
    obtain ⟨hk_j1, hmk_j1⟩ := pell_bounds (j := j + 1) (by omega)
    have hlt_k : pellK j < pellK (j + 1) := pellK_strictMono_step hj
    have hlt_n : pellM j + pellK j < pellM (j + 1) + pellK (j + 1) := by
      have hm_lt : pellM j < pellM (j + 1) := by
        unfold pellM
        have h1 : Nat.fib (2 * j + 1) < Nat.fib (2 * (j + 1) + 1) := by
          have hf1 : Nat.fib (2 * (j + 1) + 1) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) :=
            Nat.fib_add_two
          have hp : 0 < Nat.fib (2 * j + 2) := Nat.fib_pos.mpr (by omega)
          omega
        have h2 : Nat.fib (2 * j + 3) ≤ Nat.fib (2 * (j + 1) + 3) :=
          Nat.fib_mono (by omega)
        have hp : 0 < Nat.fib (2 * j + 3) := Nat.fib_pos.mpr (by omega)
        calc
          Nat.fib (2 * j + 1) * Nat.fib (2 * j + 3)
            < Nat.fib (2 * (j + 1) + 1) * Nat.fib (2 * j + 3) := Nat.mul_lt_mul_of_pos_right h1 hp
          _ ≤ Nat.fib (2 * (j + 1) + 1) * Nat.fib (2 * (j + 1) + 3) := Nat.mul_le_mul_left _ h2
      omega
    have hstep1 : Nat.choose (pellM j + pellK j) (pellK j) <
        Nat.choose (pellM (j + 1) + pellK (j + 1)) (pellK j) :=
      choose_strictMono_col (by omega) (by omega) hlt_n
    have hstep2 : Nat.choose (pellM (j + 1) + pellK (j + 1)) (pellK j) <
        Nat.choose (pellM (j + 1) + pellK (j + 1)) (pellK (j + 1)) :=
      choose_strictMono_row_left hlt_k (by omega)
    exact lt_trans hstep1 hstep2
  exact Set.infinite_of_injective_forall_mem hf_strict.injective
    (fun i => six_le_binomMult_pell (Nat.succ_pos i))

/-! ## 3. Asymptotic Slope Polynomial `g_{d,e}(t) = t^{d+e} - (t + 1)^d` -/

/-- Integer slope polynomial `g_{d,e}(X) = X^{d+e} - (X + 1)^d ∈ ℤ[X]`. -/
noncomputable def slopePolyZ (d e : ℕ) : ℤ[X] :=
  X ^ (d + e) - (X + 1) ^ d

/-- Real evaluation of `g_{d,e}(t) = t^{d+e} - (t + 1)^d`. -/
def slopeFn (d e : ℕ) (t : ℝ) : ℝ :=
  t ^ (d + e) - (t + 1) ^ d

lemma natDegree_X_add_one_pow_int (d : ℕ) :
    ((X + 1 : ℤ[X]) ^ d).natDegree = d := by
  have hc1 : (X + 1 : ℤ[X]) = X + C 1 := by simp
  rw [hc1, (monic_X_add_C (1 : ℤ)).natDegree_pow d, natDegree_X_add_C, mul_one]

/-- `slopePolyZ d e` is monic of degree `d + e` for every `e ≥ 1`. -/
theorem slopePolyZ_monic {d e : ℕ} (he : 1 ≤ e) : (slopePolyZ d e).Monic := by
  unfold slopePolyZ
  refine Monic.sub_of_left (monic_X_pow (d + e)) ?_
  have hmon : ((X + 1 : ℤ[X]) ^ d).Monic := by
    have hc1 : (X + 1 : ℤ[X]) = X + C 1 := by simp
    rw [hc1]
    exact (monic_X_add_C (1 : ℤ)).pow d
  rw [degree_eq_natDegree hmon.ne_zero, degree_X_pow, natDegree_X_add_one_pow_int]
  exact_mod_cast (show d < d + e by omega)

theorem slopePolyZ_natDegree {d e : ℕ} (he : 1 ≤ e) :
    (slopePolyZ d e).natDegree = d + e := by
  unfold slopePolyZ
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow (d + e)
  · rw [natDegree_X_add_one_pow_int, natDegree_X_pow]
    omega

/-- Strict monotonicity of the positive slope ratio `t ↦ (t / (t + 1))^d * t^e` on `(0, ∞)`. -/
lemma slope_ratio_strictMono {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    (x / (x + 1)) ^ d * x ^ e < (y / (y + 1)) ^ d * y ^ e := by
  have hy : 0 < y := lt_trans hx hxy
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  have hrat : x / (x + 1) < y / (y + 1) := by
    rw [div_lt_div_iff₀ hx1 hy1]
    nlinarith
  have hrat_pos : 0 ≤ x / (x + 1) := div_nonneg (le_of_lt hx) (le_of_lt hx1)
  have hpow1 : (x / (x + 1)) ^ d < (y / (y + 1)) ^ d :=
    pow_lt_pow_left₀ hrat hrat_pos (by omega)
  have hpow2 : x ^ e < y ^ e :=
    pow_lt_pow_left₀ hxy (le_of_lt hx) (by omega)
  have hp1 : 0 < (y / (y + 1)) ^ d := pow_pos (div_pos hy hy1) d
  have hp2 : 0 < x ^ e := pow_pos hx e
  calc
    (x / (x + 1)) ^ d * x ^ e < (y / (y + 1)) ^ d * x ^ e :=
      mul_lt_mul_of_pos_right hpow1 hp2
    _ < (y / (y + 1)) ^ d * y ^ e :=
      mul_lt_mul_of_pos_left hpow2 hp1

/-- Lemma 1.2(2): For every `d ≥ 1, e ≥ 1`, `t^{d+e} = (t + 1)^d` has a unique root in `(1, ∞)`. -/
theorem exists_unique_gt_one_slope {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ∃! θ : ℝ, 1 < θ ∧ θ ^ (d + e) = (θ + 1) ^ d := by
  let B : ℝ := (2 : ℝ) ^ d
  have hB_ge2 : 2 ≤ B := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) hd
    simpa using this
  have h1_lt : slopeFn d e 1 < 0 := by
    unfold slopeFn
    have h2d : (2 : ℝ) ≤ (1 + 1 : ℝ) ^ d := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
      simpa [one_add_one_eq_two] using this
    have h1pow : (1 : ℝ) ^ (d + e) = 1 := one_pow (d + e)
    linarith
  have hB_gt : 0 < slopeFn d e B := by
    unfold slopeFn
    have h2B : B + 1 < 2 * B := by linarith
    have hpow_lt : (B + 1) ^ d < (2 * B) ^ d :=
      pow_lt_pow_left₀ h2B (by linarith) (by omega)
    have h2Bd : (2 * B) ^ d = B * B ^ d := by
      rw [mul_pow]
    have hBe : B ≤ B ^ e := by
      have : B ^ 1 ≤ B ^ e := pow_le_pow_right₀ (by linarith) he
      simpa using this
    have hB_pos : 0 < B ^ d := pow_pos (by linarith) d
    have hBde : B * B ^ d ≤ B ^ (d + e) := by
      calc
        B * B ^ d ≤ B ^ e * B ^ d := mul_le_mul_of_nonneg_right hBe (le_of_lt hB_pos)
        _ = B ^ (d + e) := by rw [pow_add, mul_comm]
    linarith
  have hcont : ContinuousOn (slopeFn d e) (Set.Icc 1 B) := by
    unfold slopeFn
    fun_prop
  have hmem0 : (0 : ℝ) ∈ Set.Icc (slopeFn d e 1) (slopeFn d e B) :=
    ⟨le_of_lt h1_lt, le_of_lt hB_gt⟩
  obtain ⟨θ, ⟨hθ1, _⟩, hθ_eq⟩ :=
    intermediate_value_Icc (by linarith : (1 : ℝ) ≤ B) hcont hmem0
  have hθ_gt1 : 1 < θ := by
    rcases eq_or_lt_of_le hθ1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨θ, ⟨hθ_gt1, sub_eq_zero.mp hθ_eq⟩, ?_⟩
  rintro y ⟨hy1, hy_eq⟩
  have hratio : ∀ z : ℝ, 0 < z → z ^ (d + e) = (z + 1) ^ d →
      (z / (z + 1)) ^ d * z ^ e = 1 := by
    intro z hz hzeq
    have hz1 : z + 1 ≠ 0 := by linarith
    rw [div_pow, div_mul_eq_mul_div, ← pow_add, hzeq, div_self (pow_ne_zero d hz1)]
  have hrθ := hratio θ (by linarith) (sub_eq_zero.mp hθ_eq)
  have hry := hratio y (by linarith) hy_eq
  rcases lt_trichotomy y θ with hlt | rfl | hgt
  · have := slope_ratio_strictMono hd he (by linarith) hlt
    linarith
  · rfl
  · have := slope_ratio_strictMono hd he (by linarith) hgt
    linarith

/-- Any positive real root of `t^{d+e} = (t + 1)^d` (`d, e ≥ 1`) automatically satisfies `t > 1`,
so it is unique across all `(0, ∞)`. -/
theorem exists_unique_pos_slope {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ∃! θ : ℝ, 0 < θ ∧ θ ^ (d + e) = (θ + 1) ^ d := by
  obtain ⟨θ, ⟨hθ1, hθeq⟩, huniq⟩ := exists_unique_gt_one_slope hd he
  refine ⟨θ, ⟨by linarith, hθeq⟩, ?_⟩
  rintro y ⟨hy0, hyeq⟩
  have hy1 : 1 < y := by
    rcases lt_or_ge 1 y with hlt | hle
    · exact hlt
    · exfalso
      have hypow : y ^ (d + e) ≤ 1 := pow_le_one₀ (le_of_lt hy0) hle
      have hy1_gt : 1 < (y + 1) ^ d := one_lt_pow₀ (by linarith) (by omega)
      linarith
  exact huniq y ⟨hy1, hyeq⟩

/-- The unique positive asymptotic slope `θ_{d,e} > 1` for `d ≥ 1, e ≥ 1` (and `0` otherwise). -/
noncomputable def slopeRoot (d e : ℕ) : ℝ :=
  if h : 1 ≤ d ∧ 1 ≤ e then (exists_unique_gt_one_slope h.1 h.2).choose else 0

theorem slopeRoot_gt_one {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    1 < slopeRoot d e := by
  simp only [slopeRoot, hd, he, and_self, ↓reduceDIte]
  exact (exists_unique_gt_one_slope hd he).choose_spec.1.1

theorem slopeRoot_spec {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    (slopeRoot d e) ^ (d + e) = (slopeRoot d e + 1) ^ d := by
  simp only [slopeRoot, hd, he, and_self, ↓reduceDIte]
  exact (exists_unique_gt_one_slope hd he).choose_spec.1.2

theorem slopeRoot_unique_pos {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {x : ℝ}
    (hx : 0 < x) (hxeq : x ^ (d + e) = (x + 1) ^ d) :
    x = slopeRoot d e := by
  obtain ⟨θ, _, huniq⟩ := exists_unique_pos_slope hd he
  have h1 := huniq x ⟨hx, hxeq⟩
  have h2 := huniq (slopeRoot d e) ⟨by linarith [slopeRoot_gt_one hd he], slopeRoot_spec hd he⟩
  exact h1.trans h2.symm

theorem aeval_slopeRoot_slopePolyZ {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    aeval (slopeRoot d e) (slopePolyZ d e) = 0 := by
  simp [slopePolyZ, slopeRoot_spec hd he]

theorem slopeRoot_isIntegral {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    IsIntegral ℤ (slopeRoot d e) :=
  ⟨slopePolyZ d e, slopePolyZ_monic he, aeval_slopeRoot_slopePolyZ hd he⟩

/-! ### Absence of Rational Roots & Irrationality of `θ_{d,e}` -/

/-- Lemma 1.2(2): `q^{d+e} ≠ (q + 1)^d` for **every** rational number `q : ℚ` and all `d, e ≥ 1`. -/
theorem slope_no_rational_root_rat {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (q : ℚ) :
    q ^ (d + e) ≠ (q + 1) ^ d := by
  intro heq
  let u : ℤ := q.num
  let v : ℕ := q.den
  have hv_pos : 0 < v := q.pos
  have hv_ne_q : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : q = (u : ℚ) / (v : ℚ) := (Rat.num_div_den q).symm
  have hq1 : q + 1 = ((u + (v : ℤ) : ℤ) : ℚ) / (v : ℚ) := by
    rw [hq, div_add_one hv_ne_q]
    push_cast
    rfl
  rw [hq1] at heq
  nth_rw 1 [hq] at heq
  rw [div_pow, div_pow] at heq
  have hclear : ((u : ℚ) ^ (d + e)) = ((u + (v : ℤ) : ℤ) : ℚ) ^ d * (v : ℚ) ^ e := by
    have hvde : (v : ℚ) ^ (d + e) ≠ 0 := pow_ne_zero _ hv_ne_q
    have hmul : ((u : ℚ) ^ (d + e) / (v : ℚ) ^ (d + e)) * (v : ℚ) ^ (d + e) =
        (((u + (v : ℤ) : ℤ) : ℚ) ^ d / (v : ℚ) ^ d) * (v : ℚ) ^ (d + e) :=
      congrArg (· * (v : ℚ) ^ (d + e)) heq
    rw [div_mul_cancel₀ _ hvde] at hmul
    rw [hmul, pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero d hv_ne_q)]
  have hz : u ^ (d + e) = (u + (v : ℤ)) ^ d * (v : ℤ) ^ e := by
    exact_mod_cast hclear
  have hnat : u.natAbs ^ (d + e) = (u + (v : ℤ)).natAbs ^ d * v ^ e := by
    have habs := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  have hcop_uv : Nat.Coprime (u.natAbs ^ (d + e)) (v ^ e) :=
    (q.reduced.pow_left (d + e)).pow_right e
  have hvdvd : v ^ e ∣ u.natAbs ^ (d + e) := ⟨(u + (v : ℤ)).natAbs ^ d, by linarith⟩
  have hve1 : v ^ e = 1 := Nat.eq_one_of_dvd_coprimes hcop_uv.symm (dvd_refl _) hvdvd
  have hv1 : v = 1 := by
    by_contra hne
    have hgt1 : 1 < v := by omega
    have : 1 < v ^ e := one_lt_pow₀ hgt1 (by omega)
    omega
  rw [hv1] at hz hnat
  simp only [Nat.cast_one, one_pow, mul_one] at hz hnat
  have hcop_u1 : IsCoprime u (u + 1) := ⟨-1, 1, by ring⟩
  have hcop_nat : Nat.Coprime u.natAbs (u + 1).natAbs := Int.isCoprime_iff_nat_coprime.mp hcop_u1
  have hcop_pow : Nat.Coprime (u.natAbs ^ (d + e)) ((u + 1).natAbs ^ d) :=
    (hcop_nat.pow_left (d + e)).pow_right d
  rw [hnat] at hcop_pow
  have hu1_pow : (u + 1).natAbs ^ d = 1 := Nat.Coprime.eq_one_of_dvd hcop_pow (dvd_refl _)
  have hu_pow : u.natAbs ^ (d + e) = 1 := by rw [hnat, hu1_pow]
  have hu_abs : u.natAbs = 1 := by
    by_contra hne
    rcases eq_or_lt_of_le (Nat.zero_le u.natAbs) with h0 | hpos
    · rw [← h0, zero_pow (by omega)] at hu_pow
      omega
    · have hgt1 : 1 < u.natAbs := by omega
      have : 1 < u.natAbs ^ (d + e) := one_lt_pow₀ hgt1 (by omega)
      omega
  have hu1_abs : (u + 1).natAbs = 1 := by
    by_contra hne
    rcases eq_or_lt_of_le (Nat.zero_le (u + 1).natAbs) with h0 | hpos
    · rw [← h0, zero_pow (by omega)] at hu1_pow
      omega
    · have hgt1 : 1 < (u + 1).natAbs := by omega
      have : 1 < (u + 1).natAbs ^ d := one_lt_pow₀ hgt1 (by omega)
      omega
  omega

/-- Real-cast statement across all `q : ℚ`: `(q : ℝ)^{d+e} ≠ (q + 1)^d`. -/
theorem slope_no_rational_root_all {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (q : ℚ) :
    (q : ℝ) ^ (d + e) ≠ ((q : ℝ) + 1) ^ d := by
  intro h
  have hq : q ^ (d + e) = (q + 1) ^ d := by exact_mod_cast h
  exact slope_no_rational_root_rat hd he q hq

/-- Zero rational roots > 1 (`∀ q : ℚ, 1 < q → (q : ℝ) ^ (d + e) ≠ (q + 1) ^ d`). -/
theorem slope_no_rational_root {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ∀ q : ℚ, 1 < q → (q : ℝ) ^ (d + e) ≠ (q + 1) ^ d :=
  fun q _ => slope_no_rational_root_all hd he q

/-- `slopeRoot d e` is irrational for every `d ≥ 1, e ≥ 1`. -/
theorem slopeRoot_irrational {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    Irrational (slopeRoot d e) := by
  rintro ⟨q, hq⟩
  have hspec := slopeRoot_spec hd he
  rw [← hq] at hspec
  exact slope_no_rational_root_all hd he q hspec

/-! ### Quadratic Asymptotic Slope Dichotomy (`[ℚ(θ_{d,e}) : ℚ] ≤ 2 ↔ d = e`) -/

/-- Golden ratio `(1 + √5) / 2` is the exact asymptotic slope on every diagonal shift `d = e = g`. -/
theorem slopeRoot_diag_eq_goldenRatio {g : ℕ} (hg : 1 ≤ g) :
    slopeRoot g g = (1 + Real.sqrt 5) / 2 := by
  symm
  refine slopeRoot_unique_pos hg hg ?_ ?_
  · have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · set φ : ℝ := (1 + Real.sqrt 5) / 2
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hφ2 : φ ^ 2 = φ + 1 := by
      dsimp [φ]
      nlinarith
    rw [show g + g = 2 * g by omega, pow_mul, hφ2]

/-- Core 4-case Gauss-Lemma / integrally-closed classification (Theorem 1.3):
if `f = X^2 + b X + c ∈ ℤ[X]` divides `slopePolyZ d e` in `ℤ[X]` and vanishes at `slopeRoot d e`,
then `b = -1`, `c = -1`, and `d = e`. -/
lemma eq_of_monic_quadratic_dvd_slopePolyZ {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    {b c : ℤ} (hdvd : (X ^ 2 + C b * X + C c : ℤ[X]) ∣ slopePolyZ d e)
    (hroot : (slopeRoot d e) ^ 2 + (b : ℝ) * slopeRoot d e + (c : ℝ) = 0) :
    b = -1 ∧ c = -1 ∧ d = e := by
  set θ := slopeRoot d e
  have hθ1 : 1 < θ := slopeRoot_gt_one hd he
  have hdvd0 : eval (0 : ℤ) (X ^ 2 + C b * X + C c) ∣ eval (0 : ℤ) (slopePolyZ d e) :=
    eval_dvd hdvd
  have hdvd_neg1 : eval (-1 : ℤ) (X ^ 2 + C b * X + C c) ∣ eval (-1 : ℤ) (slopePolyZ d e) :=
    eval_dvd hdvd
  have hev0_f : eval (0 : ℤ) (X ^ 2 + C b * X + C c) = c := by simp
  have hev0_g : eval (0 : ℤ) (slopePolyZ d e) = -1 := by
    simp [slopePolyZ, zero_pow (show d + e ≠ 0 by omega)]
  rw [hev0_f, hev0_g] at hdvd0
  have hc_abs : c.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd0)
  have hc_cases : c = 1 ∨ c = -1 := Int.natAbs_eq_iff.mp hc_abs
  have hev1_f : eval (-1 : ℤ) (X ^ 2 + C b * X + C c) = 1 - b + c := by
    simp; ring
  have hev1_g : (eval (-1 : ℤ) (slopePolyZ d e)).natAbs = 1 := by
    have : eval (-1 : ℤ) (slopePolyZ d e) = (-1 : ℤ) ^ (d + e) := by
      simp [slopePolyZ, zero_pow (show d ≠ 0 by omega)]
    rw [this, Int.natAbs_pow]
    simp
  rw [hev1_f] at hdvd_neg1
  have habs_dvd : (1 - b + c).natAbs ∣ 1 := by
    rw [← hev1_g]
    exact Int.natAbs_dvd_natAbs.mpr hdvd_neg1
  have habs_eq1 : (1 - b + c).natAbs = 1 := Nat.eq_one_of_dvd_one habs_dvd
  have h1bc_cases : 1 - b + c = 1 ∨ 1 - b + c = -1 := Int.natAbs_eq_iff.mp habs_eq1
  rcases hc_cases with rfl | rfl <;> rcases h1bc_cases with h1bc | h1bc
  · have hb : b = 1 := by omega
    subst hb
    norm_num at hroot
    nlinarith
  · have hb : b = 3 := by omega
    subst hb
    norm_num at hroot
    nlinarith
  · have hb : b = -1 := by omega
    subst hb
    refine ⟨rfl, rfl, ?_⟩
    have hθ_sq : θ + 1 = θ ^ 2 := by push_cast at hroot; linarith
    have hspec := slopeRoot_spec hd he
    rw [hθ_sq, ← pow_mul] at hspec
    have hinj := pow_right_strictMono₀ hθ1 |>.injective hspec
    omega
  · have hb : b = 1 := by omega
    subst hb
    norm_num at hroot
    nlinarith

/-- Every monic polynomial of `natDegree = 1` over a semiring has the form `X + C (f.coeff 0)`. -/
lemma eq_X_add_C_of_monic_natDegree_one {R : Type*} [Semiring R] {f : R[X]}
    (hm : f.Monic) (hd : f.natDegree = 1) :
    f = X + C (f.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · have h1 : f.coeff 1 = 1 := by
      rw [← hd]
      exact hm.leadingCoeff
    simp [h1]
  · have hgt : f.natDegree < n + 2 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt]
    simp [coeff_X]

/-- Every monic `ℤ[X]` polynomial of `natDegree = 2` has the form `X^2 + C b * X + C c`. -/
lemma eq_X_sq_add_C_mul_X_add_C_of_monic_natDegree_two {f : ℤ[X]}
    (hm : f.Monic) (hd : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  · rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  · have h2 : f.coeff 2 = 1 := by
      rw [← hd]
      exact hm.leadingCoeff
    rw [h2, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  · have hgt : f.natDegree < n + 3 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul,
      coeff_X, coeff_C]
    split_ifs <;> first | contradiction | omega

/-- Minimal polynomial over `ℚ` of `slopeRoot d e` has degree at least `2` for all `d, e ≥ 1`. -/
theorem two_le_natDegree_minpoly_slopeRoot {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    2 ≤ (minpoly ℚ (slopeRoot d e)).natDegree := by
  have hintQ : IsIntegral ℚ (slopeRoot d e) :=
    IsIntegral.tower_top (slopeRoot_isIntegral hd he)
  have hirr : Irrational (slopeRoot d e) := slopeRoot_irrational hd he
  have hpos : 0 < (minpoly ℚ (slopeRoot d e)).natDegree := minpoly.natDegree_pos hintQ
  by_contra hlt2
  have h1 : (minpoly ℚ (slopeRoot d e)).natDegree = 1 := by omega
  have hq := eq_X_add_C_of_monic_natDegree_one (minpoly.monic hintQ) h1
  have haev := minpoly.aeval ℚ (slopeRoot d e)
  rw [hq] at haev
  set q := (minpoly ℚ (slopeRoot d e)).coeff 0
  have haev' : slopeRoot d e + (q : ℝ) = 0 := by
    simpa [map_add, aeval_X, aeval_C] using haev
  have hθq : slopeRoot d e = ((-q : ℚ) : ℝ) := by push_cast; linarith
  exact hirr ⟨-q, hθq.symm⟩

/-- Theorem 1.3 (Minimal-Polynomial Degree Classification):
`(minpoly ℚ (slopeRoot d e)).natDegree ≤ 2 ↔ d = e` for all `d, e ≥ 1`. -/
theorem slope_degree_le_two_iff_diag {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    (minpoly ℚ (slopeRoot d e)).natDegree ≤ 2 ↔ d = e := by
  have hint : IsIntegral ℤ (slopeRoot d e) := slopeRoot_isIntegral hd he
  constructor
  · intro hle
    have hge := two_le_natDegree_minpoly_slopeRoot hd he
    have hdegQ : (minpoly ℚ (slopeRoot d e)).natDegree = 2 := by omega
    have hmin_monic : (minpoly ℤ (slopeRoot d e)).Monic := minpoly.monic hint
    have hminQ_eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    have hdegZ : (minpoly ℤ (slopeRoot d e)).natDegree = 2 := by
      have : (minpoly ℚ (slopeRoot d e)).natDegree =
          (minpoly ℤ (slopeRoot d e)).natDegree := by
        rw [hminQ_eq, hmin_monic.natDegree_map]
      omega
    have hform := eq_X_sq_add_C_mul_X_add_C_of_monic_natDegree_two hmin_monic hdegZ
    have hdvd : minpoly ℤ (slopeRoot d e) ∣ slopePolyZ d e :=
      minpoly.isIntegrallyClosed_dvd hint (aeval_slopeRoot_slopePolyZ hd he)
    rw [hform] at hdvd
    have haev := minpoly.aeval ℤ (slopeRoot d e)
    rw [hform] at haev
    have hroot : (slopeRoot d e) ^ 2 +
        ((minpoly ℤ (slopeRoot d e)).coeff 1 : ℝ) * slopeRoot d e +
        ((minpoly ℤ (slopeRoot d e)).coeff 0 : ℝ) = 0 := by
      simpa [map_add, map_pow, map_mul, aeval_X, aeval_C] using haev
    exact (eq_of_monic_quadratic_dvd_slopePolyZ hd he hdvd hroot).2.2
  · rintro rfl
    let P : ℚ[X] := X ^ 2 - X - 1
    have hP_aeval : aeval (slopeRoot d d) P = 0 := by
      simp only [P, map_sub, map_pow, aeval_X, map_one]
      rw [slopeRoot_diag_eq_goldenRatio hd]
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hP_ne : P ≠ 0 := by
      intro h0
      have : eval 0 P = 0 := by simp [h0]
      simp [P] at this
    have hdvd : minpoly ℚ (slopeRoot d d) ∣ P := minpoly.dvd ℚ (slopeRoot d d) hP_aeval
    have hdegP : P.natDegree ≤ 2 := by
      dsimp [P]
      compute_degree
    exact le_trans (natDegree_le_of_dvd hdvd hP_ne) hdegP

/-- Theorem 1.3 (`[ℚ(θ_{d,e}) : ℚ] ≤ 2 ↔ d = e` Field-Extension Formulation):
`Module.finrank ℚ ℚ⟮slopeRoot d e⟯ ≤ 2 ↔ d = e` for all `d, e ≥ 1`. -/
theorem slope_quadratic_iff_diag {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({slopeRoot d e} : Set ℝ)) ≤ 2 ↔ d = e := by
  have hintQ : IsIntegral ℚ (slopeRoot d e) :=
    IsIntegral.tower_top (slopeRoot_isIntegral hd he)
  rw [IntermediateField.adjoin.finrank hintQ]
  exact slope_degree_le_two_iff_diag hd he

/-- Theorem 1.3 (Monic `ℤ[X]` Quadratic Classification):
There exist integers `b, c : ℤ` with `θ_{d,e}^2 + b * θ_{d,e} + c = 0` **if and only if** `d = e`. -/
theorem slope_quadratic_iff_eq {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    (∃ b c : ℤ, (slopeRoot d e) ^ 2 + (b : ℝ) * slopeRoot d e + (c : ℝ) = 0) ↔ d = e := by
  constructor
  · rintro ⟨b, c, hroot⟩
    rw [← slope_degree_le_two_iff_diag hd he]
    let P : ℚ[X] := X ^ 2 + C (b : ℚ) * X + C (c : ℚ)
    have hP_aeval : aeval (slopeRoot d e) P = 0 := by
      simp [P, hroot]
    have hP_ne : P ≠ 0 := by
      intro h0
      have h2 : P.coeff 2 = 0 := by simp [h0]
      have h2' : P.coeff 2 = 1 := by
        dsimp [P]
        rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
      linarith
    have hdvd : minpoly ℚ (slopeRoot d e) ∣ P := minpoly.dvd ℚ (slopeRoot d e) hP_aeval
    have hdegP : P.natDegree ≤ 2 := by
      dsimp [P]
      compute_degree
    exact le_trans (natDegree_le_of_dvd hdvd hP_ne) hdegP
  · rintro rfl
    refine ⟨-1, -1, ?_⟩
    rw [slopeRoot_diag_eq_goldenRatio hd]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    push_cast
    nlinarith

/-- Theorem 1.3 (General `ℚ[X]` Quadratic Classification):
There exist `a, b, c : ℚ` (`a ≠ 0`) with `a * θ_{d,e}^2 + b * θ_{d,e} + c = 0` iff `d = e`. -/
theorem slope_rat_quadratic_iff_eq {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    (∃ a b c : ℚ, a ≠ 0 ∧
      (a : ℝ) * (slopeRoot d e) ^ 2 + (b : ℝ) * slopeRoot d e + (c : ℝ) = 0) ↔ d = e := by
  constructor
  · rintro ⟨a, b, c, ha, hroot⟩
    rw [← slope_degree_le_two_iff_diag hd he]
    let P : ℚ[X] := C a * X ^ 2 + C b * X + C c
    have hP_aeval : aeval (slopeRoot d e) P = 0 := by
      simp [P, hroot]
    have hP_ne : P ≠ 0 := by
      intro h0
      have h2 : P.coeff 2 = 0 := by simp [h0]
      have h2' : P.coeff 2 = a := by simp [P]
      exact ha (h2'.symm.trans h2)
    have hdvd : minpoly ℚ (slopeRoot d e) ∣ P := minpoly.dvd ℚ (slopeRoot d e) hP_aeval
    have hdegP : P.natDegree ≤ 2 := by
      dsimp [P]
      compute_degree
    exact le_trans (natDegree_le_of_dvd hdvd hP_ne) hdegP
  · rintro rfl
    refine ⟨1, -1, -1, one_ne_zero, ?_⟩
    rw [slopeRoot_diag_eq_goldenRatio hd]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    push_cast
    nlinarith

/-- Exact degree `[ℚ(θ_{g,g}) : ℚ] = 2` on every diagonal shift `d = e = g ≥ 1`. -/
theorem finrank_adjoin_slope_diag {g : ℕ} (hg : 1 ≤ g) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({slopeRoot g g} : Set ℝ)) = 2 := by
  have hle := (slope_quadratic_iff_diag hg hg).mpr rfl
  have hintQ : IsIntegral ℚ (slopeRoot g g) :=
    IsIntegral.tower_top (slopeRoot_isIntegral hg hg)
  have hge : 2 ≤ Module.finrank ℚ (IntermediateField.adjoin ℚ ({slopeRoot g g} : Set ℝ)) := by
    rw [IntermediateField.adjoin.finrank hintQ]
    exact two_le_natDegree_minpoly_slopeRoot hg hg
  omega

/-- Off-diagonal barrier (Theorem 1.3): for every `d ≠ e`, `[ℚ(θ_{d,e}) : ℚ] ≥ 3`. -/
theorem three_le_finrank_adjoin_slope_of_ne {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hne : d ≠ e) :
    3 ≤ Module.finrank ℚ (IntermediateField.adjoin ℚ ({slopeRoot d e} : Set ℝ)) := by
  by_contra hlt
  have hle : Module.finrank ℚ (IntermediateField.adjoin ℚ ({slopeRoot d e} : Set ℝ)) ≤ 2 := by
    omega
  exact hne ((slope_quadratic_iff_diag hd he).mp hle)

end SingmasterMultiplicity
