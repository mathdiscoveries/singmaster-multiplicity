/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Palomar Challenge: Singmaster's Conjecture Fixed-Shift Classification, Diagonal Runge Barrier, Curve Smoothness, and Multiplicity Cap

Self-contained Lean 4 + Mathlib specification declaring the 15 primary mathematical definitions
and all 60 compared main and supporting theorems for `SingmasterMultiplicity`:

* Unrestricted Pascal's triangle multiplicity `binomSolutions`, `binomMult`, unconditional
  finiteness, exact values `N(3003) = 8`, `N(120) = 6`, `N(210) = 6`, and the Lind–Singmaster
  `(1, 1)` Pell–Fibonacci infinite family yielding infinitely many `N(t) ≥ 6`.
* Universal fixed-shift curve polynomial `shiftPolyZ` / `shiftPolyC`, strict ratio monotonicity
  (`d ≥ 0, e ≥ 1`), absence of vertical complex lines (`d ≥ 0, e ≥ 1`), and for positive integers
  `d, e ≥ 1`: simplicity of all complex roots of `g_{d,e}(z) = z^(d+e) - (z + 1)^d`, absence of
  rational slopes, sloped complex lines, and non-constant complex polynomial parametrizations on
  `C_{d,e}`, and the quadratic degree dichotomy `[ℚ(θ_{d,e}) : ℚ] ≤ 2 ↔ d = e`.
* Explicit Siegel-free diagonal Runge quadratic invariant `W_g(m, k)`, `1/4` fractional gap,
  all-`g ≥ 2` cutoff (`k < 5 g^3`, `m < 16 g^3`) and finiteness, uniqueness of `(1, 1)` among all
  quadratic-slope shifts admitting infinitely many positive-integer solutions, complete zero-solution
  emptiness for `2 ≤ g ≤ 10`, and all-`g ≥ 2` degree-jump exclusions for columns `k = 1, 2`.
* Rolle critical-value bounds, affine smoothness, squarefreeness, cubic section impossibility,
  and geometric irreducibility of `X_{k,2}` (`k ≥ 3`) and `X_{k,3}` (`k ≥ 4`) over `ℂ`,
  doubly-exponential growth barrier against fixed-column hits by exponentially bounded sequences
  (`x j ≤ C * A ^ j`), finite-field Frobenius/Bézout root-exclusion soundness, and carry-first
  Lucas exclusions for `2 ≤ i ≤ 14`, `2 ≤ r ≤ 6` (`65` contiguous pairs) plus `27` listed
  `15 ≤ i ≤ 75` pairs with recorded witness prime `p ≤ 500` (`92` pure-kernel pairs total).
* Elementary `ℤ[√3]` Pell descent solving left-half `C(x, 2) = C(z, 4)` (`x ≥ 4`, `z ≥ 8`)
  uniquely at `(x, z, t) = (21, 10, 210)` up to `10 ^ 100`, unconditional in-kernel `N(t) ≤ 6` cap for `2 ≤ t ≤ 10 ^ 6` (`t ≠ 3003`),
  `10 ^ 30` cap parameterized strictly by the atomic `k ≥ 5` box census `HighColCensus10Pow30`,
  and all-`t` archimedean shift sandwich and superlinear row blow-up inequalities.

Generated and checked by AI systems.
-/

set_option autoImplicit false

@[expose] public section

namespace SingmasterMultiplicity

open Polynomial

/-! ## Primary Mathematical Definitions -/

/-- Unrestricted set of nontrivial Pascal's-triangle occurrences `(n, k)` of `t`:
`1 ≤ k ≤ n - 1` and `Nat.choose n k = t`. -/
def binomSolutions (t : ℕ) : Set (ℕ × ℕ) :=
  { p : ℕ × ℕ | 1 ≤ p.2 ∧ p.2 ≤ p.1 - 1 ∧ Nat.choose p.1 p.2 = t }

/-- Singmaster's binomial multiplicity function `N(t) = |(binomSolutions t)|`. -/
noncomputable def binomMult (t : ℕ) : ℕ :=
  (binomSolutions t).ncard

/-- Positive-integer fixed-shift binomial collision predicate:
`C(m + k, k) = C(m + k - d, k + e)` with `k ≥ 1` and `m ≥ d + e`. -/
def IsShiftSolution (d e m k : ℕ) : Prop :=
  1 ≤ k ∧ d + e ≤ m ∧ Nat.choose (m + k) k = Nat.choose (m + k - d) (k + e)

/-- Exact integer polynomial `P_{d,e}(m, k)` clearing factorials in `C(m + k, k) = C(m + k - d, k + e)`. -/
def shiftPolyZ (d e : ℕ) (m k : ℤ) : ℤ :=
  (∏ i ∈ Finset.range d, (m + k - (i : ℤ))) * (∏ j ∈ Finset.range e, (k + (j : ℤ) + 1)) -
    (∏ r ∈ Finset.range (d + e), (m - (r : ℤ)))

/-- Complex extension of the fixed-shift curve polynomial `P_{d,e}(m, k)` on `ℂ²`. -/
def shiftPolyC (d e : ℕ) (m k : ℂ) : ℂ :=
  (∏ i ∈ Finset.range d, (m + k - (i : ℂ))) * (∏ j ∈ Finset.range e, (k + (j : ℂ) + 1)) -
    (∏ r ∈ Finset.range (d + e), (m - (r : ℂ)))

/-- Lind–Singmaster–Tovey Fibonacci–Pell coordinate `m_j = F_{2j+1} * F_{2j+3}`. -/
def pellM (j : ℕ) : ℕ :=
  Nat.fib (2 * j + 1) * Nat.fib (2 * j + 3)

/-- Lind–Singmaster–Tovey Fibonacci–Pell coordinate `k_j = F_{2j} * F_{2j+3}`. -/
def pellK (j : ℕ) : ℕ :=
  Nat.fib (2 * j) * Nat.fib (2 * j + 3)

/-- Exact integer quadratic Runge invariant on the diagonal shift `(g, g)`:
`W_g(m, k) = 2 * (m^2 - m * k - k^2) - (5 * g - 1) * m - 2 * k`. -/
def W (g : ℕ) (m k : ℤ) : ℤ :=
  2 * (m ^ 2 - m * k - k ^ 2) - (5 * (g : ℤ) - 1) * m - 2 * k

/-- Numerator `-(g - 1) * (25 * g + 1)` of the diagonal Runge limit `L_g = numLg g / 12`. -/
def numLg (g : ℕ) : ℤ :=
  -((g : ℤ) - 1) * (25 * (g : ℤ) + 1)

/-- Floor integer `⌊L_g⌋ = numLg g / 12` (Lean Euclidean integer division). -/
def wLo (g : ℕ) : ℤ :=
  numLg g / 12

/-- Upper integer `⌊L_g⌋ + 1` of the diagonal Runge exclusion interval `(wLo g, wHi g)`. -/
def wHi (g : ℕ) : ℤ :=
  wLo g + 1

/-- Falling-factorial polynomial `P_k(X) = ∏_{r=0}^{k-1} (X - r)` over a commutative ring `R`. -/
noncomputable def fallingPoly (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  ∏ r ∈ Finset.range k, (X - C (r : R))

/-- Direct real evaluation `P_k(x) = ∏_{r=0}^{k-1} (x - r)`. -/
def fallingEvalR (k : ℕ) (x : ℝ) : ℝ :=
  ∏ r ∈ Finset.range k, (x - (r : ℝ))

/-- Positive integer Pell sequence `(u_m, s_m)` solving `u^2 - 3 * s^2 = -2`,
starting from `(1, 1)` under multiplication by `2 + √3`. -/
def pell24Pair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | m + 1 =>
    let (u, s) := pell24Pair m
    (2 * u + 3 * s, u + 2 * s)

/-- Atomic external compute-scale census predicate:
no integer `t ≤ 10 ^ 30` with `t ≠ 3003` admits three distinct left-half representations
`2 ≤ k₁ < k₂ < k₃` with `k₃ ≥ 5`. -/
def HighColCensus10Pow30 : Prop :=
  ∀ t k₁ k₂ k₃ n₁ n₂ n₃ : ℕ,
    t ≤ 10 ^ 30 → t ≠ 3003 →
    2 ≤ k₁ → k₁ < k₂ → k₂ < k₃ → 5 ≤ k₃ →
    2 * k₁ ≤ n₁ → 2 * k₂ ≤ n₂ → 2 * k₃ ≤ n₃ →
    Nat.choose n₁ k₁ = t → Nat.choose n₂ k₂ = t → Nat.choose n₃ k₃ = t → False

/-! ## Section 1: Singmaster Multiplicity, Exact Values, & `(1, 1)` Infinite Family -/

/-- Unconditional finiteness of `binomSolutions t` for every `t : ℕ`. -/
theorem binomSolutions_finite (t : ℕ) : (binomSolutions t).Finite := by
  sorry

/-- Exact Singmaster multiplicity `N(3003) = 8`. -/
theorem binomMult_3003 : binomMult 3003 = 8 := by
  sorry

/-- Exact Singmaster multiplicity `N(120) = 6`. -/
theorem binomMult_120 : binomMult 120 = 6 := by
  sorry

/-- Exact Singmaster multiplicity `N(210) = 6`. -/
theorem binomMult_210 : binomMult 210 = 6 := by
  sorry

/-- Exact polynomial equivalence for fixed-shift binomial collisions. -/
theorem isShiftSolution_iff_shiftPolyZ (d e m k : ℕ) :
    IsShiftSolution d e m k ↔ 1 ≤ k ∧ d + e ≤ m ∧ shiftPolyZ d e (m : ℤ) (k : ℤ) = 0 := by
  sorry

/-- Exact Pell hyperbola characterization of shift `(1, 1)`. -/
theorem shift_1_1_iff_pell (m k : ℕ) :
    IsShiftSolution 1 1 m k ↔
      1 ≤ k ∧ 2 ≤ m ∧ 5 * (2 * (m : ℤ) - k - 2) ^ 2 - (5 * (k : ℤ) + 4) ^ 2 = 4 := by
  sorry

/-- Every `(pellM j, pellK j)` (`j ≥ 1`) satisfies `IsShiftSolution 1 1`. -/
theorem pell_isShiftSolution_1_1 {j : ℕ} (hj : 1 ≤ j) :
    IsShiftSolution 1 1 (pellM j) (pellK j) := by
  sorry

/-- Infinitely many positive-integer pairs solve shift `(1, 1)`. -/
theorem shift_1_1_infinite :
    { p : ℕ × ℕ | IsShiftSolution 1 1 p.1 p.2 }.Infinite := by
  sorry

/-- Every member of the `(1, 1)` Fibonacci–Pell family (`j ≥ 1`) has multiplicity at least `6`. -/
theorem six_le_binomMult_pell {j : ℕ} (hj : 1 ≤ j) :
    6 ≤ binomMult (Nat.choose (pellM j + pellK j) (pellK j)) := by
  sorry

/-- Infinitely many integers `t` satisfy `binomMult t ≥ 6` (Lind 1968 / Singmaster 1975). -/
theorem infinitely_many_binomMult_ge_six :
    { t : ℕ | 6 ≤ binomMult t }.Infinite := by
  sorry

/-! ## Section 2: Shift Monotonicity, Smoothness at Infinity, Zero `ℂ`-Lines & Polynomial Parametrizations, & Slope Degree Dichotomy -/

/-- Universal strict monotonicity of the binomial shift ratio. -/
theorem shiftRatio_strictMono {d e : ℕ} (he : 1 ≤ e) {k m₁ m₂ : ℝ}
    (hk : 0 < k) (hm₁ : ((d + e : ℕ) : ℝ) - 1 ≤ m₁) (h12 : m₁ < m₂) :
    (∏ r ∈ Finset.range (d + e), (m₁ - (r : ℝ))) /
        (∏ i ∈ Finset.range d, (m₁ + k - (i : ℝ))) <
      (∏ r ∈ Finset.range (d + e), (m₂ - (r : ℝ))) /
        (∏ i ∈ Finset.range d, (m₂ + k - (i : ℝ))) := by
  sorry

/-- Every complex root of `g_{d,e}(z) = z^(d+e) - (z + 1)^d` is simple. -/
theorem slope_complex_roots_simple {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {z : ℂ}
    (hz : z ^ (d + e) = (z + 1) ^ d) :
    ((d + e : ℕ) : ℂ) * z ^ (d + e - 1) ≠ (d : ℂ) * (z + 1) ^ (d - 1) := by
  sorry

/-- Existence and uniqueness of the real slope root `θ > 1`. -/
theorem exists_unique_gt_one_slope {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ∃! θ : ℝ, 1 < θ ∧ θ ^ (d + e) = (θ + 1) ^ d := by
  sorry

/-- Existence and uniqueness of the positive real slope root `θ > 0`. -/
theorem exists_unique_pos_slope {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ∃! θ : ℝ, 0 < θ ∧ θ ^ (d + e) = (θ + 1) ^ d := by
  sorry

/-- Complete absence of rational roots of `g_{d,e}` across all `q : ℚ`. -/
theorem slope_no_rational_root_rat {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (q : ℚ) :
    q ^ (d + e) ≠ (q + 1) ^ d := by
  sorry

/-- Irrationality of the positive real slope root `θ_{d,e}`. -/
theorem slope_root_irrational {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {θ : ℝ}
    (hθ : 0 < θ) (hroot : θ ^ (d + e) = (θ + 1) ^ d) :
    Irrational θ := by
  sorry

/-- Absence of vertical `ℂ`-lines `k = c` on `C_{d,e}`. -/
theorem shift_curve_no_vertical_line {d e : ℕ} (he : 1 ≤ e) (c : ℂ) :
    ¬ ∀ m : ℂ, shiftPolyC d e m c = 0 := by
  sorry

/-- Absence of sloped `ℂ`-lines `m = θ * k + α` on `C_{d,e}`. -/
theorem shift_curve_no_sloped_line {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (θ α : ℂ) :
    ¬ ∀ k : ℂ, shiftPolyC d e (θ * k + α) k = 0 := by
  sorry

/-- Absence of non-constant complex polynomial parametrizations `(m(u), k(u))` on `C_{d,e}`
(`d, e ≥ 1`). -/
theorem shift_curve_no_polynomial_parametrization {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (m k : ℂ[X]) (hnc : m.natDegree ≠ 0 ∨ k.natDegree ≠ 0) :
    ¬ ∀ u : ℂ, shiftPolyC d e (eval u m) (eval u k) = 0 := by
  sorry

/-- On every diagonal shift `d = e = g ≥ 1`, the positive slope root equals `(1 + √5) / 2`. -/
theorem slope_root_diag_eq_goldenRatio {g : ℕ} (hg : 1 ≤ g) {θ : ℝ}
    (hθ : 0 < θ) (hroot : θ ^ (g + g) = (θ + 1) ^ g) :
    θ = (1 + Real.sqrt 5) / 2 := by
  sorry

/-- Quadratic slope degree dichotomy `[ℚ(θ_{d,e}) : ℚ] ≤ 2 ↔ d = e`. -/
theorem slope_root_quadratic_iff_diag {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {θ : ℝ}
    (hθ : 0 < θ) (hroot : θ ^ (d + e) = (θ + 1) ^ d) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℝ)) ≤ 2 ↔ d = e := by
  sorry

/-- Monic integer quadratic dichotomy for `θ_{d,e}`. -/
theorem slope_root_quadratic_iff_eq {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {θ : ℝ}
    (hθ : 0 < θ) (hroot : θ ^ (d + e) = (θ + 1) ^ d) :
    (∃ b c : ℤ, θ ^ 2 + (b : ℝ) * θ + (c : ℝ) = 0) ↔ d = e := by
  sorry

/-- Off-diagonal degree lower bound `[ℚ(θ_{d,e}) : ℚ] ≥ 3` for all `d ≠ e`. -/
theorem slope_root_three_le_finrank_of_ne {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hne : d ≠ e)
    {θ : ℝ} (hθ : 0 < θ) (hroot : θ ^ (d + e) = (θ + 1) ^ d) :
    3 ≤ Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℝ)) := by
  sorry

/-! ## Section 3: Explicit Siegel-Free Diagonal Runge Invariant, Finiteness, & `2 ≤ g ≤ 10` Emptiness -/

/-- Exact `g = 1` Pell equivalence `W 1 m k = 0 ↔ IsShiftSolution 1 1 m k` for `1 ≤ k`, `2 ≤ m`. -/
theorem W_one_eq_zero_iff_shift_1_1 {m k : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    W 1 (m : ℤ) (k : ℤ) = 0 ↔ IsShiftSolution 1 1 m k := by
  sorry

/-- Uniform fractional gap of at least `1/4` separating `L_g` from `wHi g` across all `g : ℕ`
(gap `1` at `g = 1` and `1/4` at `g = 2`). -/
theorem twelve_mul_wLo_le_and_wHi_gap (g : ℕ) :
    12 * wLo g ≤ numLg g ∧ numLg g + 3 ≤ 12 * wHi g := by
  sorry

/-- Explicit Siegel-free diagonal Runge cutoff: no solution exists for `g ≥ 2` with `k ≥ 5 g^3` or `m ≥ 16 g^3`. -/
theorem diagonal_runge_no_solution_above_cutoff {g m k : ℕ} (hg : 2 ≤ g)
    (hge : 5 * g ^ 3 ≤ k ∨ 16 * g ^ 3 ≤ m) :
    ¬ IsShiftSolution g g m k := by
  sorry

/-- Unconditional Siegel-free finiteness of every diagonal shift `(g, g)` for `g ≥ 2`. -/
theorem diagonal_runge_finite_all_g {g : ℕ} (hg : 2 ≤ g) :
    { p : ℕ × ℕ | IsShiftSolution g g p.1 p.2 }.Finite := by
  sorry

/-- Exact diagonal infinitude characterization for `g ≥ 1`: `(g, g)` has infinitely many solutions iff `g = 1`. -/
theorem diagonal_shift_infinite_iff_eq_one {g : ℕ} (hg : 1 ≤ g) :
    { p : ℕ × ℕ | IsShiftSolution g g p.1 p.2 }.Infinite ↔ g = 1 := by
  sorry

/-- Uniqueness of `(1, 1)` among all fixed shifts `(d, e) ≥ (1, 1)` with quadratic asymptotic slope (`[ℚ(θ) : ℚ] ≤ 2`) that admit infinitely many positive-integer shift solutions. -/
theorem unique_quadratic_slope_infinite_shift_root {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ((∃ θ : ℝ, 0 < θ ∧ θ ^ (d + e) = (θ + 1) ^ d ∧
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℝ)) ≤ 2) ∧
      { p : ℕ × ℕ | IsShiftSolution d e p.1 p.2 }.Infinite) ↔
    (d = 1 ∧ e = 1) := by
  sorry

/-- Complete zero-solution emptiness on the diagonal shifts `2 ≤ g ≤ 10`. -/
theorem diagonal_shift_empty_2_to_10 {g m k : ℕ} (hg2 : 2 ≤ g) (hg10 : g ≤ 10) :
    ¬ IsShiftSolution g g m k := by
  sorry

/-- All-`g` degree-jump column exclusion: `¬ IsShiftSolution g g m k` for `g ≥ (k + 1) * 2 ^ k - k`. -/
theorem diagonal_col_empty_of_degree_jump {g k m : ℕ} (hk : 1 ≤ k)
    (hg : (k + 1) * 2 ^ k - k ≤ g) :
    ¬ IsShiftSolution g g m k := by
  sorry

/-- All-`g ≥ 2` exclusion of admissible diagonal shift solutions in column `k = 1`
(`¬ IsShiftSolution g g m 1`, requiring `m ≥ 2g`). -/
theorem diagonal_col1_empty_all_g {g m : ℕ} (hg : 2 ≤ g) :
    ¬ IsShiftSolution g g m 1 := by
  sorry

/-- All-`g ≥ 2` exclusion of admissible diagonal shift solutions in column `k = 2`
(`¬ IsShiftSolution g g m 2`, requiring `m ≥ 2g`). -/
theorem diagonal_col2_empty_all_g {g m : ℕ} (hg : 2 ≤ g) :
    ¬ IsShiftSolution g g m 2 := by
  sorry

/-! ## Section 4: Curve Smoothness `X_{k,2}`, `X_{k,3}`, Growth Barrier, & Lucas Exclusions -/

/-- Every complex critical point of `fallingPoly ℂ k` (`k ≥ 2`) is real and lies in `(j, j + 1)`. -/
theorem complex_crit_fallingPoly_real_interval {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : eval z (derivative (fallingPoly ℂ k)) = 0) :
    ∃ (j : ℕ) (ξ : ℝ), j + 1 < k ∧ (j : ℝ) < ξ ∧ ξ < (j : ℝ) + 1 ∧ z = (ξ : ℂ) := by
  sorry

/-- Strict Rolle critical-value bound `|P_k(x)| < (k - 1)! / 4` on every gap `(j, j + 1)` between successive roots (`j + 1 < k`, `k ≥ 3`). -/
theorem fallingEvalR_abs_lt_of_mem_Ioo {k j : ℕ} (hk : 3 ≤ k) (hj : j + 1 < k)
    {x : ℝ} (hlo : (j : ℝ) < x) (hhi : x < (j : ℝ) + 1) :
    |fallingEvalR k x| < ((k - 1).factorial : ℝ) / 4 := by
  sorry

/-- Unconditional affine smoothness of `X_{k,2}` in `𝔸²(ℂ)` for all `k ≥ 3`. -/
theorem X_k_2_affine_smooth {k : ℕ} (hk : 3 ≤ k) (x n : ℂ)
    (hcurve : (2 * x - 1) ^ 2 * (k.factorial : ℂ) =
      8 * eval n (fallingPoly ℂ k) + (k.factorial : ℂ)) :
    4 * (2 * x - 1) * (k.factorial : ℂ) ≠ 0 ∨
      -8 * eval n (derivative (fallingPoly ℂ k)) ≠ 0 := by
  sorry

/-- Unconditional affine smoothness of `X_{k,3}` in `𝔸²(ℂ)` for all `k ≥ 4`. -/
theorem X_k_3_affine_smooth {k : ℕ} (hk : 4 ≤ k) (x n : ℂ)
    (hcurve : ((x - 1) ^ 3 - (x - 1)) * (k.factorial : ℂ) =
      6 * eval n (fallingPoly ℂ k)) :
    (3 * (x - 1) ^ 2 - 1) * (k.factorial : ℂ) ≠ 0 ∨
      -6 * eval n (derivative (fallingPoly ℂ k)) ≠ 0 := by
  sorry

/-- Proposition 20 (Squarefreeness): `8 * P_k(X) + k! ∈ ℂ[X]` is squarefree for every `k ≥ 3`. -/
theorem squarefree_eight_mul_fallingPoly_add_factorial {k : ℕ} (hk : 3 ≤ k) :
    Squarefree ((8 : ℂ[X]) * fallingPoly ℂ k + C (k.factorial : ℂ)) := by
  sorry

/-- Proposition 20 (Geometric Irreducibility of `X_{k,2}`): `Y ^ 2 - ((8 / k!) * P_k(X) + 1)`
is irreducible in `ℂ[X][Y]` for every `k ≥ 3`. -/
theorem X_k_2_irreducible_over_polyC {k : ℕ} (hk : 3 ≤ k) :
    Irreducible (X ^ 2 - C (C (8 / (k.factorial : ℂ)) * fallingPoly ℂ k + 1) : ℂ[X][X]) := by
  sorry

/-- Proposition 21 (No Cubic Polynomial Section): no `h ∈ ℂ[X]` satisfies
`(h ^ 3 - h) * k! = 6 * P_k(X)` for `k ≥ 4`. -/
theorem no_poly_cubic_eq_fallingPoly {k : ℕ} (hk : 4 ≤ k) (h : ℂ[X]) :
    (h ^ 3 - h) * C (k.factorial : ℂ) ≠ (6 : ℂ[X]) * fallingPoly ℂ k := by
  sorry

/-- Proposition 21 (Geometric Irreducibility of `X_{k,3}`): `Y ^ 3 - Y - (6 / k!) * P_k(X)`
is irreducible in `ℂ[X][Y]` for every `k ≥ 4`. -/
theorem X_k_3_irreducible_over_polyC {k : ℕ} (hk : 4 ≤ k) :
    Irreducible (X ^ 3 - X - C (C (6 / (k.factorial : ℂ)) * fallingPoly ℂ k) : ℂ[X][X]) := by
  sorry

/-- Doubly-exponential growth lower bound `2 ^ pellK j < C(pellM j + pellK j, pellK j)`. -/
theorem two_pow_lt_pell_binom {j : ℕ} (hj : 1 ≤ j) :
    2 ^ pellK j < Nat.choose (pellM j + pellK j) (pellK j) := by
  sorry

/-- Doubly-exponential growth barrier: any exponentially bounded sequence (`x j ≤ C * A ^ j`) hits the Fibonacci–Pell binomial value `C(pellM j + pellK j, pellK j)` in column `r` finitely often. -/
theorem no_exp_bounded_col_hit_pell (r : ℕ) {x : ℕ → ℕ} {C A : ℕ}
    (hbd : ∀ j : ℕ, x j ≤ C * A ^ j) :
    { j : ℕ | 1 ≤ j ∧ Nat.choose (x j) r = Nat.choose (pellM j + pellK j) (pellK j) }.Finite := by
  sorry

/-- General finite-field Frobenius/Bézout root-exclusion soundness over `𝔽_p`:
`u * f + v * (X ^ p - X) = 1` in `(ZMod p)[X]` implies `f` has no root in `ZMod p`. -/
theorem no_root_mod_prime_of_frobenius_bezout {p : ℕ} [Fact p.Prime]
    {f u v : Polynomial (ZMod p)}
    (hbez : u * f + v * (X ^ p - X) = 1) (x : ZMod p) :
    eval x f ≠ 0 := by
  sorry

/-- Unconditional carry-first Lucas exclusions of columns `2 ≤ r ≤ 6` for `2 ≤ i ≤ 14` (`65` contiguous pairs). -/
theorem pell_binom_not_col2_to_col6_le_14 {i r : ℕ} (hi2 : 2 ≤ i) (hi14 : i ≤ 14)
    (hr2 : 2 ≤ r) (hr6 : r ≤ 6) (x : ℕ) :
    Nat.choose (pellM i + pellK i) (pellK i) ≠ Nat.choose x r := by
  sorry

/-- Extended carry-first Lucas exclusions for the `27` listed pairs in `15 ≤ i ≤ 75`, `2 ≤ r ≤ 6`,
each with a recorded witness prime `p ≤ 500` (`92` pure-kernel pairs total together with `2 ≤ i ≤ 14`). -/
theorem pell_binom_not_col2_to_col6_ext_le_500 {i r : ℕ}
    (hmem : (i, r) ∈ [ (16, 2), (16, 4), (16, 5), (17, 3), (17, 4), (17, 5), (17, 6),
      (19, 3), (19, 6), (20, 2), (20, 3), (20, 4), (20, 6),
      (21, 2), (21, 3), (21, 4), (21, 6), (22, 2), (22, 4), (22, 5),
      (23, 3), (23, 4), (23, 5), (23, 6), (27, 2), (27, 4), (27, 6) ])
    (x : ℕ) :
    Nat.choose (pellM i + pellK i) (pellK i) ≠ Nat.choose x r := by
  sorry

/-! ## Section 5: `ℤ[√3]` Descent to `10^{100}`, `N(t) ≤ 6` Multiplicity Cap, & Archimedean Rigidity -/

/-- Exact integer square test for column `k = 2`. -/
theorem col2_iff_sq {n t : ℕ} (hn : 2 ≤ n) :
    Nat.choose n 2 = t ↔ (2 * n - 1) ^ 2 = 8 * t + 1 := by
  sorry

/-- Exact falling-cubic test for column `k = 3`. -/
theorem col3_iff_falling {n t : ℕ} (hn : 3 ≤ n) :
    Nat.choose n 3 = t ↔ n * (n - 1) * (n - 2) = 6 * t := by
  sorry

/-- Exact double-square test for column `k = 4`. -/
theorem col4_iff_double_sq {n t : ℕ} (hn : 4 ≤ n) :
    Nat.choose n 4 = t ↔
      ∃ u : ℕ, u ^ 2 = 24 * t + 1 ∧ (2 * n - 3) ^ 2 = 4 * u + 5 := by
  sorry

/-- Left-half column bound `k ≤ 51` whenever `C(n, k) ≤ 10 ^ 30`. -/
theorem col_le_51_of_choose_le_10_pow_30 {n k : ℕ} (hkn : 2 * k ≤ n)
    (hch : Nat.choose n k ≤ 10 ^ 30) :
    k ≤ 51 := by
  sorry

/-- Pigeonhole left-half reduction: `7 ≤ binomMult t` forces three distinct left-half columns `2 ≤ k₁ < k₂ < k₃`. -/
theorem three_left_cols_of_binomMult_ge_seven {t : ℕ} (h7 : 7 ≤ binomMult t) :
    ∃ k₁ k₂ k₃ n₁ n₂ n₃ : ℕ,
      2 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      2 * k₁ ≤ n₁ ∧ 2 * k₂ ≤ n₂ ∧ 2 * k₃ ≤ n₃ ∧
      Nat.choose n₁ k₁ = t ∧ Nat.choose n₂ k₂ = t ∧ Nat.choose n₃ k₃ = t := by
  sorry

/-- Complete elementary `ℤ[√3]` descent for `u^2 - 3 * s^2 = -2`. -/
theorem pell24_complete {u s : ℕ} (hu : 1 ≤ u) (hs : 1 ≤ s)
    (hpell : (u : ℤ) ^ 2 - 3 * (s : ℤ) ^ 2 = -2) :
    ∃ m : ℕ, pell24Pair m = (u, s) := by
  sorry

/-- Unconditional uniqueness of `(x, z, t) = (21, 10, 210)` for left-half `C(x, 2) = C(z, 4)` with `x ≥ 4`, `z ≥ 8`, and `t ≤ 10 ^ 100`. -/
theorem col2_eq_col4_unique_le_10_pow_100 {x z t : ℕ} (hx : 4 ≤ x) (hz : 8 ≤ z)
    (hc2 : Nat.choose x 2 = t) (hc4 : Nat.choose z 4 = t) (ht : t ≤ 10 ^ 100) :
    x = 21 ∧ z = 10 ∧ t = 210 := by
  sorry

/-- Unconditional absence of any left-half `(2, 3, 4)` binomial triple with `x ≥ 4`, `y ≥ 6`, `z ≥ 8`, and `t ≤ 10 ^ 100`. -/
theorem no_col234_triple_up_to_10_pow_100 {x y z t : ℕ}
    (hx : 4 ≤ x) (hy : 6 ≤ y) (hz : 8 ≤ z) (ht : t ≤ 10 ^ 100) :
    ¬ (Nat.choose x 2 = t ∧ Nat.choose y 3 = t ∧ Nat.choose z 4 = t) := by
  sorry

/-- Unconditional pure-kernel multiplicity cap `N(t) ≤ 6` for `2 ≤ t ≤ 10 ^ 6` (`t ≠ 3003`). -/
theorem binomMult_le_six_of_le_million {t : ℕ} (ht2 : 2 ≤ t) (hne : t ≠ 3003)
    (ht : t ≤ 10 ^ 6) :
    binomMult t ≤ 6 := by
  sorry

/-- Unconditional pure-kernel uniqueness of `3003` with `N(t) ≥ 7` across `[2, 10 ^ 6]`. -/
theorem unique_mult_ge_seven_le_million {t : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ 10 ^ 6) :
    7 ≤ binomMult t ↔ t = 3003 := by
  sorry

/-- Multiplicity cap `N(t) ≤ 6` on `[2, 10 ^ 30] \ {3003}` from the external `k ≥ 5` box census `HighColCensus10Pow30`. -/
theorem binomMult_le_six_to_10_pow_30 (hcert : HighColCensus10Pow30) :
    ∀ t : ℕ, 2 ≤ t → t ≠ 3003 → t ≤ 10 ^ 30 → binomMult t ≤ 6 := by
  sorry

/-- Uniqueness of `3003` with `N(t) ≥ 7` on `[2, 10 ^ 30]` from `HighColCensus10Pow30`. -/
theorem unique_mult_ge_seven_to_10_pow_30 (hcert : HighColCensus10Pow30) {t : ℕ}
    (ht2 : 2 ≤ t) (ht : t ≤ 10 ^ 30) :
    7 ≤ binomMult t ↔ t = 3003 := by
  sorry

/-- Explicit all-`t` archimedean row-drop and two-sided polynomial shift sandwich. -/
theorem prong3_archimedean_shift_sandwich {n₁ k₁ n₂ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk12 : k₁ < k₂) (hn₂ : 2 * k₂ ≤ n₂)
    (hch : Nat.choose n₁ k₁ = Nat.choose n₂ k₂) :
    n₂ < n₁ ∧
      (n₂ - k₂ + 1) ^ ((n₁ - n₂) + (k₂ - k₁)) ≤ n₁ ^ (n₁ - n₂) * k₂ ^ (k₂ - k₁) ∧
      (n₂ + 1) ^ (n₁ - n₂) * (k₁ + 1) ^ (k₂ - k₁) ≤ (n₁ - k₁) ^ ((n₁ - n₂) + (k₂ - k₁)) := by
  sorry

/-- Cleared-power superlinear row blow-up inequality `(III)` across unequal left-half columns. -/
theorem prong3_superlinear_row_blowup {n₁ k₁ n₂ k₂ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk12 : k₁ < k₂) (hn₂ : 2 * k₂ ≤ n₂)
    (hch : Nat.choose n₁ k₁ = Nat.choose n₂ k₂) :
    ((2 ^ k₁ * k₁.factorial : ℕ) : ℤ) ^ 2 * (n₂ : ℤ) ^ (2 * k₂) <
      (2 : ℤ) ^ k₂ * (k₂.factorial : ℤ) ^ 2 * (2 * (n₁ : ℤ) - ((k₁ : ℤ) - 1)) ^ (2 * k₁) := by
  sorry

end SingmasterMultiplicity
