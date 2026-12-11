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
# Shared Specification Definitions for `SingmasterMultiplicity`

Declares the 15 primary mathematical definitions verbatim from `Challenge.lean` under the exact
same public imports, options, namespace, and declaration order so that every kernel constant and
auxiliary matcher matches `Challenge.lean` identically under Palomar Comparator.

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

end SingmasterMultiplicity
