module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod

/-!
# Palomar Challenge: Lower Bound `C_3b ≥ log₂(2√3)` on the Kakeya Sum–Difference Constant

Formalization of `teorth/optimizationproblems` constant `3b` (`C_3b = SD({0, 1, ∞}; -1)`),
proving the lower bound

  `C_3b ≥ Real.log (2 * Real.sqrt 3) / Real.log 2 = 1 + (Real.log 3) / (2 * Real.log 2) ≈ 1.79248125...`

together with non-degeneracy (`Nonempty`, `BddBelow`) and the explicit rational lower bounds
`17924812 / 10000000 < C_3b` and `177898884 / 100000000 < C_3b`.
-/

@[expose] public section

namespace C3bKakeya

/-- Partial sumset `A +_E B := {a + b | (a, b) ∈ E}`. -/
def graphSum {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) : Finset G :=
  E.image (fun p => p.1 + p.2)

/-- Partial difference set `A -_E B := {a - b | (a, b) ∈ E}`. -/
def graphDiff {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) : Finset G :=
  E.image (fun p => p.1 - p.2)

/-- A real number `c` is an admissible Kakeya sum–difference exponent (`teorth/optimizationproblems`
constant `3b`) if `|A -_E B| ≤ max(|A|, |B|, |A +_E B|)^c` for all finite `A, B ⊂ ℝ` and `E ⊆ A × B`. -/
def IsAdmissibleKakeyaExp (c : ℝ) : Prop :=
  ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
    E ⊆ A ×ˢ B →
    ((graphDiff E).card : ℝ) ≤
      (max (A.card : ℝ) (max (B.card : ℝ) ((graphSum E).card : ℝ))) ^ c

/-- The Kakeya sum–difference constant `C_3b = SD({0, 1, ∞}; -1)`: infimum of all admissible
exponents `c` for finite subsets of `ℝ`. -/
noncomputable def C_3b : ℝ :=
  sInf {c : ℝ | IsAdmissibleKakeyaExp c}

/-- Principal statement for the lower bound on `C_3b`. -/
abbrev TargetStatement : Prop :=
  (∀ c : ℝ, IsAdmissibleKakeyaExp c →
    Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ c) ∧
  {c : ℝ | IsAdmissibleKakeyaExp c}.Nonempty ∧
  BddBelow {c : ℝ | IsAdmissibleKakeyaExp c} ∧
  Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ C_3b ∧
  (17924812 : ℝ) / 10000000 < C_3b ∧
  (177898884 : ℝ) / 100000000 < C_3b

/-- Target theorem. -/
theorem c3b_kakeya_lower_bound : TargetStatement := by
  sorry

end C3bKakeya
