module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod

/-!
# Challenge: All-Abelian-Groups Upper Bound on `C_3b`

Formalization of `teorth/optimizationproblems` constant `3b` (the Kakeya-type sum–difference
constant `C_3b = SD({0, 1, ∞}; -1)`), strictly improving the prior unstarred upper bound
`209357544569848128 / 114631769327023765 = 1.8263483657...` (`[F2026]`, without 2-torsion, using
non-Shannon inequalities) and its all-abelian-groups bound
`10304335425987192362 / 5641833174538280329 = 1.8264161855...` (`< 1.82641619`) to the exact
rational bound proved via Shannon inequalities on an extended conditional-copy system, without
assuming the absence of 2-torsion:

  `|A -_E B| ≤ |A|^(156/227) * |B|^(144/227) * |A +_E B|^(114/227)`
  `C_3b ≤ 414 / 227 = 1.8237885462555... < 1.823789 < 1.8263483657...`

valid in every abelian group `G : Type` with `[AddCommGroup G]` (including `ℝ`, `ℤ`, and `𝔽₂ⁿ`).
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

/-- Principal statement:
1. Universal all-abelian-groups weighted partial sum–difference inequality
   `|A -_E B| ≤ |A|^(156/227) * |B|^(144/227) * |A +_E B|^(114/227)`;
2. Universal all-abelian-groups unweighted Kakeya bound with exponent `414 / 227`;
3. Non-degeneracy (`BddBelow`, `1 ≤ C_3b`) and exact rational upper bound
   `C_3b ≤ 414 / 227 < 1823789 / 1000000 < 209357544569848128 / 114631769327023765`. -/
abbrev TargetStatement : Prop :=
  (∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (E : Finset (G × G)),
    E ⊆ A ×ˢ B →
    ((graphDiff E).card : ℝ) ≤
      (A.card : ℝ) ^ ((156 : ℝ) / 227) *
      (B.card : ℝ) ^ ((144 : ℝ) / 227) *
      ((graphSum E).card : ℝ) ^ ((114 : ℝ) / 227)) ∧
  (∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (E : Finset (G × G)),
    E ⊆ A ×ˢ B →
    ((graphDiff E).card : ℝ) ≤
      (max (A.card : ℝ) (max (B.card : ℝ) ((graphSum E).card : ℝ))) ^ ((414 : ℝ) / 227)) ∧
  BddBelow {c : ℝ | IsAdmissibleKakeyaExp c} ∧
  (1 : ℝ) ≤ C_3b ∧
  C_3b ≤ (414 : ℝ) / 227 ∧
  C_3b < (1823789 : ℝ) / 1000000 ∧
  C_3b < (209357544569848128 : ℝ) / (114631769327023765 : ℝ)

/-- Target theorem stating the upper bound on `C_3b`. -/
theorem c3b_kakeya_upper_bound : TargetStatement := by
  sorry

end C3bKakeya
