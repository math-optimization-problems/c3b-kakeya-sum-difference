module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
import C3bLower.GaussianLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


@[expose] public section

namespace C3bKakeya

def graphSum {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) : Finset G :=
  E.image (fun p => p.1 + p.2)

def graphDiff {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) : Finset G :=
  E.image (fun p => p.1 - p.2)

def IsAdmissibleKakeyaExp (c : ℝ) : Prop :=
  ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
    E ⊆ A ×ˢ B →
    ((graphDiff E).card : ℝ) ≤
      (max (A.card : ℝ) (max (B.card : ℝ) ((graphSum E).card : ℝ))) ^ c

noncomputable def C_3b : ℝ :=
  sInf {c : ℝ | IsAdmissibleKakeyaExp c}

abbrev TargetStatement : Prop :=
  (∀ c : ℝ, IsAdmissibleKakeyaExp c →
    Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ c) ∧
  {c : ℝ | IsAdmissibleKakeyaExp c}.Nonempty ∧
  BddBelow {c : ℝ | IsAdmissibleKakeyaExp c} ∧
  Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ C_3b ∧
  (17924812 : ℝ) / 10000000 < C_3b ∧
  (177898884 : ℝ) / 100000000 < C_3b

private lemma rational_lt_log2_two_sqrt_three :
    (17924812 : ℝ) / 10000000 < Real.log (2 * Real.sqrt 3) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpow : (2 : ℝ) ^ (1054 : ℕ) < (3 : ℝ) ^ (665 : ℕ) := by
    have h2 : (2 : ℝ) ^ (1054 : ℕ) = ((2 : ℝ) ^ (210 : ℕ)) ^ (5 : ℕ) * (2 : ℝ) ^ (4 : ℕ) := by
      rw [← pow_mul, ← pow_add]
    have h3 : (3 : ℝ) ^ (665 : ℕ) = ((3 : ℝ) ^ (133 : ℕ)) ^ (5 : ℕ) := by
      rw [← pow_mul]
    rw [h2, h3]; norm_num
  have hlog_pow : Real.log ((2 : ℝ) ^ (1054 : ℕ)) < Real.log ((3 : ℝ) ^ (665 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hlog_prod : Real.log (2 * Real.sqrt 3) = Real.log 2 + Real.log 3 / 2 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [lt_div_iff₀ hlog2, hlog_prod]
  push_cast at hlog_pow
  linarith

theorem c3b_kakeya_lower_bound : TargetStatement := by
  have hall : ∀ c : ℝ, IsAdmissibleKakeyaExp c → Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ c :=
    fun _ hc => C3bLower.kakeya_lower_bound_all hc
  have hne : {c : ℝ | IsAdmissibleKakeyaExp c}.Nonempty :=
    ⟨2, C3bLower.two_admissible_kakeya⟩
  have hbdd : BddBelow {c : ℝ | IsAdmissibleKakeyaExp c} :=
    ⟨Real.log (2 * Real.sqrt 3) / Real.log 2, fun c hc => hall c hc⟩
  have hC3b : Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ C_3b :=
    le_csInf hne (fun c hc => hall c hc)
  have hdec : (17924812 : ℝ) / 10000000 < C_3b :=
    lt_of_lt_of_le rational_lt_log2_two_sqrt_three hC3b
  have hmi : (177898884 : ℝ) / 100000000 < C_3b :=
    lt_trans (by norm_num : (177898884 : ℝ) / 100000000 < (17924812 : ℝ) / 10000000) hdec
  exact ⟨hall, hne, hbdd, hC3b, hdec, hmi⟩

end C3bKakeya
