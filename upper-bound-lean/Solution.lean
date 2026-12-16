module

public import C3bKakeya.CertData
public import C3bKakeya.Soundness


@[expose] public section

namespace C3bKakeya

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

theorem c3b_weighted_all_groups {G : Type} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((graphDiff E).card : ℝ) ≤
      (A.card : ℝ) ^ ((156 : ℝ) / 227) *
      (B.card : ℝ) ^ ((144 : ℝ) / 227) *
      ((graphSum E).card : ℝ) ^ ((114 : ℝ) / 227) := by
  have h := card_graphDiff_le_of_cert c3bCertData c3bCertData_valid (by decide) A B E hE
  simpa [c3bCertData] using h

theorem c3b_unweighted_all_groups {G : Type} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((graphDiff E).card : ℝ) ≤
      (max (A.card : ℝ) (max (B.card : ℝ) ((graphSum E).card : ℝ))) ^ ((414 : ℝ) / 227) := by
  have hw := c3b_weighted_all_groups A B E hE
  set M : ℝ := max (A.card : ℝ) (max (B.card : ℝ) ((graphSum E).card : ℝ))
  have hA_le : (A.card : ℝ) ≤ M := le_max_left _ _
  have hB_le : (B.card : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hS_le : ((graphSum E).card : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg A.card) hA_le
  have h1 : (A.card : ℝ) ^ ((156 : ℝ) / 227) ≤ M ^ ((156 : ℝ) / 227) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by norm_num)
  have h2 : (B.card : ℝ) ^ ((144 : ℝ) / 227) ≤ M ^ ((144 : ℝ) / 227) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hB_le (by norm_num)
  have h3 : ((graphSum E).card : ℝ) ^ ((114 : ℝ) / 227) ≤ M ^ ((114 : ℝ) / 227) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hS_le (by norm_num)
  have hprod :
      (A.card : ℝ) ^ ((156 : ℝ) / 227) * (B.card : ℝ) ^ ((144 : ℝ) / 227) *
        ((graphSum E).card : ℝ) ^ ((114 : ℝ) / 227) ≤
      M ^ ((156 : ℝ) / 227) * M ^ ((144 : ℝ) / 227) * M ^ ((114 : ℝ) / 227) := by
    have h12 := mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hM_nn _)
    exact mul_le_mul h12 h3 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (Real.rpow_nonneg hM_nn _) (Real.rpow_nonneg hM_nn _))
  have hcombine : M ^ ((156 : ℝ) / 227) * M ^ ((144 : ℝ) / 227) * M ^ ((114 : ℝ) / 227) =
      M ^ ((414 : ℝ) / 227) := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · rw [← hM0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
          Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; ring
    · rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos]; congr 1; norm_num
  exact hw.trans (hprod.trans (le_of_eq hcombine))

private lemma one_le_of_isAdmissible {c : ℝ} (hc : IsAdmissibleKakeyaExp c) : (1 : ℝ) ≤ c := by
  let A : Finset ℝ := {0, 1}
  let B : Finset ℝ := {0}
  let E : Finset (ℝ × ℝ) := {(0, 0), (1, 0)}
  have hE : E ⊆ A ×ˢ B := by
    intro p hp
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [A, B]
  have h := hc A B E hE
  have hA : A.card = 2 := Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)
  have hB : B.card = 1 := Finset.card_singleton 0
  have hD : (graphDiff E).card = 2 := by
    have : graphDiff E = {0, 1} := by ext x; simp [graphDiff, E]
    rw [this]; exact Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)
  have hS : (graphSum E).card = 2 := by
    have : graphSum E = {0, 1} := by ext x; simp [graphSum, E]
    rw [this]; exact Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)
  rw [hA, hB, hD, hS] at h
  norm_num at h
  have hlog : Real.log 2 ≤ c * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

theorem c3b_kakeya_upper_bound : TargetStatement := by
  have hbdd : BddBelow {c : ℝ | IsAdmissibleKakeyaExp c} :=
    ⟨1, fun c hc => one_le_of_isAdmissible hc⟩
  have hadm : IsAdmissibleKakeyaExp ((414 : ℝ) / 227) :=
    fun A B E hE => c3b_unweighted_all_groups A B E hE
  have hne : {c : ℝ | IsAdmissibleKakeyaExp c}.Nonempty := ⟨(414 : ℝ) / 227, hadm⟩
  have h1le : (1 : ℝ) ≤ C_3b := le_csInf hne (fun c hc => one_le_of_isAdmissible hc)
  have hle : C_3b ≤ (414 : ℝ) / 227 := csInf_le hbdd hadm
  refine ⟨fun A B E hE => c3b_weighted_all_groups A B E hE,
          fun A B E hE => c3b_unweighted_all_groups A B E hE,
          hbdd, h1le, hle, ?_, ?_⟩
  · linarith
  · linarith

end C3bKakeya
