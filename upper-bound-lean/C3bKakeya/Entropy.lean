module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators


@[expose] public section

open scoped BigOperators Pointwise Classical
open Finset

namespace C3bKakeya

structure FinProb (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_eq_one : ∑ ω, p ω = 1

namespace FinProb

variable {Ω Ω₁ Ω₂ α β γ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

noncomputable def mass (μ : FinProb Ω) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ.p ω

noncomputable def H (μ : FinProb Ω) (X : Ω → α) : ℝ :=
  ∑ a ∈ Finset.univ.image X, Real.negMulLog (mass μ X a)

def SameLaw (μ₁ : FinProb Ω₁) (X₁ : Ω₁ → α) (μ₂ : FinProb Ω₂) (X₂ : Ω₂ → α) : Prop :=
  ∀ a : α, mass μ₁ X₁ a = mass μ₂ X₂ a

lemma mass_eq_sum_ite (μ : FinProb Ω) (X : Ω → α) (a : α) :
    mass μ X a = ∑ ω : Ω, if X ω = a then μ.p ω else 0 :=
  Finset.sum_filter _ _

lemma mass_nonneg (μ : FinProb Ω) (X : Ω → α) (a : α) : 0 ≤ mass μ X a :=
  Finset.sum_nonneg fun ω _ => μ.nonneg ω

lemma mass_eq_zero_of_forall (μ : FinProb Ω) (X : Ω → α) (a : α)
    (h : ∀ ω, X ω = a → μ.p ω = 0) : mass μ X a = 0 :=
  Finset.sum_eq_zero fun ω hω => h ω (Finset.mem_filter.mp hω).2

lemma mass_pos_iff (μ : FinProb Ω) (X : Ω → α) (a : α) :
    0 < mass μ X a ↔ ∃ ω, X ω = a ∧ 0 < μ.p ω := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hz : mass μ X a = 0 := mass_eq_zero_of_forall μ X a fun ω hω =>
      le_antisymm (hno ω hω) (μ.nonneg ω)
    linarith
  · rintro ⟨ω, rfl, hω⟩
    have hle : μ.p ω ≤ mass μ X (X ω) :=
      Finset.single_le_sum (fun ω' _ => μ.nonneg ω')
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩)
    linarith

lemma mass_le_one (μ : FinProb Ω) (X : Ω → α) (a : α) : mass μ X a ≤ 1 := by
  calc
    mass μ X a ≤ ∑ ω : Ω, μ.p ω :=
      Finset.sum_le_univ_sum_of_nonneg fun ω => μ.nonneg ω
    _ = 1 := μ.sum_eq_one

lemma sum_mass_eq_sum_filter (μ : FinProb Ω) (X : Ω → α) (S : Finset α) :
    ∑ a ∈ S, mass μ X a = ∑ ω ∈ Finset.univ.filter (fun ω => X ω ∈ S), μ.p ω := by
  unfold mass
  have h1 : ∀ a ∈ S,
      ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ.p ω =
      ∑ ω ∈ (Finset.univ.filter (fun ω => X ω ∈ S)).filter (fun ω => X ω = a), μ.p ω := by
    intro a ha
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h ▸ ha, h⟩
    · intro h; exact h.2
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (fun ω hω => (Finset.mem_filter.mp hω).2) _

lemma sum_mass_eq_one_of_superset (μ : FinProb Ω) (X : Ω → α) (S : Finset α)
    (hS : ∀ ω, 0 < μ.p ω → X ω ∈ S) :
    ∑ a ∈ S, mass μ X a = 1 := by
  rw [sum_mass_eq_sum_filter]
  have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => X ω ∈ S), μ.p ω = ∑ ω : Ω, μ.p ω := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro ω _ hnot
    by_contra hne
    have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne)
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hS ω hpos⟩)
  rw [h2, μ.sum_eq_one]

lemma H_eq_sum_of_superset (μ : FinProb Ω) (X : Ω → α) (S : Finset α)
    (hS : ∀ ω, 0 < μ.p ω → X ω ∈ S) :
    H μ X = ∑ a ∈ S, Real.negMulLog (mass μ X a) := by
  let U : Finset α := S ∪ Finset.univ.image X
  have hleft : H μ X = ∑ a ∈ U, Real.negMulLog (mass μ X a) := by
    unfold H
    have hsub : Finset.univ.image X ⊆ U := Finset.subset_union_right
    refine Finset.sum_subset (f := fun a => Real.negMulLog (mass μ X a)) hsub ?_
    intro a _ hnot
    have hz : mass μ X a = 0 := mass_eq_zero_of_forall μ X a fun ω hω => by
      exfalso
      exact hnot (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, hω⟩)
    rw [hz, Real.negMulLog_zero]
  have hright : ∑ a ∈ S, Real.negMulLog (mass μ X a) = ∑ a ∈ U, Real.negMulLog (mass μ X a) := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro a _ hnot
    have hz : mass μ X a = 0 := mass_eq_zero_of_forall μ X a fun ω hω => by
      by_contra hne
      have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne)
      exact hnot (hω ▸ hS ω hpos)
    rw [hz, Real.negMulLog_zero]
  exact hleft.trans hright.symm

lemma H_nonneg (μ : FinProb Ω) (X : Ω → α) : 0 ≤ H μ X :=
  Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (mass_nonneg μ X a) (mass_le_one μ X a)

lemma H_eq_of_same_law {μ₁ : FinProb Ω₁} {X₁ : Ω₁ → α} {μ₂ : FinProb Ω₂} {X₂ : Ω₂ → α}
    (h : SameLaw μ₁ X₁ μ₂ X₂) : H μ₁ X₁ = H μ₂ X₂ := by
  let S : Finset α := Finset.univ.image X₁ ∪ Finset.univ.image X₂
  have h1 : H μ₁ X₁ = ∑ a ∈ S, Real.negMulLog (mass μ₁ X₁ a) :=
    H_eq_sum_of_superset μ₁ X₁ S fun ω _ =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩)
  have h2 : H μ₂ X₂ = ∑ a ∈ S, Real.negMulLog (mass μ₂ X₂ a) :=
    H_eq_sum_of_superset μ₂ X₂ S fun ω _ =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩)
  rw [h1, h2]
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

lemma H_const (μ : FinProb Ω) (c : α) : H μ (fun _ => c) = 0 := by
  rw [H_eq_sum_of_superset μ (fun _ => c) {c} (fun _ _ => Finset.mem_singleton_self c)]
  rw [Finset.sum_singleton]
  have hm : mass μ (fun _ => c) c = 1 := by
    have := sum_mass_eq_one_of_superset μ (fun _ => c) {c} (fun _ _ => Finset.mem_singleton_self c)
    simpa using this
  rw [hm, Real.negMulLog_one]

lemma mass_comp_eq_sum (μ : FinProb Ω) (X : Ω → α) (f : α → β) (S : Finset α)
    (hS : ∀ ω, 0 < μ.p ω → X ω ∈ S) (b : β) :
    mass μ (f ∘ X) b = ∑ a ∈ S.filter (fun a => f a = b), mass μ X a := by
  rw [sum_mass_eq_sum_filter]
  unfold mass
  refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
  · intro ω hω
    rcases Finset.mem_filter.mp hω with ⟨_, hmem⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (Finset.mem_filter.mp hmem).2⟩
  · intro ω hω
    rcases Finset.mem_sdiff.mp hω with ⟨h1, h2⟩
    by_contra hne
    have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne)
    exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω,
      Finset.mem_filter.mpr ⟨hS ω hpos, (Finset.mem_filter.mp h1).2⟩⟩)

lemma sameLaw_comp {μ₁ : FinProb Ω₁} {X₁ : Ω₁ → α} {μ₂ : FinProb Ω₂} {X₂ : Ω₂ → α}
    (h : SameLaw μ₁ X₁ μ₂ X₂) (f : α → β) :
    SameLaw μ₁ (f ∘ X₁) μ₂ (f ∘ X₂) := by
  intro b
  let S : Finset α := Finset.univ.image X₁ ∪ Finset.univ.image X₂
  rw [mass_comp_eq_sum μ₁ X₁ f S (fun ω _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))) b]
  rw [mass_comp_eq_sum μ₂ X₂ f S (fun ω _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))) b]
  exact Finset.sum_congr rfl fun a _ => h a

lemma H_comp_le (μ : FinProb Ω) (X : Ω → α) (f : α → β) :
    H μ (f ∘ X) ≤ H μ X := by
  let SA : Finset α := Finset.univ.image X
  let SB : Finset β := SA.image f
  have hB_eq : H μ (f ∘ X) = ∑ b ∈ SB, Real.negMulLog (mass μ (f ∘ X) b) :=
    H_eq_sum_of_superset μ (f ∘ X) SB fun ω _ =>
      Finset.mem_image_of_mem f (Finset.mem_image_of_mem X (Finset.mem_univ ω))
  have hA_eq : H μ X = ∑ a ∈ SA, Real.negMulLog (mass μ X a) :=
    H_eq_sum_of_superset μ X SA fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ ω)
  have hfib_mass : ∀ b ∈ SB, mass μ (f ∘ X) b = ∑ a ∈ SA.filter (fun a => f a = b), mass μ X a :=
    fun b _ => mass_comp_eq_sum μ X f SA (fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ ω)) b
  have hA_split : ∑ a ∈ SA, Real.negMulLog (mass μ X a) =
      ∑ b ∈ SB, ∑ a ∈ SA.filter (fun a => f a = b), Real.negMulLog (mass μ X a) :=
    (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem f ha) _).symm
  rw [hB_eq, hA_eq, hA_split]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [hfib_mass b hb]
  set mB : ℝ := ∑ a ∈ SA.filter (fun a => f a = b), mass μ X a
  have hmB_eq : Real.negMulLog mB = ∑ a ∈ SA.filter (fun a => f a = b), (- mass μ X a * Real.log mB) := by
    rw [Real.negMulLog, show mB = ∑ a ∈ SA.filter (fun a => f a = b), mass μ X a from rfl]
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  rw [hmB_eq]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Real.negMulLog]
  have hma_nonneg : 0 ≤ mass μ X a := mass_nonneg μ X a
  have hma_le : mass μ X a ≤ mB :=
    Finset.single_le_sum (fun a' _ => mass_nonneg μ X a') ha
  rcases eq_or_lt_of_le hma_nonneg with h0 | hpos
  · rw [← h0]; simp
  · have hlog : Real.log (mass μ X a) ≤ Real.log mB := Real.log_le_log hpos hma_le
    nlinarith

lemma H_le_of_determines (μ : FinProb Ω) (U : Ω → α) (V : Ω → β)
    (hUV : ∀ ω₁ ω₂, 0 < μ.p ω₁ → 0 < μ.p ω₂ → U ω₁ = U ω₂ → V ω₁ = V ω₂) :
    H μ V ≤ H μ U := by
  by_cases hne : ∃ ω₀, 0 < μ.p ω₀
  · obtain ⟨ω₀, _⟩ := hne
    let f : α → β := fun u =>
      if h : ∃ ω, 0 < μ.p ω ∧ U ω = u then V (Classical.choose h) else V ω₀
    have hfU : ∀ ω, 0 < μ.p ω → f (U ω) = V ω := by
      intro ω hpos
      have hex : ∃ ω', 0 < μ.p ω' ∧ U ω' = U ω := ⟨ω, hpos, rfl⟩
      have hdef : f (U ω) = V (Classical.choose hex) := by
        dsimp only [f]; split_ifs; rfl
      rw [hdef]
      have hspec := Classical.choose_spec hex
      exact hUV _ _ hspec.1 hpos hspec.2
    have hsame : SameLaw μ V μ (f ∘ U) := by
      intro v
      unfold mass
      refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
      · intro ω hω hnot
        have hv : V ω = v := (Finset.mem_filter.mp hω).2
        by_contra hne0
        have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne0)
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, by
          change f (U ω) = v; rw [hfU ω hpos, hv]⟩)
      · intro ω hω hnot
        have hv : f (U ω) = v := (Finset.mem_filter.mp hω).2
        by_contra hne0
        have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne0)
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (hfU ω hpos) ▸ hv⟩)
    rw [H_eq_of_same_law hsame]
    exact H_comp_le μ U f
  · push Not at hne
    have hz : ∑ ω : Ω, μ.p ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (hne ω) (μ.nonneg ω)
    linarith [μ.sum_eq_one]

lemma H_eq_of_same_partition (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β)
    (hpart : ∀ ω₁ ω₂, 0 < μ.p ω₁ → 0 < μ.p ω₂ → (X ω₁ = X ω₂ ↔ Y ω₁ = Y ω₂)) :
    H μ X = H μ Y :=
  le_antisymm
    (H_le_of_determines μ Y X fun ω₁ ω₂ h1 h2 => (hpart ω₁ ω₂ h1 h2).mpr)
    (H_le_of_determines μ X Y fun ω₁ ω₂ h1 h2 => (hpart ω₁ ω₂ h1 h2).mp)

lemma H_le_log_card (μ : FinProb Ω) (X : Ω → α)
    (S : Finset α) (hS : S.Nonempty) (hsupp : ∀ ω, 0 < μ.p ω → X ω ∈ S) :
    H μ X ≤ Real.log (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum1 : ∑ a ∈ S, mass μ X a = 1 := sum_mass_eq_one_of_superset μ X S hsupp
  rw [H_eq_sum_of_superset μ X S hsupp]
  have hdiff : ∑ a ∈ S, Real.negMulLog (mass μ X a) - Real.log (S.card : ℝ) ≤ 0 := by
    have hlog_sum : Real.log (S.card : ℝ) = ∑ a ∈ S, mass μ X a * Real.log (S.card : ℝ) := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    rw [hlog_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ a ∈ S, Real.negMulLog (mass μ X a) - mass μ X a * Real.log (S.card : ℝ) ≤
        1 / (S.card : ℝ) - mass μ X a := by
      intro a _
      set m : ℝ := mass μ X a
      have hm_nonneg : 0 ≤ m := mass_nonneg μ X a
      rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
      · rw [← hm0, Real.negMulLog_zero, zero_mul, sub_zero, sub_zero]
        positivity
      · have harg : 0 < 1 / ((S.card : ℝ) * m) := by positivity
        have hgibbs := Real.log_le_sub_one_of_pos harg
        have hmul := mul_le_mul_of_nonneg_left hgibbs (le_of_lt hm_pos)
        have hlhs : m * Real.log (1 / ((S.card : ℝ) * m)) =
            Real.negMulLog m - m * Real.log (S.card : ℝ) := by
          rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hSpos) (ne_of_gt hm_pos), Real.negMulLog]
          ring
        have hrhs : m * (1 / ((S.card : ℝ) * m) - 1) = 1 / (S.card : ℝ) - m := by
          rw [mul_sub, mul_one, mul_one_div, mul_comm (S.card : ℝ) m,
            div_mul_eq_div_div, div_self (ne_of_gt hm_pos)]
        rw [hlhs, hrhs] at hmul
        exact hmul
    calc
      ∑ a ∈ S, (Real.negMulLog (mass μ X a) - mass μ X a * Real.log (S.card : ℝ))
        ≤ ∑ a ∈ S, (1 / (S.card : ℝ) - mass μ X a) := Finset.sum_le_sum hterm
      _ = ∑ _a ∈ S, (1 / (S.card : ℝ)) - ∑ a ∈ S, mass μ X a := Finset.sum_sub_distrib _ _
      _ = (S.card : ℝ) * (1 / (S.card : ℝ)) - 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, hsum1]
      _ = 0 := by rw [mul_one_div_cancel (ne_of_gt hSpos), sub_self]
  linarith

noncomputable def unif (S : Finset α) (hS : S.Nonempty) : FinProb S where
  p _ := 1 / (S.card : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp [ne_of_gt hpos]

lemma H_unif (S : Finset α) (hS : S.Nonempty) :
    H (unif S hS) (Subtype.val : S → α) = Real.log (S.card : ℝ) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [H_eq_sum_of_superset (unif S hS) Subtype.val S (fun ω _ => ω.2)]
  have hmass : ∀ a ∈ S, mass (unif S hS) Subtype.val a = 1 / (S.card : ℝ) := by
    intro a ha
    unfold mass unif
    have hfilt : (Finset.univ.filter (fun ω : S => (ω : α) = a)) = {⟨a, ha⟩} := by
      ext ω
      simp [Subtype.ext_iff]
    rw [hfilt, Finset.sum_singleton]
  calc
    ∑ a ∈ S, Real.negMulLog (mass (unif S hS) Subtype.val a)
      = ∑ _a ∈ S, Real.negMulLog (1 / (S.card : ℝ)) :=
        Finset.sum_congr rfl fun a ha => by rw [hmass a ha]
    _ = (S.card : ℝ) * (-(1 / (S.card : ℝ)) * Real.log (1 / (S.card : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.negMulLog]
    _ = Real.log (S.card : ℝ) := by
        rw [one_div, Real.log_inv]
        field_simp [ne_of_gt hpos]

noncomputable def prod (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) : FinProb (Ω₁ × Ω₂) where
  p ω := μ₁.p ω.1 * μ₂.p ω.2
  nonneg ω := mul_nonneg (μ₁.nonneg ω.1) (μ₂.nonneg ω.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, μ₂.sum_eq_one, mul_one, μ₁.sum_eq_one]

lemma mass_prod (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (X : Ω₁ → α) (Y : Ω₂ → β) (a : α) (b : β) :
    mass (μ₁.prod μ₂) (fun ω => (X ω.1, Y ω.2)) (a, b) = mass μ₁ X a * mass μ₂ Y b := by
  rw [mass_eq_sum_ite, mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  by_cases h1 : X ω₁ = a <;> by_cases h2 : Y ω₂ = b <;> simp [prod, h1, h2]

lemma sameLaw_prod_fst (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (X : Ω₁ → α) :
    SameLaw (μ₁.prod μ₂) (fun ω => X ω.1) μ₁ X := by
  intro a
  rw [mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  by_cases h1 : X ω₁ = a
  · simp [prod, h1, ← Finset.mul_sum, μ₂.sum_eq_one]
  · simp [h1]

lemma sameLaw_prod_snd (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (Y : Ω₂ → β) :
    SameLaw (μ₁.prod μ₂) (fun ω => Y ω.2) μ₂ Y := by
  intro b
  rw [mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  by_cases h2 : Y ω₂ = b
  · simp [prod, h2, ← Finset.sum_mul, μ₁.sum_eq_one]
  · simp [h2]

lemma H_prod (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (X : Ω₁ → α) (Y : Ω₂ → β) :
    H (μ₁.prod μ₂) (fun ω => (X ω.1, Y ω.2)) = H μ₁ X + H μ₂ Y := by
  let SA : Finset α := Finset.univ.image X
  let SB : Finset β := Finset.univ.image Y
  have h1 : H (μ₁.prod μ₂) (fun ω => (X ω.1, Y ω.2)) =
      ∑ p ∈ SA ×ˢ SB, Real.negMulLog (mass (μ₁.prod μ₂) (fun ω => (X ω.1, Y ω.2)) p) :=
    H_eq_sum_of_superset _ _ (SA ×ˢ SB) fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ _),
        Finset.mem_image_of_mem Y (Finset.mem_univ _)⟩
  rw [h1, Finset.sum_product]
  have hterm : ∀ a b, Real.negMulLog (mass (μ₁.prod μ₂) (fun ω => (X ω.1, Y ω.2)) (a, b)) =
      mass μ₂ Y b * Real.negMulLog (mass μ₁ X a) + mass μ₁ X a * Real.negMulLog (mass μ₂ Y b) := by
    intro a b
    rw [mass_prod, Real.negMulLog_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsumA : ∑ a ∈ SA, mass μ₁ X a = 1 :=
    sum_mass_eq_one_of_superset μ₁ X SA fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ _)
  have hsumB : ∑ b ∈ SB, mass μ₂ Y b = 1 :=
    sum_mass_eq_one_of_superset μ₂ Y SB fun ω _ => Finset.mem_image_of_mem Y (Finset.mem_univ _)
  have hHA : H μ₁ X = ∑ a ∈ SA, Real.negMulLog (mass μ₁ X a) :=
    H_eq_sum_of_superset μ₁ X SA fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ _)
  have hHB : H μ₂ Y = ∑ b ∈ SB, Real.negMulLog (mass μ₂ Y b) :=
    H_eq_sum_of_superset μ₂ Y SB fun ω _ => Finset.mem_image_of_mem Y (Finset.mem_univ _)
  have hL : ∑ a ∈ SA, ∑ b ∈ SB, mass μ₂ Y b * Real.negMulLog (mass μ₁ X a) = H μ₁ X := by
    simp_rw [← Finset.sum_mul, hsumB, one_mul]
    exact hHA.symm
  have hR : ∑ a ∈ SA, ∑ b ∈ SB, mass μ₁ X a * Real.negMulLog (mass μ₂ Y b) = H μ₂ Y := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsumA, one_mul]
    exact hHB.symm
  rw [hL, hR]

lemma mass_fst_eq_sum (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (a : α) :
    mass μ X a = ∑ b ∈ Finset.univ.image Y, mass μ (fun ω => (X ω, Y ω)) (a, b) := by
  simp_rw [mass_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hX : X ω = a
  · rw [ite_eq_left_iff.mpr (fun h => absurd hX h)]
    have hmem : Y ω ∈ Finset.univ.image Y := Finset.mem_image_of_mem Y (Finset.mem_univ ω)
    rw [Finset.sum_eq_single (Y ω)]
    · simp [hX]
    · intro b _ hne
      simp [hX, Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hX)]
    exact (Finset.sum_eq_zero fun b _ => by simp [hX]).symm

lemma mass_snd_eq_sum (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (b : β) :
    mass μ Y b = ∑ a ∈ Finset.univ.image X, mass μ (fun ω => (X ω, Y ω)) (a, b) := by
  simp_rw [mass_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hY : Y ω = b
  · rw [ite_eq_left_iff.mpr (fun h => absurd hY h)]
    have hmem : X ω ∈ Finset.univ.image X := Finset.mem_image_of_mem X (Finset.mem_univ ω)
    rw [Finset.sum_eq_single (X ω)]
    · simp [hY]
    · intro a _ hne
      simp [hY, Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hY)]
    exact (Finset.sum_eq_zero fun a _ => by simp [hY]).symm

lemma H_submodularity (μ : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    H μ (fun ω => ((A ω, B ω), C ω)) + H μ C ≤
      H μ (fun ω => (A ω, C ω)) + H μ (fun ω => (B ω, C ω)) := by
  let SA : Finset α := Finset.univ.image A
  let SB : Finset β := Finset.univ.image B
  let SC : Finset γ := Finset.univ.image C
  let pABC : α → β → γ → ℝ := fun a b c => mass μ (fun ω => ((A ω, B ω), C ω)) ((a, b), c)
  let pAC : α → γ → ℝ := fun a c => mass μ (fun ω => (A ω, C ω)) (a, c)
  let pBC : β → γ → ℝ := fun b c => mass μ (fun ω => (B ω, C ω)) (b, c)
  let pC : γ → ℝ := fun c => mass μ C c
  have hpABC_nonneg : ∀ a b c, 0 ≤ pABC a b c := fun a b c => mass_nonneg _ _ _
  have hpAC_nonneg : ∀ a c, 0 ≤ pAC a c := fun a c => mass_nonneg _ _ _
  have hpBC_nonneg : ∀ b c, 0 ≤ pBC b c := fun b c => mass_nonneg _ _ _
  have hpAC_sum : ∀ a c, pAC a c = ∑ b ∈ SB, pABC a b c := by
    intro a c
    have h1 := mass_fst_eq_sum μ (fun ω => (A ω, C ω)) B (a, c)
    refine h1.trans (Finset.sum_congr rfl fun b _ => ?_)
    dsimp only [pABC]; unfold mass; dsimp only; congr 1; ext ω; simp [Prod.ext_iff]; tauto
  have hpBC_sum : ∀ b c, pBC b c = ∑ a ∈ SA, pABC a b c := by
    intro b c
    have h1 := mass_fst_eq_sum μ (fun ω => (B ω, C ω)) A (b, c)
    refine h1.trans (Finset.sum_congr rfl fun a _ => ?_)
    dsimp only [pABC]; unfold mass; dsimp only; congr 1; ext ω; simp [Prod.ext_iff]; tauto
  have hpC_sumA : ∀ c, pC c = ∑ a ∈ SA, pAC a c := fun c => mass_snd_eq_sum μ A C c
  have hpC_sumB : ∀ c, pC c = ∑ b ∈ SB, pBC b c := fun c => mass_snd_eq_sum μ B C c
  have hHABC : H μ (fun ω => ((A ω, B ω), C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, (- pABC a b c * Real.log (pABC a b c)) := by
    rw [H_eq_sum_of_superset _ _ ((SA ×ˢ SB) ×ˢ SC) fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem A (Finset.mem_univ _),
         Finset.mem_image_of_mem B (Finset.mem_univ _)⟩,
        Finset.mem_image_of_mem C (Finset.mem_univ _)⟩]
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_product]
    rfl
  have hHAC : H μ (fun ω => (A ω, C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, (- pABC a b c * Real.log (pAC a c)) := by
    rw [H_eq_sum_of_superset _ _ (SA ×ˢ SC) fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ _),
        Finset.mem_image_of_mem C (Finset.mem_univ _)⟩]
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    change Real.negMulLog (pAC a c) = _
    rw [Real.negMulLog, hpAC_sum a c, ← Finset.sum_neg_distrib, Finset.sum_mul]
  have hHBC : H μ (fun ω => (B ω, C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, (- pABC a b c * Real.log (pBC b c)) := by
    rw [H_eq_sum_of_superset _ _ (SB ×ˢ SC) fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem B (Finset.mem_univ _),
        Finset.mem_image_of_mem C (Finset.mem_univ _)⟩]
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    change Real.negMulLog (pBC b c) = _
    rw [Real.negMulLog, hpBC_sum b c, ← Finset.sum_neg_distrib, Finset.sum_mul]
  have hHC : H μ C =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, (- pABC a b c * Real.log (pC c)) := by
    rw [H_eq_sum_of_superset _ _ SC fun ω _ => Finset.mem_image_of_mem C (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    change Real.negMulLog (pC c) = _
    rw [Real.negMulLog, hpC_sumA c, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpAC_sum a c, ← Finset.sum_neg_distrib, Finset.sum_mul]
  have hpoint : ∀ c ∈ SC, ∀ a ∈ SA, ∀ b ∈ SB,
      (- pABC a b c * Real.log (pABC a b c) + (- pABC a b c * Real.log (pC c))) -
      ((- pABC a b c * Real.log (pAC a c)) + (- pABC a b c * Real.log (pBC b c))) ≤
      (if pC c = 0 then 0 else pAC a c * pBC b c / pC c) - pABC a b c := by
    intro c _ a ha b hb
    rcases eq_or_lt_of_le (hpABC_nonneg a b c) with hz | hpos
    · rw [← hz]; simp only [neg_zero, zero_mul, add_zero, sub_zero]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hpAC_nonneg a c) (hpBC_nonneg b c)) (mass_nonneg _ _ _)
    · have hAC_pos : 0 < pAC a c := by
        rw [hpAC_sum a c]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun b' _ => hpABC_nonneg a b' c) hb)
      have hBC_pos : 0 < pBC b c := by
        rw [hpBC_sum b c]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun a' _ => hpABC_nonneg a' b c) ha)
      have hC_pos : 0 < pC c := by
        rw [hpC_sumA c]
        exact lt_of_lt_of_le hAC_pos (Finset.single_le_sum (fun a' _ => hpAC_nonneg a' c) ha)
      rw [ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hC_pos))]
      have hratio_pos : 0 < pAC a c * pBC b c / (pC c * pABC a b c) := by positivity
      have hgibbs := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hratio_pos) (le_of_lt hpos)
      have hlhs : pABC a b c * Real.log (pAC a c * pBC b c / (pC c * pABC a b c)) =
          (- pABC a b c * Real.log (pABC a b c) + (- pABC a b c * Real.log (pC c))) -
          ((- pABC a b c * Real.log (pAC a c)) + (- pABC a b c * Real.log (pBC b c))) := by
        rw [Real.log_div (ne_of_gt (mul_pos hAC_pos hBC_pos)) (ne_of_gt (mul_pos hC_pos hpos)),
          Real.log_mul (ne_of_gt hAC_pos) (ne_of_gt hBC_pos),
          Real.log_mul (ne_of_gt hC_pos) (ne_of_gt hpos)]
        ring
      have hrhs : pABC a b c * (pAC a c * pBC b c / (pC c * pABC a b c) - 1) =
          pAC a c * pBC b c / pC c - pABC a b c := by
        field_simp [ne_of_gt hC_pos, ne_of_gt hpos]
      rw [hlhs, hrhs] at hgibbs
      exact hgibbs
  have hsum_le : (H μ (fun ω => ((A ω, B ω), C ω)) + H μ C) -
      (H μ (fun ω => (A ω, C ω)) + H μ (fun ω => (B ω, C ω))) ≤ 0 := by
    rw [hHABC, hHC, hHAC, hHBC]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    calc
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
        ((- pABC a b c * Real.log (pABC a b c) + - pABC a b c * Real.log (pC c)) -
         (- pABC a b c * Real.log (pAC a c) + - pABC a b c * Real.log (pBC b c)))
        ≤ ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
          ((if pC c = 0 then 0 else pAC a c * pBC b c / pC c) - pABC a b c) :=
          Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
            hpoint c hc a ha b hb
      _ = ∑ c ∈ SC, ((if pC c = 0 then 0 else pC c) - pC c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp_rw [Finset.sum_sub_distrib]
          have hright : ∑ a ∈ SA, ∑ b ∈ SB, pABC a b c = pC c := by
            rw [hpC_sumA c]
            exact Finset.sum_congr rfl fun a _ => (hpAC_sum a c).symm
          rw [hright]
          congr 1
          by_cases hcz : pC c = 0
          · simp [hcz]
          · simp only [ite_eq_right_iff.mpr (fun h => absurd h hcz)]
            calc
              ∑ a ∈ SA, ∑ b ∈ SB, pAC a c * pBC b c / pC c
                = ∑ a ∈ SA, (pAC a c * (∑ b ∈ SB, pBC b c)) / pC c := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
              _ = ∑ a ∈ SA, pAC a c := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← hpC_sumB c, mul_div_cancel_right₀ _ hcz]
              _ = pC c := (hpC_sumA c).symm
      _ = 0 := Finset.sum_eq_zero fun c _ => by split_ifs with h <;> simp [h]
  linarith

lemma copy_lemma (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    ∃ (μ' : FinProb (Ω × Ω)),
      SameLaw μ' (fun ω => (X ω.1, Y ω.1, Z ω.1)) μ (fun ω => (X ω, Y ω, Z ω)) ∧
      SameLaw μ' (fun ω => (X ω.2, Y ω.1)) μ (fun ω => (X ω, Y ω)) ∧
      H μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) + H μ' (fun ω => Y ω.1) =
        H μ' (fun ω => ((X ω.1, Z ω.1), Y ω.1)) + H μ' (fun ω => (X ω.2, Y ω.1)) ∧
      (∀ ω, 0 < μ'.p ω → Y ω.1 = Y ω.2 ∧ 0 < μ.p ω.1 ∧ 0 < μ.p ω.2) := by
  let pY : β → ℝ := fun y => mass μ Y y
  let q : Ω × Ω → ℝ := fun ω =>
    if Y ω.1 = Y ω.2 ∧ 0 < pY (Y ω.1) then μ.p ω.1 * μ.p ω.2 / pY (Y ω.1) else 0
  have hq_nonneg : ∀ ω, 0 ≤ q ω := by
    intro ω; dsimp only [q]; split_ifs with h
    · exact div_nonneg (mul_nonneg (μ.nonneg _) (μ.nonneg _)) (le_of_lt h.2)
    · exact le_rfl
  have hq_row : ∀ ω₁, ∑ ω₂ : Ω, q (ω₁, ω₂) = μ.p ω₁ := by
    intro ω₁
    by_cases hpos : 0 < pY (Y ω₁)
    · have hstep : ∑ ω₂ : Ω, q (ω₁, ω₂) =
          ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ => Y ω₂ = Y ω₁), μ.p ω₁ * μ.p ω₂ / pY (Y ω₁) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        dsimp only [q]
        by_cases heq : Y ω₁ = Y ω₂
        · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨heq, hpos⟩ h),
              ite_eq_left_iff.mpr (fun h => absurd heq.symm h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 heq),
              ite_eq_right_iff.mpr (fun h => absurd h.symm heq)]
      rw [hstep]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      have hmass : ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ => Y ω₂ = Y ω₁), μ.p ω₂ = pY (Y ω₁) := rfl
      rw [hmass, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
    · have hp0 : μ.p ω₁ = 0 := by
        by_contra hne
        have h1 : 0 < μ.p ω₁ := lt_of_le_of_ne (μ.nonneg ω₁) (Ne.symm hne)
        exact hpos ((mass_pos_iff μ Y (Y ω₁)).mpr ⟨ω₁, rfl, h1⟩)
      rw [hp0]
      exact Finset.sum_eq_zero fun ω₂ _ => by dsimp only [q]; simp [hpos]
  have hq_col : ∀ ω₂, ∑ ω₁ : Ω, q (ω₁, ω₂) = μ.p ω₂ := by
    intro ω₂
    have hsym : ∀ ω₁, q (ω₁, ω₂) = q (ω₂, ω₁) := by
      intro ω₁; dsimp only [q]
      by_cases heq : Y ω₁ = Y ω₂
      · simp [heq, mul_comm]
      · have hne : Y ω₂ ≠ Y ω₁ := fun h => heq h.symm
        simp [heq, hne]
    simp_rw [hsym]
    exact hq_row ω₂
  let μ' : FinProb (Ω × Ω) := {
    p := q
    nonneg := hq_nonneg
    sum_eq_one := by
      rw [Fintype.sum_prod_type]
      simp_rw [hq_row]
      exact μ.sum_eq_one
  }
  have hlaw1 : SameLaw μ' (fun ω => (X ω.1, Y ω.1, Z ω.1)) μ (fun ω => (X ω, Y ω, Z ω)) := by
    intro v
    rw [mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    by_cases h1 : (X ω₁, Y ω₁, Z ω₁) = v
    · simp [μ', h1, hq_row ω₁]
    · simp [h1]
  have hlaw2 : SameLaw μ' (fun ω => (X ω.2, Y ω.1)) μ (fun ω => (X ω, Y ω)) := by
    intro ⟨x, y⟩
    rw [mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    have hpt : ∀ ω₁ : Ω,
        (if (X ω₂, Y ω₁) = (x, y) then μ'.p (ω₁, ω₂) else 0) =
        (if (X ω₂, Y ω₂) = (x, y) then μ'.p (ω₁, ω₂) else 0) := by
      intro ω₁
      by_cases hy12 : Y ω₁ = Y ω₂
      · simp [hy12]
      · have hq0 : μ'.p (ω₁, ω₂) = 0 := by
          dsimp only [μ', q]
          exact ite_eq_right_iff.mpr fun h => absurd h.1 hy12
        simp [hq0]
    trans ∑ ω₁ : Ω, if (X ω₂, Y ω₂) = (x, y) then μ'.p (ω₁, ω₂) else 0
    · exact Finset.sum_congr rfl fun ω₁ _ => by convert hpt ω₁
    · by_cases h2 : (X ω₂, Y ω₂) = (x, y)
      · simp [μ', h2, hq_col ω₂]
      · simp [h2]
  have hfact : ∀ (u : α × γ) (x : α) (y : β),
      mass μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) (u, (x, y)) =
        if pY y = 0 then 0 else
          mass μ (fun ω => ((X ω, Z ω), Y ω)) (u, y) * mass μ (fun ω => (X ω, Y ω)) (x, y) / pY y := by
    intro u x y
    rw [mass_eq_sum_ite, mass_eq_sum_ite, mass_eq_sum_ite, Fintype.sum_prod_type]
    by_cases hpy0 : pY y = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpy0 h)]
      refine Finset.sum_eq_zero fun ω₁ _ => Finset.sum_eq_zero fun ω₂ _ => ?_
      split_ifs with h
      · have hy1 : Y ω₁ = y := congrArg (fun t => t.2.2) h
        dsimp only [μ', q]
        split_ifs with hq
        · linarith [hy1 ▸ hq.2]
        · rfl
      · rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpy0)]
      have hpy_pos : 0 < pY y := lt_of_le_of_ne (mass_nonneg μ Y y) (Ne.symm hpy0)
      rw [div_eq_mul_inv, Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω₂ _ => ?_
      split_ifs with hEq h1 h2 h2 h1' h2'
      · have hy1 : Y ω₁ = y := (Prod.mk.inj h1).2
        have hy2 : Y ω₂ = y := (Prod.mk.inj h2).2
        dsimp only [μ', q]
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hy1.trans hy2.symm, hy1 ▸ hpy_pos⟩ h), hy1, div_eq_mul_inv]
      · simp only [mul_zero, zero_mul]
        have hy1 : Y ω₁ = y := (Prod.mk.inj h1).2
        have hx2 : X ω₂ = x := (Prod.mk.inj (Prod.mk.inj hEq).2).1
        dsimp only [μ', q]
        split_ifs with hq
        · exfalso; exact h2 (Prod.ext hx2 (hq.1.symm.trans hy1))
        · rfl
      · exfalso
        exact h1 (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).2)
      · exfalso
        exact h1 (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).2)
      · exfalso
        exact hEq (Prod.ext (Prod.mk.inj h1').1 (Prod.ext (Prod.mk.inj h2').1 (Prod.mk.inj h1').2))
      · simp
      · simp
      · simp
  have hlaw_u : SameLaw μ' (fun ω => ((X ω.1, Z ω.1), Y ω.1)) μ (fun ω => ((X ω, Z ω), Y ω)) :=
    sameLaw_comp hlaw1 (fun t => ((t.1, t.2.2), t.2.1))
  have hlaw_y : SameLaw μ' (fun ω => Y ω.1) μ Y :=
    sameLaw_comp hlaw1 (fun t => t.2.1)
  have hci : H μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) + H μ' (fun ω => Y ω.1) =
      H μ' (fun ω => ((X ω.1, Z ω.1), Y ω.1)) + H μ' (fun ω => (X ω.2, Y ω.1)) := by
    rw [H_eq_of_same_law hlaw_y, H_eq_of_same_law hlaw_u, H_eq_of_same_law hlaw2]
    let SU : Finset (α × γ) := Finset.univ.image (fun ω => (X ω, Z ω))
    let SX : Finset α := Finset.univ.image X
    let SY : Finset β := Finset.univ.image Y
    let pU : α × γ → β → ℝ := fun u y => mass μ (fun ω => ((X ω, Z ω), Y ω)) (u, y)
    let pX : α → β → ℝ := fun x y => mass μ (fun ω => (X ω, Y ω)) (x, y)
    have hpU_nonneg : ∀ u y, 0 ≤ pU u y := fun u y => mass_nonneg _ _ _
    have hpX_nonneg : ∀ x y, 0 ≤ pX x y := fun x y => mass_nonneg _ _ _
    have hsumU : ∀ y, ∑ u ∈ SU, pU u y = pY y := fun y => by
      dsimp only [SU, pU, pY]; convert (mass_snd_eq_sum μ (fun ω => (X ω, Z ω)) Y y).symm
    have hsumX : ∀ y, ∑ x ∈ SX, pX x y = pY y := fun y => by
      dsimp only [SX, pX, pY]; convert (mass_snd_eq_sum μ X Y y).symm
    have hLHS : H μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) =
        ∑ y ∈ SY, ∑ u ∈ SU, ∑ x ∈ SX,
          Real.negMulLog (if pY y = 0 then 0 else pU u y * pX x y / pY y) := by
      rw [H_eq_sum_of_superset _ _ (SU ×ˢ (SX ×ˢ SY)) fun ω _ =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩]
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      calc
        ∑ u ∈ SU, ∑ x ∈ SX, ∑ y ∈ SY,
            Real.negMulLog (mass μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) (u, (x, y)))
          = ∑ u ∈ SU, ∑ y ∈ SY, ∑ x ∈ SX,
            Real.negMulLog (mass μ' (fun ω => ((X ω.1, Z ω.1), (X ω.2, Y ω.1))) (u, (x, y))) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ y ∈ SY, ∑ u ∈ SU, ∑ x ∈ SX,
            Real.negMulLog (if pY y = 0 then 0 else pU u y * pX x y / pY y) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ =>
                Finset.sum_congr rfl fun x _ => by rw [hfact u x y]
    have hHU : H μ (fun ω => ((X ω, Z ω), Y ω)) = ∑ y ∈ SY, ∑ u ∈ SU, Real.negMulLog (pU u y) := by
      rw [H_eq_sum_of_superset _ _ (SU ×ˢ SY) fun ω _ =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩]
      rw [Finset.sum_product, Finset.sum_comm]
    have hHX : H μ (fun ω => (X ω, Y ω)) = ∑ y ∈ SY, ∑ x ∈ SX, Real.negMulLog (pX x y) := by
      rw [H_eq_sum_of_superset _ _ (SX ×ˢ SY) fun ω _ =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩]
      rw [Finset.sum_product, Finset.sum_comm]
    have hHY : H μ Y = ∑ y ∈ SY, Real.negMulLog (pY y) :=
      H_eq_sum_of_superset _ _ SY fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hLHS, hHY, hHU, hHX, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy0 : pY y = 0
    · have hU0 : ∀ u ∈ SU, pU u y = 0 := fun u hu =>
        le_antisymm (by rw [← hy0, ← hsumU y]; exact Finset.single_le_sum (fun u' _ => hpU_nonneg u' y) hu)
          (hpU_nonneg u y)
      have hX0 : ∀ x ∈ SX, pX x y = 0 := fun x hx =>
        le_antisymm (by rw [← hy0, ← hsumX y]; exact Finset.single_le_sum (fun x' _ => hpX_nonneg x' y) hx)
          (hpX_nonneg x y)
      have hSU0 : ∑ u ∈ SU, Real.negMulLog (pU u y) = 0 :=
        Finset.sum_eq_zero fun u hu => by rw [hU0 u hu, Real.negMulLog_zero]
      have hSX0 : ∑ x ∈ SX, Real.negMulLog (pX x y) = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hX0 x hx, Real.negMulLog_zero]
      simp [hy0, hSU0, hSX0]
    · simp only [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
      have hpy_pos : 0 < pY y := lt_of_le_of_ne (mass_nonneg μ Y y) (Ne.symm hy0)
      have hterm : ∀ u ∈ SU, ∀ x ∈ SX,
          Real.negMulLog (pU u y * pX x y / pY y) =
          (pX x y / pY y) * Real.negMulLog (pU u y) +
          (pU u y / pY y) * Real.negMulLog (pX x y) -
          (pU u y * pX x y / pY y) * (- Real.log (pY y)) := by
        intro u _ x _
        rcases eq_or_lt_of_le (hpU_nonneg u y) with hu0 | hu_pos
        · rw [← hu0]; simp
        · rcases eq_or_lt_of_le (hpX_nonneg x y) with hx0 | hx_pos
          · rw [← hx0]; simp
          · rw [Real.negMulLog, Real.negMulLog, Real.negMulLog,
              Real.log_div (ne_of_gt (mul_pos hu_pos hx_pos)) (ne_of_gt hpy_pos),
              Real.log_mul (ne_of_gt hu_pos) (ne_of_gt hx_pos)]
            ring
      have hsum_main : ∑ u ∈ SU, ∑ x ∈ SX, Real.negMulLog (pU u y * pX x y / pY y) =
          (∑ u ∈ SU, Real.negMulLog (pU u y)) + (∑ x ∈ SX, Real.negMulLog (pX x y)) -
          Real.negMulLog (pY y) := by
        calc
          ∑ u ∈ SU, ∑ x ∈ SX, Real.negMulLog (pU u y * pX x y / pY y)
            = ∑ u ∈ SU, ∑ x ∈ SX,
                ((pX x y / pY y) * Real.negMulLog (pU u y) +
                 (pU u y / pY y) * Real.negMulLog (pX x y) -
                 (pU u y * pX x y / pY y) * (- Real.log (pY y))) :=
              Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun x hx => hterm u hu x hx
          _ = (∑ u ∈ SU, ∑ x ∈ SX, (pX x y / pY y) * Real.negMulLog (pU u y)) +
              (∑ u ∈ SU, ∑ x ∈ SX, (pU u y / pY y) * Real.negMulLog (pX x y)) -
              (∑ u ∈ SU, ∑ x ∈ SX, (pU u y * pX x y / pY y) * (- Real.log (pY y))) := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = (∑ u ∈ SU, Real.negMulLog (pU u y)) + (∑ x ∈ SX, Real.negMulLog (pX x y)) -
              Real.negMulLog (pY y) := by
              congr 1
              · congr 1
                · refine Finset.sum_congr rfl fun u _ => ?_
                  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
                  rw [hsumX y, mul_inv_cancel₀ hy0, one_mul]
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
                  rw [hsumU y, mul_inv_cancel₀ hy0, one_mul]
              · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
                rw [hsumX y, ← Finset.sum_mul, hsumU y]
                calc
                  pY y * pY y * (pY y)⁻¹ * -Real.log (pY y)
                    = pY y * (pY y * (pY y)⁻¹) * -Real.log (pY y) := by ring
                  _ = Real.negMulLog (pY y) := by
                    rw [mul_inv_cancel₀ hy0, mul_one, Real.negMulLog]; ring
      linarith
  have hsupp : ∀ ω, 0 < μ'.p ω → Y ω.1 = Y ω.2 ∧ 0 < μ.p ω.1 ∧ 0 < μ.p ω.2 := by
    intro ω hpos
    change 0 < q ω at hpos
    dsimp only [q] at hpos
    split_ifs at hpos with h
    · refine ⟨h.1, ?_, ?_⟩
      · by_contra hle; push Not at hle
        have h0 : μ.p ω.1 = 0 := le_antisymm hle (μ.nonneg _)
        rw [h0, zero_mul, zero_div] at hpos; linarith
      · by_contra hle; push Not at hle
        have h0 : μ.p ω.2 = 0 := le_antisymm hle (μ.nonneg _)
        rw [h0, mul_zero, zero_div] at hpos; linarith
    · linarith
  exact ⟨μ', hlaw1, hlaw2, hci, hsupp⟩


section AddCommGroup

variable {G : Type*} [AddCommGroup G]

lemma H_indep_add_ge_left (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (U : Ω₁ → G) (V : Ω₂ → G) :
    H μ₁ U ≤ H (μ₁.prod μ₂) (fun ω => U ω.1 + V ω.2) := by
  have h1 : H (μ₁.prod μ₂) (fun ω => (U ω.1 + V ω.2, V ω.2)) =
      H (μ₁.prod μ₂) (fun ω => (U ω.1, V ω.2)) := by
    apply H_eq_of_same_partition
    intro ω₁ ω₂ _ _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hs, hv⟩
      refine ⟨?_, hv⟩
      rw [hv] at hs
      exact add_right_cancel hs
    · rintro ⟨hu, hv⟩
      exact ⟨by rw [hu, hv], hv⟩
  have h2 : H (μ₁.prod μ₂) (fun ω => (U ω.1 + V ω.2, V ω.2)) ≤
      H (μ₁.prod μ₂) (fun ω => U ω.1 + V ω.2) + H (μ₁.prod μ₂) (fun ω => V ω.2) := by
    have hsub := H_submodularity (μ₁.prod μ₂)
      (fun ω => U ω.1 + V ω.2) (fun ω => V ω.2) (fun _ => (0 : Unit))
    have h0 : H (μ₁.prod μ₂) (fun _ => (0 : Unit)) = 0 := H_const _ _
    have hA : H (μ₁.prod μ₂) (fun ω => (U ω.1 + V ω.2, (0 : Unit))) =
        H (μ₁.prod μ₂) (fun ω => U ω.1 + V ω.2) :=
      H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp
    have hB : H (μ₁.prod μ₂) (fun ω => (V ω.2, (0 : Unit))) =
        H (μ₁.prod μ₂) (fun ω => V ω.2) :=
      H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp
    have hAB : H (μ₁.prod μ₂) (fun ω => ((U ω.1 + V ω.2, V ω.2), (0 : Unit))) =
        H (μ₁.prod μ₂) (fun ω => (U ω.1 + V ω.2, V ω.2)) :=
      H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp
    linarith
  have hV : H (μ₁.prod μ₂) (fun ω => V ω.2) = H μ₂ V :=
    H_eq_of_same_law (sameLaw_prod_snd μ₁ μ₂ V)
  have hprod := H_prod μ₁ μ₂ U V
  linarith

lemma madiman_submodularity {Ω₃ : Type*} [Fintype Ω₃]
    (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (μ₃ : FinProb Ω₃)
    (U : Ω₁ → G) (V : Ω₂ → G) (W : Ω₃ → G) :
    H ((μ₁.prod μ₂).prod μ₃) (fun ω => U ω.1.1 + V ω.1.2 + W ω.2) + H μ₂ V ≤
      H (μ₁.prod μ₂) (fun ω => U ω.1 + V ω.2) + H (μ₂.prod μ₃) (fun ω => V ω.1 + W ω.2) := by
  let μ := (μ₁.prod μ₂).prod μ₃
  have hsub := H_submodularity μ
    (fun ω => U ω.1.1) (fun ω => W ω.2) (fun ω => U ω.1.1 + V ω.1.2 + W ω.2)
  have hUVW : H μ (fun ω => ((U ω.1.1, W ω.2), U ω.1.1 + V ω.1.2 + W ω.2)) =
      H μ₁ U + H μ₂ V + H μ₃ W := by
    have hp : H μ (fun ω => ((U ω.1.1, W ω.2), U ω.1.1 + V ω.1.2 + W ω.2)) =
        H μ (fun ω => ((U ω.1.1, V ω.1.2), W ω.2)) := by
      apply H_eq_of_same_partition
      intro ω₁ ω₂ _ _
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hw⟩, hsum⟩
        refine ⟨⟨hu, ?_⟩, hw⟩
        rw [hu, hw] at hsum
        exact add_left_cancel (add_right_cancel hsum)
      · rintro ⟨⟨hu, hv⟩, hw⟩
        exact ⟨⟨hu, hw⟩, by rw [hu, hv, hw]⟩
    rw [hp, H_prod (μ₁.prod μ₂) μ₃ (fun p => (U p.1, V p.2)) W, H_prod μ₁ μ₂ U V]
  have hA : H μ (fun ω => (U ω.1.1, U ω.1.1 + V ω.1.2 + W ω.2)) =
      H μ₁ U + H (μ₂.prod μ₃) (fun p => V p.1 + W p.2) := by
    have hp : H μ (fun ω => (U ω.1.1, U ω.1.1 + V ω.1.2 + W ω.2)) =
        H μ (fun ω => (U ω.1.1, V ω.1.2 + W ω.2)) := by
      apply H_eq_of_same_partition
      intro ω₁ ω₂ _ _
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hsum⟩
        refine ⟨hu, ?_⟩
        rw [hu, add_assoc, add_assoc] at hsum
        exact add_left_cancel hsum
      · rintro ⟨hu, hvw⟩
        exact ⟨hu, by rw [hu, add_assoc, add_assoc, hvw]⟩
    rw [hp]
    have hlaw : SameLaw μ (fun ω => (U ω.1.1, V ω.1.2 + W ω.2))
        (μ₁.prod (μ₂.prod μ₃)) (fun p => (U p.1, V p.2.1 + W p.2.2)) := by
      intro v
      unfold mass prod
      let e : (Ω₁ × Ω₂) × Ω₃ ≃ Ω₁ × (Ω₂ × Ω₃) := Equiv.prodAssoc Ω₁ Ω₂ Ω₃
      refine Finset.sum_equiv e (fun ω => by simp [e]) (fun ω _ => by
        dsimp only [μ, prod, e]; exact mul_assoc _ _ _)
    rw [H_eq_of_same_law hlaw, H_prod μ₁ (μ₂.prod μ₃) U (fun p => V p.1 + W p.2)]
  have hB : H μ (fun ω => (W ω.2, U ω.1.1 + V ω.1.2 + W ω.2)) =
      H (μ₁.prod μ₂) (fun p => U p.1 + V p.2) + H μ₃ W := by
    have hp : H μ (fun ω => (W ω.2, U ω.1.1 + V ω.1.2 + W ω.2)) =
        H μ (fun ω => (U ω.1.1 + V ω.1.2, W ω.2)) := by
      apply H_eq_of_same_partition
      intro ω₁ ω₂ _ _
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hw, hsum⟩
        exact ⟨add_right_cancel (hw ▸ hsum), hw⟩
      · rintro ⟨huv, hw⟩
        exact ⟨hw, by rw [huv, hw]⟩
    rw [hp, H_prod (μ₁.prod μ₂) μ₃ (fun p => U p.1 + V p.2) W]
  linarith

lemma coupling_exists (X Y : Finset G) :
    ∃ Γ : Finset (G × G),
      Γ ⊆ X ×ˢ Y ∧
      Γ.card = (X - Y).card ∧
      ∀ p₁ ∈ Γ, ∀ p₂ ∈ Γ, p₁.1 - p₁.2 = p₂.1 - p₂.2 → p₁ = p₂ := by
  have hrep : ∀ z ∈ X - Y, ∃ p ∈ X ×ˢ Y, p.1 - p.2 = z := by
    intro z hz
    rcases Finset.mem_sub.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  let pick : G → G × G := fun z =>
    if h : ∃ p ∈ X ×ˢ Y, p.1 - p.2 = z then Classical.choose h else (0, 0)
  have hpick : ∀ z ∈ X - Y, pick z ∈ X ×ˢ Y ∧ (pick z).1 - (pick z).2 = z := by
    intro z hz
    have hex := hrep z hz
    dsimp only [pick]
    split_ifs
    exact Classical.choose_spec hex
  let Γ : Finset (G × G) := (X - Y).image pick
  refine ⟨Γ, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
    exact (hpick z hz).1
  · refine Finset.card_image_of_injOn ?_
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := (hpick z₁ hz₁).2
    have h2 := (hpick z₂ hz₂).2
    rw [← h1, ← h2, heq]
  · intro p₁ hp₁ p₂ hp₂ hdiff
    rcases Finset.mem_image.mp hp₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨z₂, hz₂, rfl⟩
    have hz : z₁ = z₂ := by
      rw [← (hpick z₁ hz₁).2, ← (hpick z₂ hz₂).2, hdiff]
    rw [hz]

lemma coupled_ruzsa_link (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂)
    (X Y : Ω₁ → G) (W : Ω₂ → G)
    (hdi : ∀ ω₁ ω₂, 0 < μ₁.p ω₁ → 0 < μ₁.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ →
      X ω₁ = X ω₂ ∧ Y ω₁ = Y ω₂) :
    H μ₁ (fun ω => (X ω, Y ω)) + H μ₂ W ≤
      H (μ₁.prod μ₂) (fun ω => X ω.1 + W ω.2) + H (μ₁.prod μ₂) (fun ω => Y ω.1 + W ω.2) := by
  let μ := μ₁.prod μ₂
  have hpart : H μ (fun ω => ((X ω.1, Y ω.1), W ω.2)) =
      H μ (fun ω => (X ω.1 + W ω.2, Y ω.1 + W ω.2)) := by
    apply H_eq_of_same_partition
    intro ω₁ ω₂ h1 h2
    have h1a : 0 < μ₁.p ω₁.1 := by
      by_contra hle; push Not at hle
      have : μ₁.p ω₁.1 = 0 := le_antisymm hle (μ₁.nonneg _)
      dsimp only [μ, prod] at h1; rw [this, zero_mul] at h1; linarith
    have h2a : 0 < μ₁.p ω₂.1 := by
      by_contra hle; push Not at hle
      have : μ₁.p ω₂.1 = 0 := le_antisymm hle (μ₁.nonneg _)
      dsimp only [μ, prod] at h2; rw [this, zero_mul] at h2; linarith
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hw⟩
      exact ⟨by rw [hx, hw], by rw [hy, hw]⟩
    · rintro ⟨hxw, hyw⟩
      have hdiff : X ω₁.1 - Y ω₁.1 = X ω₂.1 - Y ω₂.1 := by
        calc
          X ω₁.1 - Y ω₁.1 = (X ω₁.1 + W ω₁.2) - (Y ω₁.1 + W ω₁.2) := by abel
          _ = (X ω₂.1 + W ω₂.2) - (Y ω₂.1 + W ω₂.2) := by rw [hxw, hyw]
          _ = X ω₂.1 - Y ω₂.1 := by abel
      obtain ⟨hx, hy⟩ := hdi ω₁.1 ω₂.1 h1a h2a hdiff
      have hw : W ω₁.2 = W ω₂.2 := add_left_cancel (hx ▸ hxw)
      exact ⟨⟨hx, hy⟩, hw⟩
  have hsub := H_submodularity μ
    (fun ω => X ω.1 + W ω.2) (fun ω => Y ω.1 + W ω.2) (fun _ => (0 : Unit))
  have h0 : H μ (fun _ => (0 : Unit)) = 0 := H_const _ _
  have hA : H μ (fun ω => (X ω.1 + W ω.2, (0 : Unit))) = H μ (fun ω => X ω.1 + W ω.2) :=
    H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp
  have hB : H μ (fun ω => (Y ω.1 + W ω.2, (0 : Unit))) = H μ (fun ω => Y ω.1 + W ω.2) :=
    H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp
  have hAB : H μ (fun ω => ((X ω.1 + W ω.2, Y ω.1 + W ω.2), (0 : Unit))) =
      H μ (fun ω => (X ω.1 + W ω.2, Y ω.1 + W ω.2)) :=
    H_eq_of_same_partition _ _ _ fun _ _ _ _ => by simp
  have hprod := H_prod μ₁ μ₂ (fun ω => (X ω, Y ω)) W
  linarith

end AddCommGroup

end FinProb

end C3bKakeya
