module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

namespace C3bLower

@[expose] noncomputable def entTerm (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else -t * Real.log t

lemma entTerm_of_pos {t : ℝ} (ht : 0 < t) : entTerm t = -t * Real.log t := by
  simp [entTerm, not_le.mpr ht]

lemma entTerm_eq_neg_mul_log {t : ℝ} (ht : 0 ≤ t) : entTerm t = -(t * Real.log t) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [entTerm]
  · rw [entTerm_of_pos hpos]; ring

@[expose] noncomputable def shannonH {α : Type*} (S : Finset α) (q : α → ℝ) : ℝ :=
  ∑ a ∈ S, entTerm (q a)

@[expose] def typeClass {α : Type*} [DecidableEq α] (S : Finset α) (cnt : α → ℕ) (N : ℕ) :
    Finset (Fin N → α) :=
  (Fintype.piFinset (fun _ : Fin N => S)).filter
    (fun f => ∀ a ∈ S, (Finset.univ.filter (fun j : Fin N => f j = a)).card = cnt a)

lemma mem_typeClass {α : Type*} [DecidableEq α] {S : Finset α} {cnt : α → ℕ} {N : ℕ}
    {f : Fin N → α} :
    f ∈ typeClass S cnt N ↔
      (∀ j : Fin N, f j ∈ S) ∧
      (∀ a ∈ S, (Finset.univ.filter (fun j : Fin N => f j = a)).card = cnt a) := by
  simp [typeClass, Fintype.mem_piFinset]

lemma prod_eq_of_mem_typeClass {α : Type*} [DecidableEq α] {S : Finset α} {cnt : α → ℕ} {N : ℕ}
    {f : Fin N → α} (hf : f ∈ typeClass S cnt N) (q : α → ℝ) :
    ∏ j : Fin N, q (f j) = ∏ a ∈ S, (q a) ^ (cnt a) := by
  rw [mem_typeClass] at hf
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := S) (fun j _ => hf.1 j)]
  refine Finset.prod_congr rfl fun a ha => ?_
  calc ∏ j ∈ Finset.univ with f j = a, q (f j)
      = ∏ _j ∈ Finset.univ with f _j = a, q a := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [(Finset.mem_filter.mp hj).2]
    _ = (q a) ^ (Finset.univ.filter (fun j : Fin N => f j = a)).card := Finset.prod_const _
    _ = (q a) ^ (cnt a) := by rw [hf.2 a ha]

lemma prod_pow_eq_exp_neg_mul_shannonH {α : Type*} {S : Finset α} {cnt : α → ℕ} {N : ℕ}
    (hN : 0 < N) (hpos : ∀ a ∈ S, 0 < cnt a) (_hsum : ∑ a ∈ S, cnt a = N) :
    ∏ a ∈ S, ((cnt a : ℝ) / (N : ℝ)) ^ (cnt a) =
      Real.exp (-(N : ℝ) * shannonH S (fun a => (cnt a : ℝ) / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ a ∈ S,
      ((cnt a : ℝ) / (N : ℝ)) ^ (cnt a) =
        Real.exp ((cnt a : ℝ) * Real.log ((cnt a : ℝ) / (N : ℝ))) := by
    intro a ha
    have hq : 0 < (cnt a : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr (hpos a ha)) hNpos
    conv_lhs => rw [← Real.exp_log hq]
    rw [← Real.exp_nat_mul]
  rw [Finset.prod_congr rfl hterm, ← Real.exp_sum]
  congr 1
  simp only [shannonH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hq : 0 < (cnt a : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr (hpos a ha)) hNpos
  rw [entTerm_of_pos hq]
  field_simp [ne_of_gt hNpos]

theorem card_typeClass_le_exp {α : Type*} [DecidableEq α] {S : Finset α} {cnt : α → ℕ} {N : ℕ}
    (hN : 0 < N) (hpos : ∀ a ∈ S, 0 < cnt a) (hsum : ∑ a ∈ S, cnt a = N) :
    ((typeClass S cnt N).card : ℝ) ≤
      Real.exp ((N : ℝ) * shannonH S (fun a => (cnt a : ℝ) / (N : ℝ))) := by
  let q : α → ℝ := fun a => (cnt a : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hqsum : ∑ a ∈ S, q a = 1 := by
    simp only [q, ← Finset.sum_div]
    have hcast : (∑ a ∈ S, (cnt a : ℝ)) = (N : ℝ) := by exact_mod_cast hsum
    rw [hcast, div_self (ne_of_gt hNpos)]
  have h1 : ∑ f ∈ Fintype.piFinset (fun _ : Fin N => S), ∏ j : Fin N, q (f j) = 1 := by
    rw [← Finset.prod_univ_sum]
    simp [hqsum]
  have hsub : typeClass S cnt N ⊆ Fintype.piFinset (fun _ : Fin N => S) := Finset.filter_subset _ _
  have hle : ∑ f ∈ typeClass S cnt N, ∏ j : Fin N, q (f j) ≤ 1 := by
    rw [← h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun f hf _ => ?_
    refine Finset.prod_nonneg fun j _ => ?_
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
  have hconst : ∑ f ∈ typeClass S cnt N, ∏ j : Fin N, q (f j) =
      ((typeClass S cnt N).card : ℝ) * ∏ a ∈ S, (q a) ^ (cnt a) := by
    rw [Finset.sum_congr rfl fun f hf => prod_eq_of_mem_typeClass hf q, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, prod_pow_eq_exp_neg_mul_shannonH hN hpos hsum] at hle
  have hexp_pos : 0 < Real.exp ((N : ℝ) * shannonH S q) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_right hle (le_of_lt hexp_pos)
  rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at this
  exact this

private lemma card_filter_update_eq {α : Type*} [DecidableEq α] {N : ℕ}
    (f : Fin N → α) (j : Fin N) (a b : α) (hab : a ≠ b) (hfa : f j = a) (x : α) :
    (Finset.univ.filter (fun i : Fin N => Function.update f j b i = x)).card =
      if x = b then (Finset.univ.filter (fun i : Fin N => f i = b)).card + 1
      else if x = a then (Finset.univ.filter (fun i : Fin N => f i = a)).card - 1
      else (Finset.univ.filter (fun i : Fin N => f i = x)).card := by
  split_ifs with hxb hxa
  · subst hxb
    have hset : Finset.univ.filter (fun i : Fin N => Function.update f j x i = x) =
        insert j (Finset.univ.filter (fun i : Fin N => f i = x)) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hset, Finset.card_insert_of_notMem]
    simp [hfa, hab]
  · subst hxa
    have hset : Finset.univ.filter (fun i : Fin N => Function.update f j b i = x) =
        (Finset.univ.filter (fun i : Fin N => f i = x)).erase j := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [hab.symm]
      · simp [hij]
    rw [hset, Finset.card_erase_of_mem]
    simp [hfa]
  · congr 1
    ext i
    by_cases hij : i = j
    · subst hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, hfa]
      exact ⟨fun h => absurd h.symm hxb, fun h => absurd h.symm hxa⟩
    · simp [Function.update_of_ne hij]

private lemma card_typeClass_swap {α : Type*} [DecidableEq α] {S : Finset α} {cnt : α → ℕ} {N : ℕ}
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hpos : 0 < cnt a) :
    let cnt' := Function.update (Function.update cnt a (cnt a - 1)) b (cnt b + 1)
    (typeClass S cnt N).card * cnt a = (typeClass S cnt' N).card * (cnt b + 1) := by
  intro cnt'
  let P₁ : Finset ((Fin N → α) × Fin N) :=
    (typeClass S cnt N ×ˢ Finset.univ).filter (fun p => p.1 p.2 = a)
  let P₂ : Finset ((Fin N → α) × Fin N) :=
    (typeClass S cnt' N ×ˢ Finset.univ).filter (fun p => p.1 p.2 = b)
  have hcard1 : P₁.card = (typeClass S cnt N).card * cnt a := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (t := typeClass S cnt N) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [← Finset.card_eq_sum_ones]
    have hbij : (P₁.filter (fun p => p.1 = f)).card =
        (Finset.univ.filter (fun j : Fin N => f j = a)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [P₁, Finset.mem_filter, Finset.mem_product] at hp
        rw [← hp.2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro j hj
        refine ⟨(f, j), ?_, rfl⟩
        simp only [P₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨hf, (Finset.mem_filter.mp hj).2⟩
    rw [hbij, (mem_typeClass.mp hf).2 a ha]
  have hcard2 : P₂.card = (typeClass S cnt' N).card * (cnt b + 1) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (t := typeClass S cnt' N) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [← Finset.card_eq_sum_ones]
    have hbij : (P₂.filter (fun p => p.1 = f)).card =
        (Finset.univ.filter (fun j : Fin N => f j = b)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [P₂, Finset.mem_filter, Finset.mem_product] at hp
        rw [← hp.2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro j hj
        refine ⟨(f, j), ?_, rfl⟩
        simp only [P₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨hf, (Finset.mem_filter.mp hj).2⟩
    have hcnt'b : cnt' b = cnt b + 1 := by simp [cnt']
    rw [hbij, (mem_typeClass.mp hf).2 b hb, hcnt'b]
  have hPeq : P₁.card = P₂.card := by
    refine Finset.card_bij (fun p _ => (Function.update p.1 p.2 b, p.2)) ?_ ?_ ?_
    · intro ⟨f, j⟩ hp
      simp only [P₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      rcases hp with ⟨hf, hfj⟩
      have hf' := mem_typeClass.mp hf
      simp only [P₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Function.update_self]
      refine mem_typeClass.mpr ⟨?_, ?_⟩
      · intro i
        by_cases hij : i = j
        · subst hij; simpa using hb
        · rw [Function.update_of_ne hij]; exact hf'.1 i
      · intro x hx
        rw [card_filter_update_eq f j a b hab hfj x]
        by_cases hxb : x = b
        · subst hxb; simp [cnt', hf'.2 x hx]
        · by_cases hxa : x = a
          · subst hxa; simp [cnt', hxb, hf'.2 x hx]
          · simp [cnt', hxb, hxa, hf'.2 x hx]
    · intro ⟨f₁, j₁⟩ hp₁ ⟨f₂, j₂⟩ hp₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hupd, rfl⟩
      simp only [P₁, Finset.mem_filter] at hp₁ hp₂
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hij : i = j₁
      · subst hij; exact hp₁.2.trans hp₂.2.symm
      · have := congrFun hupd i
        simpa [Function.update_of_ne hij] using this
    · intro ⟨g, j⟩ hp
      simp only [P₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      rcases hp with ⟨hg, hgj⟩
      have hg' := mem_typeClass.mp hg
      refine ⟨(Function.update g j a, j), ?_, ?_⟩
      · simp only [P₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          Function.update_self]
        refine mem_typeClass.mpr ⟨?_, ?_⟩
        · intro i
          by_cases hij : i = j
          · subst hij; simpa using ha
          · rw [Function.update_of_ne hij]; exact hg'.1 i
        · intro x hx
          rw [card_filter_update_eq g j b a hab.symm hgj x]
          by_cases hxa : x = a
          · subst hxa
            have h1 : cnt' x = cnt x - 1 := by simp [cnt', hab]
            simp only [↓reduceIte, hg'.2 x hx, h1]
            omega
          · by_cases hxb : x = b
            · subst hxb
              have h1 : cnt' x = cnt x + 1 := by simp [cnt']
              simp only [hxa, ↓reduceIte, hg'.2 x hx, h1]
              omega
            · have h1 : cnt' x = cnt x := by simp [cnt', hxa, hxb]
              simp only [hxa, hxb, ↓reduceIte, hg'.2 x hx, h1]
      · refine Prod.ext (funext fun i => ?_) rfl
        by_cases hij : i = j
        · subst hij; simp [hgj]
        · simp [Function.update_of_ne hij]
  linarith

theorem card_typeClass_ge_exp {α : Type*} [DecidableEq α] {S : Finset α} {w : α → ℕ} {m : ℕ}
    (hm : 0 < m) (hS : S.Nonempty) (hw : ∀ a ∈ S, 0 < w a) :
    let D : ℕ := ∑ a ∈ S, w a
    let N : ℕ := m * D
    let q : α → ℝ := fun a => (w a : ℝ) / (D : ℝ)
    Real.exp ((N : ℝ) * shannonH S q) ≤
      (((N + 1 : ℕ) : ℝ) ^ S.card) * ((typeClass S (fun a => m * w a) N).card : ℝ) := by
  intro D N q
  have hD : 0 < D := by
    rcases hS with ⟨a0, ha0⟩
    exact lt_of_lt_of_le (hw a0 ha0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha0)
  have hN : 0 < N := Nat.mul_pos hm hD
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hqpos : ∀ a ∈ S, 0 < q a := fun a ha => div_pos (Nat.cast_pos.mpr (hw a ha)) hDpos
  have hqsum : ∑ a ∈ S, q a = 1 := by
    simp only [q, ← Finset.sum_div]
    have hcast : (∑ a ∈ S, (w a : ℝ)) = (D : ℝ) := by simp [D]
    rw [hcast, div_self (ne_of_gt hDpos)]
  let Kset : Finset (S → ℕ) :=
    (Fintype.piFinset (fun _ : S => Finset.range (N + 1))).filter
      (fun k => ∑ a : S, k a = N)
  let ext (k : S → ℕ) : α → ℕ := fun a => if h : a ∈ S then k ⟨a, h⟩ else 0
  let W (k : S → ℕ) : ℝ :=
    ((typeClass S (ext k) N).card : ℝ) * ∏ a ∈ S, (q a) ^ (ext k a)
  have hsumW : ∑ k ∈ Kset, W k = 1 := by
    have h1 : ∑ f ∈ Fintype.piFinset (fun _ : Fin N => S), ∏ j : Fin N, q (f j) = 1 := by
      rw [← Finset.prod_univ_sum]; simp [hqsum]
    rw [← h1]
    let typ (f : Fin N → α) : S → ℕ := fun a => (Finset.univ.filter (fun j : Fin N => f j = a.1)).card
    have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin N => S), typ f ∈ Kset := by
      intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => ?_, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin N => f j = a.1))))
      · have hfib : ∑ a ∈ S, (Finset.univ.filter (fun j : Fin N => f j = a)).card = N := by
          simp_rw [Finset.card_eq_sum_ones]
          rw [Finset.sum_fiberwise_of_maps_to (g := f) (t := S) (fun j _ => hf j)]
          simp
        rw [← hfib]
        exact Finset.sum_attach S (fun a => (Finset.univ.filter (fun j : Fin N => f j = a)).card)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hfilt : (Fintype.piFinset (fun _ : Fin N => S)).filter (fun f => typ f = k) =
        typeClass S (ext k) N := by
      ext f
      simp only [Finset.mem_filter, typeClass, Fintype.mem_piFinset, ext, typ]
      constructor
      · rintro ⟨hf, rfl⟩
        exact ⟨hf, fun a ha => by simp [ha]⟩
      · rintro ⟨hf, hcnt⟩
        refine ⟨hf, funext fun ⟨a, ha⟩ => ?_⟩
        simpa [ha] using hcnt a ha
    rw [hfilt, Finset.sum_congr rfl fun f hf => prod_eq_of_mem_typeClass hf q,
      Finset.sum_const, nsmul_eq_mul]
  let k0 : S → ℕ := fun a => m * w a.1
  have hk0_mem : k0 ∈ Kset := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => ?_, ?_⟩
    · refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
      have hle : w a.1 ≤ D := Finset.single_le_sum (fun _ _ => Nat.zero_le _) a.2
      exact Nat.mul_le_mul_left m hle
    · change ∑ a : S, m * w a.1 = m * D
      rw [Finset.sum_coe_sort S (fun a => m * w a), ← Finset.mul_sum]
  have hKnonempty : Kset.Nonempty := ⟨k0, hk0_mem⟩
  obtain ⟨kmax, hkmax_mem, hkmax_le⟩ := Kset.exists_max_image W hKnonempty
  have hkmax_eq : kmax = k0 := by
    by_contra hne
    have hWpos : 0 < W kmax := by
      by_contra hle0
      push Not at hle0
      have hsum0 : ∑ k ∈ Kset, W k ≤ 0 :=
        Finset.sum_nonpos fun k hk => le_trans (hkmax_le k hk) hle0
      linarith
    have hsum_eq : ∑ a : S, kmax a = ∑ a : S, k0 a :=
      (Finset.mem_filter.mp hkmax_mem).2.trans (Finset.mem_filter.mp hk0_mem).2.symm
    have hex_gt : ∃ a : S, k0 a < kmax a := by
      by_contra hall
      push Not at hall
      have heq_all : ∀ a ∈ (Finset.univ : Finset S), kmax a = k0 a := by
        intro a ha
        by_contra hnea
        have hlt : kmax a < k0 a := lt_of_le_of_ne (hall a) hnea
        have hsum_lt := Finset.sum_lt_sum (fun x _ => hall x) ⟨a, ha, hlt⟩
        omega
      exact hne (funext fun a => heq_all a (Finset.mem_univ a))
    have hex_lt : ∃ b : S, kmax b < k0 b := by
      by_contra hall
      push Not at hall
      rcases hex_gt with ⟨a, ha⟩
      have hsum_lt := Finset.sum_lt_sum (fun x _ => hall x) ⟨a, Finset.mem_univ a, ha⟩
      omega
    rcases hex_gt with ⟨a, ha_gt⟩
    rcases hex_lt with ⟨b, hb_lt⟩
    have hab : a ≠ b := by
      intro heq; subst heq; omega
    have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    let k' : S → ℕ := Function.update (Function.update kmax a (kmax a - 1)) b (kmax b + 1)
    have hk'_mem : k' ∈ Kset := by
      have ha_pos : 1 ≤ kmax a := by omega
      have hsum_k' : ∑ x : S, k' x = N := by
        have h1 : ∑ x : S, k' x + kmax a + kmax b =
            ∑ x : S, kmax x + (kmax a - 1) + (kmax b + 1) := by
          have hsub1 := Finset.add_sum_erase Finset.univ k' (Finset.mem_univ b)
          have hsub2 := Finset.add_sum_erase (Finset.univ.erase b) k'
            (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
          have hsub3 := Finset.add_sum_erase Finset.univ kmax (Finset.mem_univ b)
          have hsub4 := Finset.add_sum_erase (Finset.univ.erase b) kmax
            (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
          have hrest : ∑ x ∈ (Finset.univ.erase b).erase a, k' x =
              ∑ x ∈ (Finset.univ.erase b).erase a, kmax x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
            have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [k', hxa, hxb]
          have hkb' : k' b = kmax b + 1 := by simp [k']
          have hka' : k' a = kmax a - 1 := by simp [k', hab]
          omega
        have hsum_max : ∑ x : S, kmax x = N := (Finset.mem_filter.mp hkmax_mem).2
        omega
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, hsum_k'⟩
      refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
      rw [← hsum_k']
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    have hext_k' : ext k' =
        Function.update (Function.update (ext kmax) a.1 (ext kmax a.1 - 1)) b.1 (ext kmax b.1 + 1) := by
      funext x
      by_cases hxb : x = b.1
      · subst hxb; simp [ext, k', b.2]
      · by_cases hxa : x = a.1
        · subst hxa; simp [ext, k', a.2, hxb, hab]
        · by_cases hx : x ∈ S
          · have h1 : (⟨x, hx⟩ : S) ≠ a := fun h => hxa (congrArg Subtype.val h)
            have h2 : (⟨x, hx⟩ : S) ≠ b := fun h => hxb (congrArg Subtype.val h)
            simp [ext, k', hx, hxa, hxb, h1, h2]
          · simp [ext, hx, hxa, hxb]
    have hka_pos : 0 < ext kmax a.1 := by
      have : ext kmax a.1 = kmax a := by simp [ext, a.2]
      omega
    have hswap := card_typeClass_swap (N := N) a.2 b.2 hab_val hka_pos
    rw [← hext_k'] at hswap
    have hswapR : ((typeClass S (ext kmax) N).card : ℝ) * (kmax a : ℝ) =
        ((typeClass S (ext k') N).card : ℝ) * ((kmax b : ℝ) + 1) := by
      have h1 : ext kmax a.1 = kmax a := by simp [ext, a.2]
      have h2 : ext kmax b.1 = kmax b := by simp [ext, b.2]
      rw [h1, h2] at hswap
      exact_mod_cast hswap
    have hprod_rel : (∏ x ∈ S, (q x) ^ (ext k' x)) * q a.1 =
        (∏ x ∈ S, (q x) ^ (ext kmax x)) * q b.1 := by
      have hsplit1 : ∏ x ∈ S, (q x) ^ (ext k' x) =
          (q b.1) ^ (kmax b + 1) * ((q a.1) ^ (kmax a - 1) *
            ∏ x ∈ (S.erase b.1).erase a.1, (q x) ^ (ext k' x)) := by
        rw [← Finset.mul_prod_erase S _ b.2,
          ← Finset.mul_prod_erase (S.erase b.1) _ (Finset.mem_erase.mpr ⟨hab_val, a.2⟩)]
        have hb' : ext k' b.1 = kmax b + 1 := by simp [ext, k', b.2]
        have ha' : ext k' a.1 = kmax a - 1 := by simp [ext, k', a.2, hab]
        rw [hb', ha']
      have hsplit2 : ∏ x ∈ S, (q x) ^ (ext kmax x) =
          (q b.1) ^ (kmax b) * ((q a.1) ^ (kmax a) *
            ∏ x ∈ (S.erase b.1).erase a.1, (q x) ^ (ext kmax x)) := by
        rw [← Finset.mul_prod_erase S _ b.2,
          ← Finset.mul_prod_erase (S.erase b.1) _ (Finset.mem_erase.mpr ⟨hab_val, a.2⟩)]
        have hb0 : ext kmax b.1 = kmax b := by simp [ext, b.2]
        have ha0 : ext kmax a.1 = kmax a := by simp [ext, a.2]
        rw [hb0, ha0]
      have hrest : ∏ x ∈ (S.erase b.1).erase a.1, (q x) ^ (ext k' x) =
          ∏ x ∈ (S.erase b.1).erase a.1, (q x) ^ (ext kmax x) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxa : x ≠ a.1 := (Finset.mem_erase.mp hx).1
        have hxb : x ≠ b.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rw [hext_k']
        simp [hxa, hxb]
      rw [hsplit1, hsplit2, hrest]
      have hpow_a : (q a.1) ^ (kmax a - 1) * q a.1 = (q a.1) ^ (kmax a) := by
        have hkpos : 1 ≤ kmax a := by omega
        rw [← pow_succ, Nat.sub_add_cancel hkpos]
      rw [pow_succ]
      calc (q b.1 ^ kmax b * q b.1) * (q a.1 ^ (kmax a - 1) * ∏ x ∈ (S.erase b.1).erase a.1, q x ^ ext kmax x) * q a.1
          = (q b.1 ^ kmax b * ((q a.1 ^ (kmax a - 1) * q a.1) * ∏ x ∈ (S.erase b.1).erase a.1, q x ^ ext kmax x)) * q b.1 := by ring
        _ = (q b.1 ^ kmax b * (q a.1 ^ kmax a * ∏ x ∈ (S.erase b.1).erase a.1, q x ^ ext kmax x)) * q b.1 := by rw [hpow_a]
    have hW_eq : W k' * ((kmax b : ℝ) + 1) * q a.1 = W kmax * (kmax a : ℝ) * q b.1 := by
      simp only [W]
      calc ((typeClass S (ext k') N).card : ℝ) * (∏ x ∈ S, q x ^ ext k' x) * ((kmax b : ℝ) + 1) * q a.1
          = (((typeClass S (ext k') N).card : ℝ) * ((kmax b : ℝ) + 1)) * ((∏ x ∈ S, q x ^ ext k' x) * q a.1) := by ring
        _ = (((typeClass S (ext kmax) N).card : ℝ) * (kmax a : ℝ)) * ((∏ x ∈ S, q x ^ ext kmax x) * q b.1) := by
            rw [← hswapR, hprod_rel]
        _ = ((typeClass S (ext kmax) N).card : ℝ) * (∏ x ∈ S, q x ^ ext kmax x) * (kmax a : ℝ) * q b.1 := by ring
    have hstrict : ((kmax b : ℝ) + 1) * q a.1 < (kmax a : ℝ) * q b.1 := by
      simp only [q]
      have hnat : (kmax b + 1) * (m * w a.1) < kmax a * (m * w b.1) := by
        have h1 : kmax b + 1 ≤ m * w b.1 := by exact hb_lt
        have h2 : m * w a.1 < kmax a := by exact ha_gt
        have hpos_wa : 0 < m * w a.1 := Nat.mul_pos hm (hw a.1 a.2)
        calc (kmax b + 1) * (m * w a.1)
            ≤ (m * w b.1) * (m * w a.1) := Nat.mul_le_mul_right _ h1
          _ = (m * w a.1) * (m * w b.1) := Nat.mul_comm _ _
          _ < kmax a * (m * w b.1) := Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos hm (hw b.1 b.2))
      have hnat2 : (kmax b + 1) * w a.1 < kmax a * w b.1 := by
        have : m * ((kmax b + 1) * w a.1) < m * (kmax a * w b.1) := by
          simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hnat
        exact Nat.lt_of_mul_lt_mul_left this
      have hreal : ((kmax b : ℝ) + 1) * (w a.1 : ℝ) < (kmax a : ℝ) * (w b.1 : ℝ) := by
        exact_mod_cast hnat2
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_lt_div_of_pos_right hreal hDpos
    have hWlt : W kmax < W k' := by
      have hden : 0 < ((kmax b : ℝ) + 1) * q a.1 := mul_pos (by positivity) (hqpos a.1 a.2)
      have h1 : W kmax * (((kmax b : ℝ) + 1) * q a.1) < W kmax * ((kmax a : ℝ) * q b.1) :=
        mul_lt_mul_of_pos_left hstrict hWpos
      have h2 : W kmax * (((kmax b : ℝ) + 1) * q a.1) < W k' * (((kmax b : ℝ) + 1) * q a.1) := by
        linarith
      exact lt_of_mul_lt_mul_right h2 (le_of_lt hden)
    exact not_lt_of_ge (hkmax_le k' hk'_mem) hWlt
  have h1le : (1 : ℝ) ≤ (Kset.card : ℝ) * W k0 := by
    rw [← hsumW, ← hkmax_eq]
    calc ∑ k ∈ Kset, W k ≤ ∑ _k ∈ Kset, W kmax := Finset.sum_le_sum fun k hk => hkmax_le k hk
      _ = (Kset.card : ℝ) * W kmax := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKcard : Kset.card ≤ (N + 1) ^ S.card := by
    calc Kset.card
        ≤ (Fintype.piFinset (fun _ : S => Finset.range (N + 1))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = ∏ _a : S, (Finset.range (N + 1)).card := Fintype.card_piFinset _
      _ = (N + 1) ^ S.card := by simp
  have hKcardR : (Kset.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ S.card := by exact_mod_cast hKcard
  have hWk0_nonneg : 0 ≤ W k0 := by
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun a ha => ?_)
    exact pow_nonneg (le_of_lt (hqpos a ha)) _
  have hbound1 : (1 : ℝ) ≤ (((N + 1 : ℕ) : ℝ) ^ S.card) * W k0 :=
    le_trans h1le (mul_le_mul_of_nonneg_right hKcardR hWk0_nonneg)
  have hTC_eq : typeClass S (ext k0) N = typeClass S (fun a => m * w a) N := by
    ext f
    simp only [mem_typeClass, ext, k0]
    constructor <;> rintro ⟨hf, hcnt⟩ <;> exact ⟨hf, fun a ha => by simpa [ha] using hcnt a ha⟩
  have hprod_eq : ∏ a ∈ S, (q a) ^ (ext k0 a) = Real.exp (-(N : ℝ) * shannonH S q) := by
    have hcnt_pos : ∀ a ∈ S, 0 < m * w a := fun a ha => Nat.mul_pos hm (hw a ha)
    have hcnt_sum : ∑ a ∈ S, m * w a = N := by rw [← Finset.mul_sum]
    have hq_eq : ∀ a ∈ S, ((m * w a : ℕ) : ℝ) / (N : ℝ) = q a := by
      intro a _
      simp only [q, N, Nat.cast_mul]
      have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
      field_simp [hmne, ne_of_gt hDpos]
    have h1 := prod_pow_eq_exp_neg_mul_shannonH hN hcnt_pos hcnt_sum
    have h2 : ∏ a ∈ S, (q a) ^ (ext k0 a) = ∏ a ∈ S, (((m * w a : ℕ) : ℝ) / (N : ℝ)) ^ (m * w a) := by
      refine Finset.prod_congr rfl fun a ha => ?_
      simp only [ext, k0, ha, ↓reduceDIte]
      rw [hq_eq a ha]
    have h3 : shannonH S (fun a => ((m * w a : ℕ) : ℝ) / (N : ℝ)) = shannonH S q :=
      Finset.sum_congr rfl fun a ha => by dsimp only; rw [hq_eq a ha]
    rw [h2, h1, h3]
  have hWk0 : W k0 = ((typeClass S (fun a => m * w a) N).card : ℝ) * Real.exp (-(N : ℝ) * shannonH S q) := by
    simp only [W, hTC_eq, hprod_eq]
  rw [hWk0] at hbound1
  have hexp_pos : 0 < Real.exp ((N : ℝ) * shannonH S q) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_right hbound1 (le_of_lt hexp_pos)
  rw [one_mul, mul_assoc, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at this
  exact this

lemma exists_perm_of_mem_typeClass {α : Type*} [DecidableEq α] {S : Finset α} {cnt : α → ℕ} {N : ℕ}
    {f g : Fin N → α} (hf : f ∈ typeClass S cnt N) (hg : g ∈ typeClass S cnt N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ j : Fin N, g j = f (σ j) := by
  rw [mem_typeClass] at hf hg
  have heq : ∀ a : α,
      (Finset.univ.filter (fun j : Fin N => g j = a)).card =
      (Finset.univ.filter (fun j : Fin N => f j = a)).card := by
    intro a
    by_cases ha : a ∈ S
    · rw [hg.2 a ha, hf.2 a ha]
    · have h1 : Finset.univ.filter (fun j : Fin N => g j = a) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact ha (h ▸ hg.1 j)
      have h2 : Finset.univ.filter (fun j : Fin N => f j = a) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact ha (h ▸ hf.1 j)
      rw [h1, h2]
  let e (a : α) :
      {j : Fin N // j ∈ Finset.univ.filter (fun i => g i = a)} ≃
      {j : Fin N // j ∈ Finset.univ.filter (fun i => f i = a)} :=
    Finset.equivOfCardEq (heq a)
  let toF (j : Fin N) : Fin N := (e (g j) ⟨j, by simp⟩).1
  let invF (i : Fin N) : Fin N := ((e (f i)).symm ⟨i, by simp⟩).1
  have hfto : ∀ j, f (toF j) = g j := fun j => (Finset.mem_filter.mp (e (g j) ⟨j, by simp⟩).2).2
  have hginv : ∀ i, g (invF i) = f i := fun i => (Finset.mem_filter.mp ((e (f i)).symm ⟨i, by simp⟩).2).2
  have hleft : Function.LeftInverse invF toF := by
    intro j
    dsimp only [invF, toF]
    have hcast : ∀ (a b : α) (x : {k : Fin N // k ∈ Finset.univ.filter (fun i => f i = a)})
        (hba : b = a), ((e b).symm ⟨x.1, by subst hba; exact x.2⟩).1 = ((e a).symm x).1 := by
      rintro a _ x rfl; rfl
    rw [hcast (g j) (f (e (g j) ⟨j, by simp⟩).1) (e (g j) ⟨j, by simp⟩) (hfto j),
      Equiv.symm_apply_apply]
  have hright : Function.RightInverse invF toF := by
    intro i
    dsimp only [invF, toF]
    have hcast : ∀ (a b : α) (x : {k : Fin N // k ∈ Finset.univ.filter (fun j => g j = a)})
        (hba : b = a), (e b ⟨x.1, by subst hba; exact x.2⟩).1 = (e a x).1 := by
      rintro a _ x rfl; rfl
    rw [hcast (f i) (g ((e (f i)).symm ⟨i, by simp⟩).1) ((e (f i)).symm ⟨i, by simp⟩) (hginv i),
      Equiv.apply_symm_apply]
  exact ⟨⟨toF, invF, hleft, hright⟩, fun j => (hfto j).symm⟩

private lemma perm_mem_typeClass {α : Type*} [DecidableEq α] {S : Finset α} {cnt : α → ℕ} {N : ℕ}
    {f : Fin N → α} (hf : f ∈ typeClass S cnt N) (σ : Equiv.Perm (Fin N)) :
    (fun j => f (σ j)) ∈ typeClass S cnt N := by
  rw [mem_typeClass] at hf ⊢
  refine ⟨fun j => hf.1 (σ j), fun a ha => ?_⟩
  rw [← hf.2 a ha]
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro _ _ _ _ h; exact σ.injective h
  · intro i hi
    refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply i⟩
    simpa using (Finset.mem_filter.mp hi).2

theorem image_proj_eq_typeClass {α β : Type*} [DecidableEq α] [DecidableEq β]
    {Ω : Finset α} {w : α → ℕ} {m : ℕ} (hm : 0 < m) (hΩ : Ω.Nonempty)
    (hw : ∀ z ∈ Ω, 0 < w z) (φ : α → β) :
    let D := ∑ z ∈ Ω, w z
    let N := m * D
    let E_N := typeClass Ω (fun z => m * w z) N
    let Ω_φ := Ω.image φ
    let w_φ (x : β) := ∑ z ∈ Ω with φ z = x, w z
    E_N.image (fun f j => φ (f j)) = typeClass Ω_φ (fun x => m * w_φ x) N := by
  intro D N E_N Ω_φ w_φ
  have hsub : E_N.image (fun f j => φ (f j)) ⊆ typeClass Ω_φ (fun x => m * w_φ x) N := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    rw [mem_typeClass] at hf ⊢
    refine ⟨fun j => Finset.mem_image_of_mem φ (hf.1 j), fun x _ => ?_⟩
    have hsplit : (Finset.univ.filter (fun j : Fin N => φ (f j) = x)).card =
        ∑ z ∈ Ω with φ z = x, (Finset.univ.filter (fun j : Fin N => f j = z)).card := by
      simp_rw [Finset.card_eq_sum_ones]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Ω.filter (fun z => φ z = x))
        (fun j hj => Finset.mem_filter.mpr ⟨hf.1 j, (Finset.mem_filter.mp hj).2⟩)]
      refine Finset.sum_congr rfl fun z hz => ?_
      congr 1; ext j
      have hfz : φ z = x := (Finset.mem_filter.mp hz).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hfz, h⟩⟩
    rw [hsplit]
    calc ∑ z ∈ Ω with φ z = x, (Finset.univ.filter (fun j : Fin N => f j = z)).card
        = ∑ z ∈ Ω with φ z = x, m * w z :=
          Finset.sum_congr rfl fun z hz => hf.2 z (Finset.mem_filter.mp hz).1
      _ = m * w_φ x := by rw [← Finset.mul_sum]
  have hEne : E_N.Nonempty := by
    have hlow := card_typeClass_ge_exp hm hΩ hw
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ((E_N.card : ℕ) : ℝ) = 0 := by simp [hemp]
    have hexp : 0 < Real.exp ((N : ℝ) * shannonH Ω (fun a => (w a : ℝ) / (D : ℝ))) := Real.exp_pos _
    linarith [show (((N + 1 : ℕ) : ℝ) ^ Ω.card) * (E_N.card : ℝ) = 0 by simp [hzero]]
  refine Finset.Subset.antisymm hsub fun g hg => ?_
  rcases hEne with ⟨f0, hf0⟩
  have hg0 : (fun j => φ (f0 j)) ∈ typeClass Ω_φ (fun x => m * w_φ x) N :=
    hsub (Finset.mem_image_of_mem _ hf0)
  obtain ⟨σ, hσ⟩ := exists_perm_of_mem_typeClass hg0 hg
  refine Finset.mem_image.mpr ⟨fun j => f0 (σ j), perm_mem_typeClass hf0 σ, ?_⟩
  funext j; exact (hσ j).symm

theorem card_filter_proj_mem_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    {Ω : Finset α} {w : α → ℕ} {m : ℕ} (hm : 0 < m) (hΩ : Ω.Nonempty)
    (hw : ∀ z ∈ Ω, 0 < w z) (φ : α → β) :
    let D := ∑ z ∈ Ω, w z
    let N := m * D
    let E_N := typeClass Ω (fun z => m * w z) N
    let proj : (Fin N → α) → (Fin N → β) := fun f j => φ (f j)
    let P_N := E_N.image proj
    ∀ Bad ⊆ P_N,
      ((E_N.filter (fun f => proj f ∈ Bad)).card : ℝ) * (P_N.card : ℝ) =
        (Bad.card : ℝ) * (E_N.card : ℝ) := by
  intro D N E_N proj P_N Bad hBad
  have hPeq := image_proj_eq_typeClass hm hΩ hw φ
  dsimp only at hPeq
  have hfib_eq : ∀ g₁ ∈ P_N, ∀ g₂ ∈ P_N,
      (E_N.filter (fun f => proj f = g₁)).card = (E_N.filter (fun f => proj f = g₂)).card := by
    intro g₁ hg₁ g₂ hg₂
    change g₁ ∈ E_N.image (fun f j => φ (f j)) at hg₁
    change g₂ ∈ E_N.image (fun f j => φ (f j)) at hg₂
    rw [hPeq] at hg₁ hg₂
    obtain ⟨σ, hσ⟩ := exists_perm_of_mem_typeClass hg₁ hg₂
    refine Finset.card_bij (fun f _ j => f (σ j)) ?_ ?_ ?_
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfE, hfg⟩
      refine Finset.mem_filter.mpr ⟨perm_mem_typeClass hfE σ, funext fun j => ?_⟩
      change φ (f (σ j)) = g₂ j
      rw [hσ j, ← hfg]
    · intro f₁ _ f₂ _ heq
      funext i
      have := congrFun heq (σ.symm i)
      simpa using this
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfE, hfg⟩
      refine ⟨fun i => f (σ.symm i), Finset.mem_filter.mpr ⟨perm_mem_typeClass hfE σ.symm, funext fun i => ?_⟩, ?_⟩
      · change φ (f (σ.symm i)) = g₁ i
        have := congrFun hfg (σ.symm i)
        change φ (f (σ.symm i)) = g₂ (σ.symm i) at this
        rw [this, hσ (σ.symm i), σ.apply_symm_apply]
      · funext j; simp
  by_cases hPemp : P_N = ∅
  · have hBemp : Bad = ∅ := Finset.subset_empty.mp (hPemp ▸ hBad)
    simp [hPemp, hBemp]
  · obtain ⟨g0, hg0⟩ := Finset.nonempty_iff_ne_empty.mpr hPemp
    let d := (E_N.filter (fun f => proj f = g0)).card
    have hsum_P : E_N.card = P_N.card * d := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := proj) (t := P_N)
        (fun f hf => Finset.mem_image_of_mem proj hf)]
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [← Finset.card_eq_sum_ones, hfib_eq g hg g0 hg0]
    have hsum_Bad : (E_N.filter (fun f => proj f ∈ Bad)).card = Bad.card * d := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Bad)
        (fun f hf => (Finset.mem_filter.mp hf).2)]
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hfilt : (E_N.filter (fun f => proj f ∈ Bad)).filter (fun f => proj f = g) =
          E_N.filter (fun f => proj f = g) := by
        ext f; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hg⟩, h.2⟩⟩
      rw [hfilt, ← Finset.card_eq_sum_ones, hfib_eq g (hBad hg) g0 hg0]
    have hnat : (E_N.filter (fun f => proj f ∈ Bad)).card * P_N.card = Bad.card * E_N.card := by
      rw [hsum_Bad, hsum_P]; ring
    exact_mod_cast hnat

theorem fiber_card_le_exp_diff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {Ω : Finset α} {w : α → ℕ} {m : ℕ} (hm : 0 < m) (hΩ : Ω.Nonempty)
    (hw : ∀ z ∈ Ω, 0 < w z) (φ : α → β) :
    let D := ∑ z ∈ Ω, w z
    let N := m * D
    let E_N := typeClass Ω (fun z => m * w z) N
    let Ω_φ := Ω.image φ
    let w_φ (x : β) := ∑ z ∈ Ω with φ z = x, w z
    let q (z : α) : ℝ := (w z : ℝ) / (D : ℝ)
    let q_φ (x : β) : ℝ := (w_φ x : ℝ) / (D : ℝ)
    ∀ g : Fin N → β,
      ((E_N.filter (fun f => (fun j => φ (f j)) = g)).card : ℝ) ≤
        Real.exp ((N : ℝ) * (shannonH Ω q - shannonH Ω_φ q_φ)) := by
  intro D N E_N Ω_φ w_φ q q_φ g
  have hD : 0 < D := by
    rcases hΩ with ⟨z0, hz0⟩
    exact lt_of_lt_of_le (hw z0 hz0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz0)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hwφ_pos : ∀ x ∈ Ω_φ, 0 < w_φ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact lt_of_lt_of_le (hw z hz)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hz, rfl⟩))
  let Fib := E_N.filter (fun f => (fun j => φ (f j)) = g)
  by_cases hFemp : Fib = ∅
  · simp [Fib, hFemp, le_of_lt (Real.exp_pos _)]
  · obtain ⟨f0, hf0⟩ := Finset.nonempty_iff_ne_empty.mpr hFemp
    have hg_mem : ∀ j : Fin N, g j ∈ Ω_φ := by
      intro j
      have h1 := (Finset.mem_filter.mp hf0).2
      have h2 := (mem_typeClass.mp (Finset.mem_filter.mp hf0).1).1 j
      rw [← congrFun h1 j]
      exact Finset.mem_image_of_mem φ h2
    let condSet (x : β) : Finset α := Ω.filter (fun z => φ z = x)
    let condP (z : α) : ℝ := (w z : ℝ) / (w_φ (φ z) : ℝ)
    have hcond_sum : ∀ j : Fin N, ∑ z ∈ condSet (g j), condP z = 1 := by
      intro j
      have hpos_gj : (0 : ℝ) < (w_φ (g j) : ℝ) := Nat.cast_pos.mpr (hwφ_pos (g j) (hg_mem j))
      have hnum : ∑ z ∈ condSet (g j), condP z =
          (∑ z ∈ condSet (g j), (w z : ℝ)) / (w_φ (g j) : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z hz => ?_
        simp only [condP, (Finset.mem_filter.mp hz).2]
      rw [hnum]
      have hcast : (∑ z ∈ condSet (g j), (w z : ℝ)) = (w_φ (g j) : ℝ) := by
        simp [condSet, w_φ]
      rw [hcast, div_self (ne_of_gt hpos_gj)]
    have h1 : ∑ f ∈ Fintype.piFinset (fun j : Fin N => condSet (g j)), ∏ j : Fin N, condP (f j) = 1 := by
      rw [← Finset.prod_univ_sum]
      simp [hcond_sum]
    have hsub : Fib ⊆ Fintype.piFinset (fun j : Fin N => condSet (g j)) := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfE, hfg⟩
      refine Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨(mem_typeClass.mp hfE).1 j, congrFun hfg j⟩
    have hle : ∑ f ∈ Fib, ∏ j : Fin N, condP (f j) ≤ 1 := by
      rw [← h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => ?_
      refine Finset.prod_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hprod_fib : ∀ f ∈ Fib,
        ∏ j : Fin N, condP (f j) = Real.exp (-(N : ℝ) * (shannonH Ω q - shannonH Ω_φ q_φ)) := by
      intro f hf
      have hfE := (Finset.mem_filter.mp hf).1
      rw [prod_eq_of_mem_typeClass hfE condP]
      have hterm : ∀ z ∈ Ω, (condP z) ^ (m * w z) =
          Real.exp ((m * w z : ℝ) * (Real.log (q z) - Real.log (q_φ (φ z)))) := by
        intro z hz
        have hqz : 0 < q z := div_pos (Nat.cast_pos.mpr (hw z hz)) hDpos
        have hqφ : 0 < q_φ (φ z) :=
          div_pos (Nat.cast_pos.mpr (hwφ_pos (φ z) (Finset.mem_image_of_mem φ hz))) hDpos
        have hcond_eq : condP z = q z / q_φ (φ z) := by
          simp only [condP, q, q_φ]
          field_simp [ne_of_gt hDpos]
        rw [hcond_eq, ← Real.log_div (ne_of_gt hqz) (ne_of_gt hqφ)]
        have hpos_div : 0 < q z / q_φ (φ z) := div_pos hqz hqφ
        conv_lhs => rw [← Real.exp_log hpos_div]
        rw [← Real.exp_nat_mul]
        push_cast; rfl
      rw [Finset.prod_congr rfl hterm, ← Real.exp_sum]
      congr 1
      have hN_eq : (N : ℝ) = (m : ℝ) * (D : ℝ) := by simp [N]
      have hsum_split : ∑ z ∈ Ω, (m * w z : ℝ) * (Real.log (q z) - Real.log (q_φ (φ z))) =
          (∑ z ∈ Ω, (m * w z : ℝ) * Real.log (q z)) -
          (∑ z ∈ Ω, (m * w z : ℝ) * Real.log (q_φ (φ z))) := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
      have hpart1 : ∑ z ∈ Ω, (m * w z : ℝ) * Real.log (q z) = -(N : ℝ) * shannonH Ω q := by
        simp only [shannonH, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hqz : 0 < q z := div_pos (Nat.cast_pos.mpr (hw z hz)) hDpos
        rw [entTerm_of_pos hqz, hN_eq]
        simp only [q]; field_simp [ne_of_gt hDpos]
      have hpart2 : ∑ z ∈ Ω, (m * w z : ℝ) * Real.log (q_φ (φ z)) = -(N : ℝ) * shannonH Ω_φ q_φ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Ω_φ) (fun z hz => Finset.mem_image_of_mem φ hz)]
        simp only [shannonH, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hqφ : 0 < q_φ x := div_pos (Nat.cast_pos.mpr (hwφ_pos x hx)) hDpos
        rw [entTerm_of_pos hqφ, hN_eq]
        calc ∑ z ∈ Ω with φ z = x, (m : ℝ) * (w z : ℝ) * Real.log (q_φ (φ z))
            = ∑ z ∈ Ω with φ z = x, (m : ℝ) * (w z : ℝ) * Real.log (q_φ x) :=
              Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
          _ = (m : ℝ) * (∑ z ∈ Ω with φ z = x, (w z : ℝ)) * Real.log (q_φ x) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = -((m : ℝ) * (D : ℝ)) * (-q_φ x * Real.log (q_φ x)) := by
              have hcast : (∑ z ∈ Ω with φ z = x, (w z : ℝ)) = (w_φ x : ℝ) := by simp [w_φ]
              rw [hcast]; simp only [q_φ]; field_simp [ne_of_gt hDpos]
      rw [hsum_split, hpart1, hpart2]; ring
    rw [Finset.sum_congr rfl hprod_fib, Finset.sum_const, nsmul_eq_mul] at hle
    have hexp_pos : 0 < Real.exp ((N : ℝ) * (shannonH Ω q - shannonH Ω_φ q_φ)) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hexp_pos)
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at this
    exact this

theorem shannonH_pushforward_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {Ω : Finset α} {p : α → ℝ} (hp : ∀ z ∈ Ω, 0 < p z) (φ : α → β) :
    let Ω_φ := Ω.image φ
    let p_φ (x : β) := ∑ z ∈ Ω with φ z = x, p z
    shannonH Ω_φ p_φ ≤ shannonH Ω p := by
  intro Ω_φ p_φ
  have hpφ_pos : ∀ x ∈ Ω_φ, 0 < p_φ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact lt_of_lt_of_le (hp z hz)
      (Finset.single_le_sum (fun u hu => le_of_lt (hp u (Finset.mem_filter.mp hu).1))
        (Finset.mem_filter.mpr ⟨hz, rfl⟩))
  simp only [shannonH]
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Ω_φ) (fun z hz => Finset.mem_image_of_mem φ hz)]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [entTerm_of_pos (hpφ_pos x hx)]
  have h1 : -p_φ x * Real.log (p_φ x) = ∑ z ∈ Ω with φ z = x, (-p z * Real.log (p_φ x)) := by
    simp only [p_φ, Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
  rw [h1]
  refine Finset.sum_le_sum fun z hz => ?_
  have hzΩ : z ∈ Ω := (Finset.mem_filter.mp hz).1
  rw [entTerm_of_pos (hp z hzΩ)]
  have hle : p z ≤ p_φ x :=
    Finset.single_le_sum (fun u hu => le_of_lt (hp u (Finset.mem_filter.mp hu).1)) hz
  have hlog : Real.log (p z) ≤ Real.log (p_φ x) := Real.log_le_log (hp z hzΩ) hle
  nlinarith [hp z hzΩ]

end C3bLower
