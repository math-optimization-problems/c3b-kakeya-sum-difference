module

public import C3bLower.EntropyLimit
public import C3bLower.DiscreteGaussian
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

namespace C3bLower

open Filter Topology

lemma shannonH_le_gibbs {α : Type*} {S : Finset α} {r u : α → ℝ} {U : ℝ}
    (hr_pos : ∀ a ∈ S, 0 < r a) (hr_sum : ∑ a ∈ S, r a = 1)
    (hu_pos : ∀ a ∈ S, 0 < u a) (hU_pos : 0 < U) (hu_sum : ∑ a ∈ S, u a ≤ U) :
    shannonH S r ≤ Real.log U - ∑ a ∈ S, r a * Real.log (u a) := by
  have hkl : ∑ a ∈ S, r a * Real.log (u a / (U * r a)) ≤ 0 := by
    have h1 : ∑ a ∈ S, r a * Real.log (u a / (U * r a)) ≤
        ∑ a ∈ S, r a * (u a / (U * r a) - 1) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have harg : 0 < u a / (U * r a) := div_pos (hu_pos a ha) (mul_pos hU_pos (hr_pos a ha))
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos harg) (le_of_lt (hr_pos a ha))
    refine le_trans h1 ?_
    have h2 : ∑ a ∈ S, r a * (u a / (U * r a) - 1) = (∑ a ∈ S, u a) / U - ∑ a ∈ S, r a := by
      have hterm : ∀ a ∈ S, r a * (u a / (U * r a) - 1) = u a / U - r a := by
        intro a ha
        have hrne : r a ≠ 0 := ne_of_gt (hr_pos a ha)
        have hUne : U ≠ 0 := ne_of_gt hU_pos
        field_simp [hrne, hUne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_div]
    rw [h2, hr_sum]
    have hdiv : (∑ a ∈ S, u a) / U ≤ 1 := (div_le_one hU_pos).mpr hu_sum
    linarith
  have hexpand : ∑ a ∈ S, r a * Real.log (u a / (U * r a)) =
      (∑ a ∈ S, r a * Real.log (u a)) - Real.log U + shannonH S r := by
    have hterm : ∀ a ∈ S, r a * Real.log (u a / (U * r a)) =
        r a * Real.log (u a) - r a * Real.log U + entTerm (r a) := by
      intro a ha
      rw [Real.log_div (ne_of_gt (hu_pos a ha)) (ne_of_gt (mul_pos hU_pos (hr_pos a ha))),
        Real.log_mul (ne_of_gt hU_pos) (ne_of_gt (hr_pos a ha)), entTerm_of_pos (hr_pos a ha)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hr_sum, one_mul]
    rfl
  linarith


private lemma parity_ent_split {α : Type*} [DecidableEq α] {S0 S1 : Finset α}
    (hdisj : Disjoint S0 S1) {q0 q1 : α → ℝ}
    (hq0 : ∀ a ∈ S0, 0 < q0 a) (hq1 : ∀ a ∈ S1, 0 < q1 a)
    (hsum0 : ∑ a ∈ S0, q0 a = 1) (hsum1 : ∑ a ∈ S1, q1 a = 1) :
    let q (a : α) : ℝ := (if a ∈ S0 then q0 a / 2 else 0) + (if a ∈ S1 then q1 a / 2 else 0)
    shannonH (S0 ∪ S1) q = Real.log 2 + (shannonH S0 q0 + shannonH S1 q1) / 2 := by
  intro q
  change ∑ a ∈ S0 ∪ S1, entTerm (q a) = Real.log 2 + (shannonH S0 q0 + shannonH S1 q1) / 2
  rw [Finset.sum_union hdisj]
  have hpart0 : ∑ a ∈ S0, entTerm (q a) = Real.log 2 / 2 + shannonH S0 q0 / 2 := by
    have hterm : ∀ a ∈ S0, entTerm (q a) = (q0 a / 2) * Real.log 2 + entTerm (q0 a) / 2 := by
      intro a ha
      have hnot1 : a ∉ S1 := Finset.disjoint_left.mp hdisj ha
      have hqa : q a = q0 a / 2 := by simp [q, ha, hnot1]
      rw [hqa, entTerm_of_pos (div_pos (hq0 a ha) (by norm_num)),
        entTerm_of_pos (hq0 a ha), Real.log_div (ne_of_gt (hq0 a ha)) (by norm_num)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      hsum0, ← Finset.sum_div]
    simp only [shannonH]; ring
  have hpart1 : ∑ a ∈ S1, entTerm (q a) = Real.log 2 / 2 + shannonH S1 q1 / 2 := by
    have hterm : ∀ a ∈ S1, entTerm (q a) = (q1 a / 2) * Real.log 2 + entTerm (q1 a) / 2 := by
      intro a ha
      have hnot0 : a ∉ S0 := Finset.disjoint_right.mp hdisj ha
      have hqa : q a = q1 a / 2 := by simp [q, ha, hnot0]
      rw [hqa, entTerm_of_pos (div_pos (hq1 a ha) (by norm_num)),
        entTerm_of_pos (hq1 a ha), Real.log_div (ne_of_gt (hq1 a ha)) (by norm_num)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      hsum1, ← Finset.sum_div]
    simp only [shannonH]; ring
  rw [hpart0, hpart1]; ring

private lemma shannonH_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} {p : α → ℝ} {q : β → ℝ}
    (hp : ∀ a ∈ S, 0 < p a) (hq : ∀ b ∈ T, 0 < q b)
    (hsp : ∑ a ∈ S, p a = 1) (hsq : ∑ b ∈ T, q b = 1) :
    shannonH (S ×ˢ T) (fun z => p z.1 * q z.2) = shannonH S p + shannonH T q := by
  simp only [shannonH, Finset.sum_product]
  have hterm : ∀ a ∈ S, ∀ b ∈ T, entTerm (p a * q b) = entTerm (p a) * q b + p a * entTerm (q b) := by
    intro a ha b hb
    rw [entTerm_of_pos (mul_pos (hp a ha) (hq b hb)), entTerm_of_pos (hp a ha),
      entTerm_of_pos (hq b hb), Real.log_mul (ne_of_gt (hp a ha)) (ne_of_gt (hq b hb))]
    ring
  calc ∑ a ∈ S, ∑ b ∈ T, entTerm (p a * q b)
      = ∑ a ∈ S, ∑ b ∈ T, (entTerm (p a) * q b + p a * entTerm (q b)) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb
    _ = (∑ a ∈ S, entTerm (p a)) * (∑ b ∈ T, q b) + (∑ a ∈ S, p a) * (∑ b ∈ T, entTerm (q b)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ a ∈ S, entTerm (p a)) + ∑ b ∈ T, entTerm (q b) := by
        rw [hsq, mul_one, hsp, one_mul]

private lemma shannonH_image_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {f : α → β} {q : β → ℝ} (hinj : Set.InjOn f S) :
    shannonH (S.image f) q = shannonH S (fun a => q (f a)) :=
  Finset.sum_image fun _ ha _ hb h => hinj ha hb h

private noncomputable def HbarP (n : ℕ) : ℝ :=
  (H_gauss false (3 / ((n : ℝ) + 1)) (n + 1) + H_gauss true (3 / ((n : ℝ) + 1)) (n + 1)) / 2

private noncomputable def HbarQ (n : ℕ) : ℝ :=
  (H_gauss false (1 / ((n : ℝ) + 1)) (n + 1) + H_gauss true (1 / ((n : ℝ) + 1)) (n + 1)) / 2

private noncomputable def E2_n (n : ℕ) : ℝ :=
  ((M2_gauss false (3 / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1) +
    M2_gauss true (3 / ((n : ℝ) + 1)) (n + 1) / Z_gauss true (3 / ((n : ℝ) + 1)) (n + 1)) / 2) +
  ((M2_gauss false (1 / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) +
    M2_gauss true (1 / ((n : ℝ) + 1)) (n + 1) / Z_gauss true (1 / ((n : ℝ) + 1)) (n + 1)) / 2)

private noncomputable def upperX (n : ℕ) : ℝ :=
  Real.log (Z_gauss false ((3 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) (2 * (n + 1) + 1)) +
  (3 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) * E2_n n

private lemma gaussian_step_ineq {c : ℝ}
    (hc : ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
      E ⊆ A ×ˢ B →
      ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
        (max (A.card : ℝ) (max (B.card : ℝ) ((E.image (fun p => p.1 + p.2)).card : ℝ))) ^ c)
    (n : ℕ) :
    Real.log 2 + (HbarQ n - HbarP n) ≤ c * max (upperX n - HbarP n) (Real.log 2) := by
  have hc1 : 1 ≤ c := one_le_of_kakeya_bound hc
  have hc0 : 0 ≤ c := by linarith only [hc1]
  let L : ℕ := n + 1
  have hL : 1 ≤ L := Nat.succ_pos n
  let α : ℝ := 1 / ((n : ℝ) + 1)
  have hα : 0 < α := by positivity
  let pU0 (u : ℤ) : ℝ := Real.exp (-(3 * α) * (shift false u) ^ 2) / Z_gauss false (3 * α) L
  let pU1 (u : ℤ) : ℝ := Real.exp (-(3 * α) * (shift true u) ^ 2) / Z_gauss true (3 * α) L
  let pV0 (v : ℤ) : ℝ := Real.exp (-α * (shift false v) ^ 2) / Z_gauss false α L
  let pV1 (v : ℤ) : ℝ := Real.exp (-α * (shift true v) ^ 2) / Z_gauss true α L
  have hpU0_pos : ∀ u ∈ dIdx false L, 0 < pU0 u := fun _ _ => div_pos (Real.exp_pos _) (Z_gauss_pos _ _ hL)
  have hpU1_pos : ∀ u ∈ dIdx true L, 0 < pU1 u := fun _ _ => div_pos (Real.exp_pos _) (Z_gauss_pos _ _ hL)
  have hpV0_pos : ∀ v ∈ dIdx false L, 0 < pV0 v := fun _ _ => div_pos (Real.exp_pos _) (Z_gauss_pos _ _ hL)
  have hpV1_pos : ∀ v ∈ dIdx true L, 0 < pV1 v := fun _ _ => div_pos (Real.exp_pos _) (Z_gauss_pos _ _ hL)
  have hpU0_sum : ∑ u ∈ dIdx false L, pU0 u = 1 := by
    simp only [pU0, ← Finset.sum_div]; exact div_self (ne_of_gt (Z_gauss_pos _ _ hL))
  have hpU1_sum : ∑ u ∈ dIdx true L, pU1 u = 1 := by
    simp only [pU1, ← Finset.sum_div]; exact div_self (ne_of_gt (Z_gauss_pos _ _ hL))
  have hpV0_sum : ∑ v ∈ dIdx false L, pV0 v = 1 := by
    simp only [pV0, ← Finset.sum_div]; exact div_self (ne_of_gt (Z_gauss_pos _ _ hL))
  have hpV1_sum : ∑ v ∈ dIdx true L, pV1 v = 1 := by
    simp only [pV1, ← Finset.sum_div]; exact div_self (ne_of_gt (Z_gauss_pos _ _ hL))
  let map0 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, p.1 - p.2)
  let map1 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2 + 1, p.1 - p.2)
  let Ω0 := (dIdx false L ×ˢ dIdx false L).image map0
  let Ω1 := (dIdx true L ×ˢ dIdx true L).image map1
  let Ω := Ω0 ∪ Ω1
  have hmap0_inj : Function.Injective map0 := fun ⟨u1, v1⟩ ⟨u2, v2⟩ h => by
    simp only [map0, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hmap1_inj : Function.Injective map1 := fun ⟨u1, v1⟩ ⟨u2, v2⟩ h => by
    simp only [map1, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hdisjΩ : Disjoint Ω0 Ω1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz0 with ⟨⟨u0, v0⟩, _, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨⟨u1, v1⟩, _, h1⟩
    simp only [map0, map1, Prod.mk.injEq] at h1
    omega
  let q0 (z : ℤ × ℤ) : ℝ := pU0 ((z.1 + z.2) / 2) * pV0 ((z.1 - z.2) / 2)
  let q1 (z : ℤ × ℤ) : ℝ := pU1 ((z.1 + z.2 - 1) / 2) * pV1 ((z.1 - z.2 - 1) / 2)
  let p (z : ℤ × ℤ) : ℝ := (if z ∈ Ω0 then q0 z / 2 else 0) + (if z ∈ Ω1 then q1 z / 2 else 0)
  have hq0_map : ∀ u v : ℤ, q0 (map0 (u, v)) = pU0 u * pV0 v := fun u v => by
    simp only [q0, map0]
    have h1 : (u + v + (u - v)) / 2 = u := by omega
    have h2 : (u + v - (u - v)) / 2 = v := by omega
    rw [h1, h2]
  have hq1_map : ∀ u v : ℤ, q1 (map1 (u, v)) = pU1 u * pV1 v := fun u v => by
    simp only [q1, map1]
    have h1 : (u + v + 1 + (u - v) - 1) / 2 = u := by omega
    have h2 : (u + v + 1 - (u - v) - 1) / 2 = v := by omega
    rw [h1, h2]
  have hq0_pos : ∀ z ∈ Ω0, 0 < q0 z := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨u, v⟩, huv, rfl⟩
    rw [hq0_map]; exact mul_pos (hpU0_pos u (Finset.mem_product.mp huv).1) (hpV0_pos v (Finset.mem_product.mp huv).2)
  have hq1_pos : ∀ z ∈ Ω1, 0 < q1 z := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨u, v⟩, huv, rfl⟩
    rw [hq1_map]; exact mul_pos (hpU1_pos u (Finset.mem_product.mp huv).1) (hpV1_pos v (Finset.mem_product.mp huv).2)
  have hq0_sum : ∑ z ∈ Ω0, q0 z = 1 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hmap0_inj h)]
    simp_rw [hq0_map, Finset.sum_product, ← Finset.mul_sum, hpV0_sum, mul_one, hpU0_sum]
  have hq1_sum : ∑ z ∈ Ω1, q1 z = 1 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hmap1_inj h)]
    simp_rw [hq1_map, Finset.sum_product, ← Finset.mul_sum, hpV1_sum, mul_one, hpU1_sum]
  have hp_pos : ∀ z ∈ Ω, 0 < p z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz0 | hz1
    · have hnot1 : z ∉ Ω1 := Finset.disjoint_left.mp hdisjΩ hz0
      simp only [p, hz0, hnot1, ↓reduceIte, add_zero]; exact div_pos (hq0_pos z hz0) (by norm_num)
    · have hnot0 : z ∉ Ω0 := Finset.disjoint_right.mp hdisjΩ hz1
      simp only [p, hz1, hnot0, ↓reduceIte, zero_add]; exact div_pos (hq1_pos z hz1) (by norm_num)
  have hp_sum : ∑ z ∈ Ω, p z = 1 := by
    rw [Finset.sum_union hdisjΩ]
    have h0 : ∑ z ∈ Ω0, p z = 1 / 2 := by
      have : ∑ z ∈ Ω0, p z = ∑ z ∈ Ω0, q0 z / 2 :=
        Finset.sum_congr rfl fun z hz => by simp [p, hz, Finset.disjoint_left.mp hdisjΩ hz]
      rw [this, ← Finset.sum_div, hq0_sum]
    have h1 : ∑ z ∈ Ω1, p z = 1 / 2 := by
      have : ∑ z ∈ Ω1, p z = ∑ z ∈ Ω1, q1 z / 2 :=
        Finset.sum_congr rfl fun z hz => by simp [p, hz, Finset.disjoint_right.mp hdisjΩ hz]
      rw [this, ← Finset.sum_div, hq1_sum]
    linarith only [h0, h1]
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨u0, hu0⟩ := dIdx_nonempty false hL
    exact ⟨map0 (u0, u0), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu0, hu0⟩))⟩
  have hHXY : shannonH Ω p = Real.log 2 + HbarP n + HbarQ n := by
    have h1 := parity_ent_split hdisjΩ hq0_pos hq1_pos hq0_sum hq1_sum
    have hH0 : shannonH Ω0 q0 = H_gauss false (3 * α) L + H_gauss false α L := by
      rw [shannonH_image_injOn hmap0_inj.injOn]
      have heq : shannonH (dIdx false L ×ˢ dIdx false L) (fun z => q0 (map0 z)) =
          shannonH (dIdx false L ×ˢ dIdx false L) (fun z => pU0 z.1 * pV0 z.2) :=
        Finset.sum_congr rfl fun ⟨u, v⟩ _ => by dsimp only; rw [hq0_map]
      rw [heq, shannonH_product hpU0_pos hpV0_pos hpU0_sum hpV0_sum]; rfl
    have hH1 : shannonH Ω1 q1 = H_gauss true (3 * α) L + H_gauss true α L := by
      rw [shannonH_image_injOn hmap1_inj.injOn]
      have heq : shannonH (dIdx true L ×ˢ dIdx true L) (fun z => q1 (map1 z)) =
          shannonH (dIdx true L ×ˢ dIdx true L) (fun z => pU1 z.1 * pV1 z.2) :=
        Finset.sum_congr rfl fun ⟨u, v⟩ _ => by dsimp only; rw [hq1_map]
      rw [heq, shannonH_product hpU1_pos hpV1_pos hpU1_sum hpV1_sum]; rfl
    have h3α : 3 * α = 3 / ((n : ℝ) + 1) := by simp only [α]; ring
    rw [h1, hH0, hH1, h3α]
    simp only [HbarP, HbarQ, L, α]; ring
  have hHS : shannonH (Ω.image (fun z => z.1 + z.2)) (fun s => ∑ z ∈ Ω with z.1 + z.2 = s, p z) =
      Real.log 2 + HbarP n := by
    let S0 := (dIdx false L).image (fun u : ℤ => 2 * u)
    let S1 := (dIdx true L).image (fun u : ℤ => 2 * u + 1)
    have himg : Ω.image (fun z => z.1 + z.2) = S0 ∪ S1 := by
      ext s
      simp only [Ω, Ω0, Ω1, S0, S1, Finset.mem_image, Finset.mem_union, Finset.mem_product, map0, map1]
      constructor
      · rintro ⟨z, (⟨⟨u, v⟩, ⟨hu, _⟩, rfl⟩ | ⟨⟨u, v⟩, ⟨hu, _⟩, rfl⟩), rfl⟩
        · exact Or.inl ⟨u, hu, by omega⟩
        · exact Or.inr ⟨u, hu, by omega⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · obtain ⟨v, hv⟩ := dIdx_nonempty false hL
          exact ⟨(u + v, u - v), Or.inl ⟨(u, v), ⟨hu, hv⟩, rfl⟩, by omega⟩
        · obtain ⟨v, hv⟩ := dIdx_nonempty true hL
          exact ⟨(u + v + 1, u - v), Or.inr ⟨(u, v), ⟨hu, hv⟩, rfl⟩, by omega⟩
    have hdisjS : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro s hs0 hs1
      rcases Finset.mem_image.mp hs0 with ⟨u0, _, rfl⟩
      rcases Finset.mem_image.mp hs1 with ⟨u1, _, h⟩; omega
    let r0 (s : ℤ) : ℝ := pU0 (s / 2)
    let r1 (s : ℤ) : ℝ := pU1 ((s - 1) / 2)
    have hmar : ∀ s ∈ S0 ∪ S1, (∑ z ∈ Ω with z.1 + z.2 = s, p z) =
        (if s ∈ S0 then r0 s / 2 else 0) + (if s ∈ S1 then r1 s / 2 else 0) := by
      intro s hs
      rcases Finset.mem_union.mp hs with hs0 | hs1
      · have hnot1 : s ∉ S1 := Finset.disjoint_left.mp hdisjS hs0
        rcases Finset.mem_image.mp hs0 with ⟨u, hu, rfl⟩
        simp only [hs0, hnot1, ↓reduceIte, add_zero, r0, show 2 * u / 2 = u by omega]
        have hfilt : Ω.filter (fun z => z.1 + z.2 = 2 * u) = (dIdx false L).image (fun v => map0 (u, v)) := by
          ext z; simp only [Ω, Ω0, Ω1, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product, map0, map1]
          constructor
          · rintro ⟨⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩ | ⟨⟨u', v'⟩, _, rfl⟩, hsum⟩
            · exact ⟨v', hv', by simp [show u' = u by omega]⟩
            · omega
          · rintro ⟨v, hv, rfl⟩
            exact ⟨Or.inl ⟨(u, v), ⟨hu, hv⟩, rfl⟩, by omega⟩
        rw [hfilt, Finset.sum_image (fun v1 _ v2 _ h => by
          have := hmap0_inj h; exact congrArg Prod.snd this)]
        have hterm : ∀ v ∈ dIdx false L, p (map0 (u, v)) = pU0 u * pV0 v / 2 := by
          intro v hv
          have hmem0 : map0 (u, v) ∈ Ω0 := Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu, hv⟩)
          have hnotΩ1 : map0 (u, v) ∉ Ω1 := Finset.disjoint_left.mp hdisjΩ hmem0
          simp only [p, hmem0, hnotΩ1, ↓reduceIte, add_zero, hq0_map]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, hpV0_sum, mul_one]
      · have hnot0 : s ∉ S0 := Finset.disjoint_right.mp hdisjS hs1
        rcases Finset.mem_image.mp hs1 with ⟨u, hu, rfl⟩
        simp only [hs1, hnot0, ↓reduceIte, zero_add, r1, show (2 * u + 1 - 1) / 2 = u by omega]
        have hfilt : Ω.filter (fun z => z.1 + z.2 = 2 * u + 1) = (dIdx true L).image (fun v => map1 (u, v)) := by
          ext z; simp only [Ω, Ω0, Ω1, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product, map0, map1]
          constructor
          · rintro ⟨⟨⟨u', v'⟩, _, rfl⟩ | ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hsum⟩
            · omega
            · exact ⟨v', hv', by simp [show u' = u by omega]⟩
          · rintro ⟨v, hv, rfl⟩
            exact ⟨Or.inr ⟨(u, v), ⟨hu, hv⟩, rfl⟩, by omega⟩
        rw [hfilt, Finset.sum_image (fun v1 _ v2 _ h => by
          have := hmap1_inj h; exact congrArg Prod.snd this)]
        have hterm : ∀ v ∈ dIdx true L, p (map1 (u, v)) = pU1 u * pV1 v / 2 := by
          intro v hv
          have hmem1 : map1 (u, v) ∈ Ω1 := Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu, hv⟩)
          have hnotΩ0 : map1 (u, v) ∉ Ω0 := Finset.disjoint_right.mp hdisjΩ hmem1
          simp only [p, hmem1, hnotΩ0, ↓reduceIte, zero_add, hq1_map]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, hpV1_sum, mul_one]
    rw [himg, show shannonH (S0 ∪ S1) (fun s => ∑ z ∈ Ω with z.1 + z.2 = s, p z) =
        shannonH (S0 ∪ S1) (fun s => (if s ∈ S0 then r0 s / 2 else 0) + (if s ∈ S1 then r1 s / 2 else 0)) from
        Finset.sum_congr rfl fun s hs => by dsimp only; rw [hmar s hs]]
    have hr0_pos : ∀ s ∈ S0, 0 < r0 s := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
      simpa [r0, show 2 * u / 2 = u by omega] using hpU0_pos u hu
    have hr1_pos : ∀ s ∈ S1, 0 < r1 s := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
      simpa [r1, show (2 * u + 1 - 1) / 2 = u by omega] using hpU1_pos u hu
    have hr0_sum : ∑ s ∈ S0, r0 s = 1 := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      simpa [r0, show ∀ u : ℤ, 2 * u / 2 = u from fun _ => by omega] using hpU0_sum
    have hr1_sum : ∑ s ∈ S1, r1 s = 1 := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      simpa [r1, show ∀ u : ℤ, (2 * u + 1 - 1) / 2 = u from fun _ => by omega] using hpU1_sum
    rw [parity_ent_split hdisjS hr0_pos hr1_pos hr0_sum hr1_sum]
    have hH0 : shannonH S0 r0 = H_gauss false (3 * α) L := by
      rw [shannonH_image_injOn (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun u _ => by
        dsimp only [r0, pU0]; rw [show 2 * u / 2 = u by omega]
    have hH1 : shannonH S1 r1 = H_gauss true (3 * α) L := by
      rw [shannonH_image_injOn (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun u _ => by
        dsimp only [r1, pU1]; rw [show (2 * u + 1 - 1) / 2 = u by omega]
    have h3α : 3 * α = 3 / ((n : ℝ) + 1) := by simp only [α]; ring
    rw [hH0, hH1, h3α]; rfl
  have hHD : shannonH (Ω.image (fun z => z.1 - z.2)) (fun d => ∑ z ∈ Ω with z.1 - z.2 = d, p z) =
      Real.log 2 + HbarQ n := by
    let D0 := (dIdx false L).image (fun v : ℤ => 2 * v)
    let D1 := (dIdx true L).image (fun v : ℤ => 2 * v + 1)
    have himg : Ω.image (fun z => z.1 - z.2) = D0 ∪ D1 := by
      ext d
      simp only [Ω, Ω0, Ω1, D0, D1, Finset.mem_image, Finset.mem_union, Finset.mem_product, map0, map1]
      constructor
      · rintro ⟨z, (⟨⟨u, v⟩, ⟨_, hv⟩, rfl⟩ | ⟨⟨u, v⟩, ⟨_, hv⟩, rfl⟩), rfl⟩
        · exact Or.inl ⟨v, hv, by omega⟩
        · exact Or.inr ⟨v, hv, by omega⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · obtain ⟨u, hu⟩ := dIdx_nonempty false hL
          exact ⟨(u + v, u - v), Or.inl ⟨(u, v), ⟨hu, hv⟩, rfl⟩, by omega⟩
        · obtain ⟨u, hu⟩ := dIdx_nonempty true hL
          exact ⟨(u + v + 1, u - v), Or.inr ⟨(u, v), ⟨hu, hv⟩, rfl⟩, by omega⟩
    have hdisjD : Disjoint D0 D1 := by
      rw [Finset.disjoint_left]; intro d hd0 hd1
      rcases Finset.mem_image.mp hd0 with ⟨v0, _, rfl⟩
      rcases Finset.mem_image.mp hd1 with ⟨v1, _, h⟩; omega
    let r0 (d : ℤ) : ℝ := pV0 (d / 2)
    let r1 (d : ℤ) : ℝ := pV1 ((d - 1) / 2)
    have hmar : ∀ d ∈ D0 ∪ D1, (∑ z ∈ Ω with z.1 - z.2 = d, p z) =
        (if d ∈ D0 then r0 d / 2 else 0) + (if d ∈ D1 then r1 d / 2 else 0) := by
      intro d hd
      rcases Finset.mem_union.mp hd with hd0 | hd1
      · have hnot1 : d ∉ D1 := Finset.disjoint_left.mp hdisjD hd0
        rcases Finset.mem_image.mp hd0 with ⟨v, hv, rfl⟩
        simp only [hd0, hnot1, ↓reduceIte, add_zero, r0, show 2 * v / 2 = v by omega]
        have hfilt : Ω.filter (fun z => z.1 - z.2 = 2 * v) = (dIdx false L).image (fun u => map0 (u, v)) := by
          ext z; simp only [Ω, Ω0, Ω1, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product, map0, map1]
          constructor
          · rintro ⟨⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩ | ⟨⟨u', v'⟩, _, rfl⟩, hdiff⟩
            · exact ⟨u', hu', by simp [show v' = v by omega]⟩
            · omega
          · rintro ⟨u, hu, rfl⟩
            exact ⟨Or.inl ⟨(u, v), ⟨hu, hv⟩, rfl⟩, by omega⟩
        rw [hfilt, Finset.sum_image (fun u1 _ u2 _ h => by
          have := hmap0_inj h; exact congrArg Prod.fst this)]
        have hterm : ∀ u ∈ dIdx false L, p (map0 (u, v)) = pU0 u * pV0 v / 2 := by
          intro u hu
          have hmem0 : map0 (u, v) ∈ Ω0 := Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu, hv⟩)
          have hnotΩ1 : map0 (u, v) ∉ Ω1 := Finset.disjoint_left.mp hdisjΩ hmem0
          simp only [p, hmem0, hnotΩ1, ↓reduceIte, add_zero, hq0_map]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul, hpU0_sum, one_mul]
      · have hnot0 : d ∉ D0 := Finset.disjoint_right.mp hdisjD hd1
        rcases Finset.mem_image.mp hd1 with ⟨v, hv, rfl⟩
        simp only [hd1, hnot0, ↓reduceIte, zero_add, r1, show (2 * v + 1 - 1) / 2 = v by omega]
        have hfilt : Ω.filter (fun z => z.1 - z.2 = 2 * v + 1) = (dIdx true L).image (fun u => map1 (u, v)) := by
          ext z; simp only [Ω, Ω0, Ω1, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product, map0, map1]
          constructor
          · rintro ⟨⟨⟨u', v'⟩, _, rfl⟩ | ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hdiff⟩
            · omega
            · exact ⟨u', hu', by simp [show v' = v by omega]⟩
          · rintro ⟨u, hu, rfl⟩
            exact ⟨Or.inr ⟨(u, v), ⟨hu, hv⟩, rfl⟩, by omega⟩
        rw [hfilt, Finset.sum_image (fun u1 _ u2 _ h => by
          have := hmap1_inj h; exact congrArg Prod.fst this)]
        have hterm : ∀ u ∈ dIdx true L, p (map1 (u, v)) = pU1 u * pV1 v / 2 := by
          intro u hu
          have hmem1 : map1 (u, v) ∈ Ω1 := Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu, hv⟩)
          have hnotΩ0 : map1 (u, v) ∉ Ω0 := Finset.disjoint_right.mp hdisjΩ hmem1
          simp only [p, hmem1, hnotΩ0, ↓reduceIte, zero_add, hq1_map]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul, hpU1_sum, one_mul]
    rw [himg, show shannonH (D0 ∪ D1) (fun d => ∑ z ∈ Ω with z.1 - z.2 = d, p z) =
        shannonH (D0 ∪ D1) (fun d => (if d ∈ D0 then r0 d / 2 else 0) + (if d ∈ D1 then r1 d / 2 else 0)) from
        Finset.sum_congr rfl fun d hd => by dsimp only; rw [hmar d hd]]
    have hr0_pos : ∀ d ∈ D0, 0 < r0 d := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨v, hv, rfl⟩
      simpa [r0, show 2 * v / 2 = v by omega] using hpV0_pos v hv
    have hr1_pos : ∀ d ∈ D1, 0 < r1 d := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨v, hv, rfl⟩
      simpa [r1, show (2 * v + 1 - 1) / 2 = v by omega] using hpV1_pos v hv
    have hr0_sum : ∑ d ∈ D0, r0 d = 1 := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      simpa [r0, show ∀ v : ℤ, 2 * v / 2 = v from fun _ => by omega] using hpV0_sum
    have hr1_sum : ∑ d ∈ D1, r1 d = 1 := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      simpa [r1, show ∀ v : ℤ, (2 * v + 1 - 1) / 2 = v from fun _ => by omega] using hpV1_sum
    rw [parity_ent_split hdisjD hr0_pos hr1_pos hr0_sum hr1_sum]
    have hH0 : shannonH D0 r0 = H_gauss false α L := by
      rw [shannonH_image_injOn (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun v _ => by
        dsimp only [r0, pV0]; rw [show 2 * v / 2 = v by omega]
    have hH1 : shannonH D1 r1 = H_gauss true α L := by
      rw [shannonH_image_injOn (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun v _ => by
        dsimp only [r1, pV1]; rw [show (2 * v + 1 - 1) / 2 = v by omega]
    rw [hH0, hH1]; rfl
  have hEX2 : ∀ (isFirst : Bool),
      let coord : ℤ × ℤ → ℤ := fun z => if isFirst then z.1 else z.2
      ∑ z ∈ Ω, p z * (coord z : ℝ) ^ 2 = E2_n n := by
    intro isFirst coord
    let sgn : ℝ := if isFirst then 2 else -2
    have hmeanU0 : ∑ u ∈ dIdx false L, shift false u * pU0 u = 0 :=
      sum_shift_eq_zero false L (w := fun t => Real.exp (-(3 * α) * t ^ 2) / Z_gauss false (3 * α) L)
        (fun t => by ring_nf)
    have hmeanU1 : ∑ u ∈ dIdx true L, shift true u * pU1 u = 0 :=
      sum_shift_eq_zero true L (w := fun t => Real.exp (-(3 * α) * t ^ 2) / Z_gauss true (3 * α) L)
        (fun t => by ring_nf)
    have hsqU0 : ∑ u ∈ dIdx false L, pU0 u * (shift false u) ^ 2 =
        M2_gauss false (3 * α) L / Z_gauss false (3 * α) L := by
      have hterm : ∀ u ∈ dIdx false L, pU0 u * (shift false u) ^ 2 =
          ((shift false u) ^ 2 * Real.exp (-(3 * α) * (shift false u) ^ 2)) / Z_gauss false (3 * α) L :=
        fun u _ => by simp only [pU0]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]; rfl
    have hsqU1 : ∑ u ∈ dIdx true L, pU1 u * (shift true u) ^ 2 =
        M2_gauss true (3 * α) L / Z_gauss true (3 * α) L := by
      have hterm : ∀ u ∈ dIdx true L, pU1 u * (shift true u) ^ 2 =
          ((shift true u) ^ 2 * Real.exp (-(3 * α) * (shift true u) ^ 2)) / Z_gauss true (3 * α) L :=
        fun u _ => by simp only [pU1]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]; rfl
    have hsqV0 : ∑ v ∈ dIdx false L, pV0 v * (shift false v) ^ 2 =
        M2_gauss false α L / Z_gauss false α L := by
      have hterm : ∀ v ∈ dIdx false L, pV0 v * (shift false v) ^ 2 =
          ((shift false v) ^ 2 * Real.exp (-α * (shift false v) ^ 2)) / Z_gauss false α L :=
        fun v _ => by simp only [pV0]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]; rfl
    have hsqV1 : ∑ v ∈ dIdx true L, pV1 v * (shift true v) ^ 2 =
        M2_gauss true α L / Z_gauss true α L := by
      have hterm : ∀ v ∈ dIdx true L, pV1 v * (shift true v) ^ 2 =
          ((shift true v) ^ 2 * Real.exp (-α * (shift true v) ^ 2)) / Z_gauss true α L :=
        fun v _ => by simp only [pV1]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]; rfl
    rw [Finset.sum_union hdisjΩ]
    have h0 : ∑ z ∈ Ω0, p z * (coord z : ℝ) ^ 2 =
        (M2_gauss false (3 * α) L / Z_gauss false (3 * α) L + M2_gauss false α L / Z_gauss false α L) / 2 := by
      have hcongr : ∑ z ∈ Ω0, p z * (coord z : ℝ) ^ 2 = ∑ z ∈ Ω0, (q0 z / 2) * (coord z : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun z hz => by simp [p, hz, Finset.disjoint_left.mp hdisjΩ hz]
      rw [hcongr, Finset.sum_image (fun _ _ _ _ h => hmap0_inj h)]
      have hinner : ∑ x ∈ dIdx false L ×ˢ dIdx false L, q0 (map0 x) / 2 * (coord (map0 x) : ℝ) ^ 2 =
          (∑ u ∈ dIdx false L, ∑ v ∈ dIdx false L, pU0 u * pV0 v * ((shift false u) ^ 2 + (shift false v) ^ 2)) / 2 := by
        rw [Finset.sum_product, Finset.sum_div]
        have hsign : ∀ u v : ℤ, (coord (map0 (u, v)) : ℝ) ^ 2 =
            (shift false u) ^ 2 + (shift false v) ^ 2 + sgn * (shift false u * shift false v) := by
          intro u v
          cases isFirst <;> simp only [coord, sgn, map0, shift, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
        have hcross : ∑ u ∈ dIdx false L, ∑ v ∈ dIdx false L,
            pU0 u * pV0 v * (sgn * (shift false u * shift false v)) = 0 := by
          have hfac : ∑ u ∈ dIdx false L, ∑ v ∈ dIdx false L,
              pU0 u * pV0 v * (sgn * (shift false u * shift false v)) =
              (∑ u ∈ dIdx false L, sgn * (shift false u * pU0 u)) *
              (∑ v ∈ dIdx false L, shift false v * pV0 v) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hfac, ← Finset.mul_sum, hmeanU0, mul_zero, zero_mul]
        have hsplit : ∑ u ∈ dIdx false L, ∑ v ∈ dIdx false L, q0 (map0 (u, v)) / 2 * (coord (map0 (u, v)) : ℝ) ^ 2 =
            (∑ u ∈ dIdx false L, ∑ v ∈ dIdx false L, pU0 u * pV0 v * ((shift false u) ^ 2 + (shift false v) ^ 2)) / 2 +
            (∑ u ∈ dIdx false L, ∑ v ∈ dIdx false L,
              pU0 u * pV0 v * (sgn * (shift false u * shift false v))) / 2 := by
          rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => by rw [hq0_map, hsign u v]; ring
        rw [hsplit, hcross, zero_div, add_zero, Finset.sum_div]
      rw [hinner]
      have hsep : ∑ u ∈ dIdx false L, ∑ v ∈ dIdx false L, pU0 u * pV0 v * ((shift false u) ^ 2 + (shift false v) ^ 2) =
          (∑ u ∈ dIdx false L, pU0 u * (shift false u) ^ 2) * (∑ v ∈ dIdx false L, pV0 v) +
          (∑ u ∈ dIdx false L, pU0 u) * (∑ v ∈ dIdx false L, pV0 v * (shift false v) ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      rw [hsep, hpV0_sum, hpU0_sum, mul_one, one_mul, hsqU0, hsqV0]
    have h1 : ∑ z ∈ Ω1, p z * (coord z : ℝ) ^ 2 =
        (M2_gauss true (3 * α) L / Z_gauss true (3 * α) L + M2_gauss true α L / Z_gauss true α L) / 2 := by
      have hcongr : ∑ z ∈ Ω1, p z * (coord z : ℝ) ^ 2 = ∑ z ∈ Ω1, (q1 z / 2) * (coord z : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun z hz => by simp [p, hz, Finset.disjoint_right.mp hdisjΩ hz]
      rw [hcongr, Finset.sum_image (fun _ _ _ _ h => hmap1_inj h)]
      have hinner : ∑ x ∈ dIdx true L ×ˢ dIdx true L, q1 (map1 x) / 2 * (coord (map1 x) : ℝ) ^ 2 =
          (∑ u ∈ dIdx true L, ∑ v ∈ dIdx true L, pU1 u * pV1 v * ((shift true u) ^ 2 + (shift true v) ^ 2)) / 2 := by
        rw [Finset.sum_product, Finset.sum_div]
        have hsign : ∀ u v : ℤ, (coord (map1 (u, v)) : ℝ) ^ 2 =
            (shift true u) ^ 2 + (shift true v) ^ 2 + sgn * (shift true u * shift true v) := by
          intro u v
          cases isFirst <;> simp only [coord, sgn, map1, shift, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
        have hcross : ∑ u ∈ dIdx true L, ∑ v ∈ dIdx true L,
            pU1 u * pV1 v * (sgn * (shift true u * shift true v)) = 0 := by
          have hfac : ∑ u ∈ dIdx true L, ∑ v ∈ dIdx true L,
              pU1 u * pV1 v * (sgn * (shift true u * shift true v)) =
              (∑ u ∈ dIdx true L, sgn * (shift true u * pU1 u)) *
              (∑ v ∈ dIdx true L, shift true v * pV1 v) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hfac, ← Finset.mul_sum, hmeanU1, mul_zero, zero_mul]
        have hsplit : ∑ u ∈ dIdx true L, ∑ v ∈ dIdx true L, q1 (map1 (u, v)) / 2 * (coord (map1 (u, v)) : ℝ) ^ 2 =
            (∑ u ∈ dIdx true L, ∑ v ∈ dIdx true L, pU1 u * pV1 v * ((shift true u) ^ 2 + (shift true v) ^ 2)) / 2 +
            (∑ u ∈ dIdx true L, ∑ v ∈ dIdx true L,
              pU1 u * pV1 v * (sgn * (shift true u * shift true v))) / 2 := by
          rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => by rw [hq1_map, hsign u v]; ring
        rw [hsplit, hcross, zero_div, add_zero, Finset.sum_div]
      rw [hinner]
      have hsep : ∑ u ∈ dIdx true L, ∑ v ∈ dIdx true L, pU1 u * pV1 v * ((shift true u) ^ 2 + (shift true v) ^ 2) =
          (∑ u ∈ dIdx true L, pU1 u * (shift true u) ^ 2) * (∑ v ∈ dIdx true L, pV1 v) +
          (∑ u ∈ dIdx true L, pU1 u) * (∑ v ∈ dIdx true L, pV1 v * (shift true v) ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      rw [hsep, hpV1_sum, hpU1_sum, mul_one, one_mul, hsqU1, hsqV1]
    have h3α : 3 * α = 3 / ((n : ℝ) + 1) := by simp only [α]; ring
    rw [h0, h1, h3α]
    simp only [E2_n, L, α]; ring
  have hGibbs_coord : ∀ (isFirst : Bool),
      let coord : ℤ × ℤ → ℤ := fun z => if isFirst then z.1 else z.2
      shannonH (Ω.image coord) (fun x => ∑ z ∈ Ω with coord z = x, p z) ≤ upperX n := by
    intro isFirst coord
    let βg : ℝ := (3 / 4 : ℝ) * α
    let Lg : ℕ := 2 * L + 1
    let r (x : ℤ) : ℝ := ∑ z ∈ Ω with coord z = x, p z
    let u (x : ℤ) : ℝ := Real.exp (-βg * (x : ℝ) ^ 2)
    have hr_pos : ∀ x ∈ Ω.image coord, 0 < r x := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      exact lt_of_lt_of_le (hp_pos z hz)
        (Finset.single_le_sum (fun w hw => le_of_lt (hp_pos w (Finset.mem_filter.mp hw).1))
          (Finset.mem_filter.mpr ⟨hz, rfl⟩))
    have hr_sum : ∑ x ∈ Ω.image coord, r x = 1 := by
      rw [← hp_sum]
      exact Finset.sum_fiberwise_of_maps_to (g := coord) (t := Ω.image coord)
        (fun z hz => Finset.mem_image_of_mem coord hz) p
    have hsub : Ω.image coord ⊆ dIdx false Lg := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      simp only [dIdx, Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc, Lg]
      rcases Finset.mem_union.mp hz with hz0 | hz1
      · rcases Finset.mem_image.mp hz0 with ⟨⟨a, b⟩, hab, rfl⟩
        have ha : -(L : ℤ) ≤ a ∧ a ≤ (L : ℤ) := by
          have := (Finset.mem_product.mp hab).1
          simp only [dIdx, Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at this; exact this
        have hb : -(L : ℤ) ≤ b ∧ b ≤ (L : ℤ) := by
          have := (Finset.mem_product.mp hab).2
          simp only [dIdx, Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at this; exact this
        cases isFirst <;> simp only [coord, map0, Bool.false_eq_true, ↓reduceIte] <;> omega
      · rcases Finset.mem_image.mp hz1 with ⟨⟨a, b⟩, hab, rfl⟩
        have ha : -(L : ℤ) ≤ a ∧ a ≤ (L : ℤ) - 1 := by
          have := (Finset.mem_product.mp hab).1
          simp only [dIdx, ↓reduceIte, Finset.mem_Icc] at this; exact this
        have hb : -(L : ℤ) ≤ b ∧ b ≤ (L : ℤ) - 1 := by
          have := (Finset.mem_product.mp hab).2
          simp only [dIdx, ↓reduceIte, Finset.mem_Icc] at this; exact this
        cases isFirst <;> simp only [coord, map1, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hu_sum : ∑ x ∈ Ω.image coord, u x ≤ Z_gauss false βg Lg := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (Real.exp_pos _)
    have hg := shannonH_le_gibbs hr_pos hr_sum (fun _ _ => Real.exp_pos _)
      (Z_gauss_pos false βg (by omega : 1 ≤ Lg)) hu_sum
    have hlog_u : -∑ x ∈ Ω.image coord, r x * Real.log (u x) = βg * E2_n n := by
      have h1 : ∀ x ∈ Ω.image coord, r x * Real.log (u x) = -(βg * (r x * (x : ℝ) ^ 2)) := by
        intro x _; simp only [u, Real.log_exp]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum]
      congr 1
      rw [← hEX2 isFirst, ← Finset.sum_fiberwise_of_maps_to (g := coord) (t := Ω.image coord)
        (fun z hz => Finset.mem_image_of_mem coord hz)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => by
        have hcz : coord z = x := (Finset.mem_filter.mp hz).2
        change p z * (x : ℝ) ^ 2 = p z * (coord z : ℝ) ^ 2
        rw [hcz]
    refine le_trans hg (le_of_eq ?_)
    rw [sub_eq_add_neg, hlog_u]; rfl
  have hHX_le : shannonH (Ω.image Prod.fst) (fun x => ∑ z ∈ Ω with z.1 = x, p z) ≤ upperX n :=
    hGibbs_coord true
  have hHY_le : shannonH (Ω.image Prod.snd) (fun y => ∑ z ∈ Ω with z.2 = y, p z) ≤ upperX n :=
    hGibbs_coord false
  let HX_val := shannonH (Ω.image Prod.fst) (fun x => ∑ z ∈ Ω with z.1 = x, p z)
  let HY_val := shannonH (Ω.image Prod.snd) (fun y => ∑ z ∈ Ω with z.2 = y, p z)
  let HS_val := shannonH (Ω.image (fun z => z.1 + z.2)) (fun s => ∑ z ∈ Ω with z.1 + z.2 = s, p z)
  let HD_val := shannonH (Ω.image (fun z => z.1 - z.2)) (fun d => ∑ z ∈ Ω with z.1 - z.2 = d, p z)
  let HXY_val := shannonH Ω p
  have hS_le : HS_val ≤ max HX_val (max HY_val HS_val) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hden_ge : Real.log 2 ≤ max HX_val (max HY_val HS_val) + HD_val - HXY_val := by
    linarith only [hS_le, hHS, hHD, hHXY]
  have hden_pos : 0 < max HX_val (max HY_val HS_val) + HD_val - HXY_val :=
    lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hden_ge
  have hineq : 2 * HD_val - HXY_val ≤ c * (max HX_val (max HY_val HS_val) + HD_val - HXY_val) :=
    entropy_ineq_real hc Ω hΩ_ne p hp_pos hp_sum hden_pos
  have hnum_eq : 2 * HD_val - HXY_val = Real.log 2 + (HbarQ n - HbarP n) := by
    linarith only [hHD, hHXY]
  have hmax_le : max HX_val (max HY_val HS_val) ≤ max (upperX n) (Real.log 2 + HbarP n) := by
    refine max_le (le_trans hHX_le (le_max_left _ _))
      (max_le (le_trans hHY_le (le_max_left _ _)) ?_)
    have : HS_val = Real.log 2 + HbarP n := hHS
    rw [this]; exact le_max_right _ _
  have hden_le : max HX_val (max HY_val HS_val) + HD_val - HXY_val ≤
      max (upperX n - HbarP n) (Real.log 2) := by
    rcases max_cases (upperX n) (Real.log 2 + HbarP n) with ⟨hm1, _⟩ | ⟨hm1, _⟩
    · have hle1 : max HX_val (max HY_val HS_val) ≤ upperX n := by linarith only [hmax_le, hm1]
      exact le_trans (by linarith only [hle1, hHD, hHXY]) (le_max_left _ _)
    · have hle2 : max HX_val (max HY_val HS_val) ≤ Real.log 2 + HbarP n := by linarith only [hmax_le, hm1]
      exact le_trans (by linarith only [hle2, hHD, hHXY]) (le_max_right _ _)
  rw [hnum_eq] at hineq
  exact le_trans hineq (mul_le_mul_of_nonneg_left hden_le hc0)

theorem kakeya_lower_bound_all {c : ℝ}
    (hc : ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
      E ⊆ A ×ˢ B →
      ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
        (max (A.card : ℝ) (max (B.card : ℝ) ((E.image (fun p => p.1 + p.2)).card : ℝ))) ^ c) :
    Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ c := by
  have hstep : ∀ n : ℕ,
      Real.log 2 + (HbarQ n - HbarP n) ≤ c * max (upperX n - HbarP n) (Real.log 2) :=
    gaussian_step_ineq hc
  have hu0 := tendsto_beta_M2_div_Z_gauss false (by norm_num : (1 : ℝ) ≤ 3)
  have hu1 := tendsto_beta_M2_div_Z_gauss true (by norm_num : (1 : ℝ) ≤ 3)
  have hv0 := tendsto_beta_M2_div_Z_gauss false (le_refl (1 : ℝ))
  have hv1 := tendsto_beta_M2_div_Z_gauss true (le_refl (1 : ℝ))
  have hlog_sqrt3 : Tendsto (fun n : ℕ =>
      Real.log (Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1)))
      atTop (𝓝 (Real.log (Real.sqrt 3))) :=
    (Real.continuousAt_log (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))).tendsto.comp
      tendsto_Z_div_sqrt3
  have hlog_tf1 : Tendsto (fun n : ℕ =>
      Real.log (Z_gauss true (1 / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1)))
      atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_Z_true_div_false one_pos)
    rwa [Real.log_one] at h
  have hlog_tf3 : Tendsto (fun n : ℕ =>
      Real.log (Z_gauss true (3 / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1)))
      atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
      (tendsto_Z_true_div_false (by norm_num : (0 : ℝ) < 3))
    rwa [Real.log_one] at h
  have hdiff_lim : Tendsto (fun n : ℕ => Real.log 2 + (HbarQ n - HbarP n))
      atTop (𝓝 (Real.log 2 + Real.log (Real.sqrt 3))) := by
    have hcomb := ((tendsto_const_nhds (x := Real.log 2)).add hlog_sqrt3).add
      (((hlog_tf1.sub hlog_tf3).div_const 2).add
        ((((hv0.add hv1).div_const 2).sub ((hu0.add hu1).div_const 2))))
    have hval : Real.log 2 + Real.log (Real.sqrt 3) +
        ((0 - 0) / 2 + ((1 / 2 + 1 / 2) / 2 - (1 / 2 + 1 / 2) / 2)) =
        Real.log 2 + Real.log (Real.sqrt 3) := by ring
    rw [hval] at hcomb
    refine hcomb.congr fun n => ?_
    have hZf1 := ne_of_gt (Z_gauss_pos false (1 / ((n : ℝ) + 1)) (Nat.succ_pos n))
    have hZt1 := ne_of_gt (Z_gauss_pos true (1 / ((n : ℝ) + 1)) (Nat.succ_pos n))
    have hZf3 := ne_of_gt (Z_gauss_pos false (3 / ((n : ℝ) + 1)) (Nat.succ_pos n))
    have hZt3 := ne_of_gt (Z_gauss_pos true (3 / ((n : ℝ) + 1)) (Nat.succ_pos n))
    simp only [HbarQ, HbarP]
    rw [H_gauss_eq false _ (Nat.succ_pos n), H_gauss_eq true _ (Nat.succ_pos n),
      H_gauss_eq false _ (Nat.succ_pos n), H_gauss_eq true _ (Nat.succ_pos n),
      Real.log_div hZf1 hZf3, Real.log_div hZt1 hZf1, Real.log_div hZt3 hZf3]
    ring
  have hE2_lim : Tendsto (fun n : ℕ => (3 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) * E2_n n)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hcomb := (((hu0.add hu1).div_const 2).const_mul (1 / 4 : ℝ)).add
      (((hv0.add hv1).div_const 2).const_mul (3 / 4 : ℝ))
    have hval : (1 / 4 : ℝ) * ((1 / 2 + 1 / 2) / 2) + (3 / 4 : ℝ) * ((1 / 2 + 1 / 2) / 2) = 1 / 2 := by
      norm_num
    rw [hval] at hcomb
    exact hcomb.congr fun n => by simp only [E2_n]; ring
  have hlog_gibbs : Tendsto (fun n : ℕ =>
      Real.log (Z_gauss false ((3 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) (2 * (n + 1) + 1) /
        Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1)))
      atTop (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp tendsto_Z_gibbs_div_two
  have hupperX_lim : Tendsto (fun n : ℕ => upperX n - HbarP n) atTop (𝓝 (Real.log 2)) := by
    have hcomb := (hlog_gibbs.sub (hlog_tf3.div_const 2)).add
      (hE2_lim.sub ((hu0.add hu1).div_const 2))
    have hval : Real.log 2 - 0 / 2 + (1 / 2 - (1 / 2 + 1 / 2) / 2) = Real.log 2 := by ring
    rw [hval] at hcomb
    refine hcomb.congr fun n => ?_
    have hZg := ne_of_gt (Z_gauss_pos false ((3 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) (by omega : 1 ≤ 2 * (n + 1) + 1))
    have hZf3 := ne_of_gt (Z_gauss_pos false (3 / ((n : ℝ) + 1)) (Nat.succ_pos n))
    have hZt3 := ne_of_gt (Z_gauss_pos true (3 / ((n : ℝ) + 1)) (Nat.succ_pos n))
    simp only [upperX, HbarP]
    rw [H_gauss_eq false _ (Nat.succ_pos n), H_gauss_eq true _ (Nat.succ_pos n),
      Real.log_div hZg hZf3, Real.log_div hZt3 hZf3]
    ring
  have hrhs_lim : Tendsto (fun n : ℕ => c * max (upperX n - HbarP n) (Real.log 2))
      atTop (𝓝 (c * Real.log 2)) := by
    simpa [max_self] using (hupperX_lim.max (tendsto_const_nhds (x := Real.log 2))).const_mul c
  have hfinal := le_of_tendsto_of_tendsto hdiff_lim hrhs_lim (Eventually.of_forall hstep)
  have hlog_prod : Real.log (2 * Real.sqrt 3) = Real.log 2 + Real.log (Real.sqrt 3) :=
    Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  rw [← hlog_prod] at hfinal
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr (by linarith)

end C3bLower
