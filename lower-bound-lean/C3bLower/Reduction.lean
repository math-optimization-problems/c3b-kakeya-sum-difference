module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

namespace C3bLower

def baseEncode {N : ℕ} (M : ℤ) (v : Fin N → ℤ) : ℤ :=
  ∑ j : Fin N, v j * M ^ (j : ℕ)

private lemma baseEncode_add {N : ℕ} (M : ℤ) (u v : Fin N → ℤ) :
    baseEncode M (u + v) = baseEncode M u + baseEncode M v := by
  simp only [baseEncode, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma baseEncode_sub {N : ℕ} (M : ℤ) (u v : Fin N → ℤ) :
    baseEncode M (u - v) = baseEncode M u - baseEncode M v := by
  simp only [baseEncode, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma baseEncode_eq_zero_of_bound :
    ∀ {N : ℕ} {M : ℤ}, 0 < M → ∀ (v : Fin N → ℤ),
      (∀ j, (v j).natAbs < M.natAbs) → baseEncode M v = 0 → v = 0
  | 0, _, _, v, _, _ => Subsingleton.elim v 0
  | N + 1, M, hM, v, hbound, hsum => by
    have hsplit : baseEncode M v =
        v 0 + M * baseEncode M (fun j : Fin N => v j.succ) := by
      simp only [baseEncode, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
        pow_succ']
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hdvd : M ∣ v 0 := by
      refine ⟨-baseEncode M (fun j : Fin N => v j.succ), ?_⟩
      linarith
    have hv0 : v 0 = 0 := by
      rcases hdvd with ⟨q, hq⟩
      by_contra hne
      have hqne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact hne hq
      have h1 : 1 ≤ q.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hqne)
      have h2 : M.natAbs ≤ (v 0).natAbs := by
        rw [hq, Int.natAbs_mul]
        exact Nat.le_mul_of_pos_right M.natAbs h1
      exact Nat.not_lt.mpr h2 (hbound 0)
    have htail_zero : baseEncode M (fun j : Fin N => v j.succ) = 0 := by
      rw [hv0, zero_add] at hsplit
      have hmul : M * baseEncode M (fun j : Fin N => v j.succ) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hM)
    have htail : (fun j : Fin N => v j.succ) = 0 :=
      baseEncode_eq_zero_of_bound hM (fun j : Fin N => v j.succ)
        (fun j => hbound j.succ) htail_zero
    funext j
    refine Fin.cases hv0 (fun i => ?_) j
    exact congrFun htail i

private lemma baseEncode_injOn {N : ℕ} {K : ℕ} :
    Set.InjOn (fun v : Fin N → ℤ => (baseEncode (4 * (K : ℤ) + 1) v : ℝ))
      {v : Fin N → ℤ | ∀ j, (v j).natAbs ≤ 2 * K} := by
  intro u hu v hv heq
  have hzeq : baseEncode (4 * (K : ℤ) + 1) u = baseEncode (4 * (K : ℤ) + 1) v :=
    Int.cast_injective heq
  have hsub : baseEncode (4 * (K : ℤ) + 1) (u - v) = 0 := by
    rw [baseEncode_sub, hzeq, sub_self]
  have hMpos : (0 : ℤ) < 4 * (K : ℤ) + 1 := by positivity
  have hMabs : (4 * (K : ℤ) + 1).natAbs = 4 * K + 1 := by omega
  have hbound : ∀ j, ((u - v) j).natAbs < (4 * (K : ℤ) + 1).natAbs := by
    intro j
    rw [hMabs]
    simp only [Pi.sub_apply]
    have h1 := hu j
    have h2 := hv j
    have htri : (u j - v j).natAbs ≤ (u j).natAbs + (v j).natAbs := Int.natAbs_sub_le (u j) (v j)
    omega
  have hzero := baseEncode_eq_zero_of_bound hMpos (u - v) hbound hsub
  exact sub_eq_zero.mp hzero

theorem fin_int_kakeya_bound {c : ℝ}
    (hc : ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
      E ⊆ A ×ˢ B →
      ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
        (max (A.card : ℝ) (max (B.card : ℝ) ((E.image (fun p => p.1 + p.2)).card : ℝ))) ^ c)
    {N : ℕ} (A B : Finset (Fin N → ℤ)) (E : Finset ((Fin N → ℤ) × (Fin N → ℤ)))
    (hE : E ⊆ A ×ˢ B) :
    ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
      (max (A.card : ℝ) (max (B.card : ℝ) ((E.image (fun p => p.1 + p.2)).card : ℝ))) ^ c := by
  let S : Finset (Fin N → ℤ) := A ∪ B
  let K : ℕ := S.sup (fun v => Finset.univ.sup (fun j => (v j).natAbs))
  let M : ℤ := 4 * (K : ℤ) + 1
  let φ : (Fin N → ℤ) → ℝ := fun v => (baseEncode M v : ℝ)
  have hboundS : ∀ v ∈ S, ∀ j, (v j).natAbs ≤ K := by
    intro v hv j
    exact le_trans (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun v => Finset.univ.sup (fun j => (v j).natAbs)) hv)
  have hφ_add : ∀ u v, φ (u + v) = φ u + φ v := fun u v => by
    simp only [φ, baseEncode_add, Int.cast_add]
  have hφ_sub : ∀ u v, φ (u - v) = φ u - φ v := fun u v => by
    simp only [φ, baseEncode_sub, Int.cast_sub]
  have hinj : Set.InjOn φ {v : Fin N → ℤ | ∀ j, (v j).natAbs ≤ 2 * K} := baseEncode_injOn
  let A' := A.image φ
  let B' := B.image φ
  let E' := E.image (Prod.map φ φ)
  have hE' : E' ⊆ A' ×ˢ B' := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
    have hmem := Finset.mem_product.mp (hE hab)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem φ hmem.1, Finset.mem_image_of_mem φ hmem.2⟩
  have hAcard : A'.card = A.card := by
    refine Finset.card_image_of_injOn (hinj.mono ?_)
    intro a ha j
    have := hboundS a (Finset.mem_union_left B ha) j
    omega
  have hBcard : B'.card = B.card := by
    refine Finset.card_image_of_injOn (hinj.mono ?_)
    intro b hb j
    have := hboundS b (Finset.mem_union_right A hb) j
    omega
  have hsum_eq : E'.image (fun p => p.1 + p.2) = (E.image (fun p => p.1 + p.2)).image φ := by
    ext x
    simp only [E', Finset.mem_image, Prod.exists, Prod.map_apply]
    constructor
    · rintro ⟨w1, w2, ⟨a, b, hab, hpair⟩, rfl⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨a + b, ⟨a, b, hab, rfl⟩, hφ_add a b⟩
    · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      exact ⟨φ a, φ b, ⟨a, b, hab, rfl⟩, (hφ_add a b).symm⟩
  have hdiff_eq : E'.image (fun p => p.1 - p.2) = (E.image (fun p => p.1 - p.2)).image φ := by
    ext x
    simp only [E', Finset.mem_image, Prod.exists, Prod.map_apply]
    constructor
    · rintro ⟨w1, w2, ⟨a, b, hab, hpair⟩, rfl⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨a - b, ⟨a, b, hab, rfl⟩, hφ_sub a b⟩
    · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      exact ⟨φ a, φ b, ⟨a, b, hab, rfl⟩, (hφ_sub a b).symm⟩
  have hScard : (E'.image (fun p => p.1 + p.2)).card = (E.image (fun p => p.1 + p.2)).card := by
    rw [hsum_eq]
    refine Finset.card_image_of_injOn (hinj.mono ?_)
    intro s hs j
    rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Pi.add_apply]
    have hmem := Finset.mem_product.mp (hE hab)
    have ha := hboundS a (Finset.mem_union_left B hmem.1) j
    have hb := hboundS b (Finset.mem_union_right A hmem.2) j
    have htri := Int.natAbs_add_le (a j) (b j)
    omega
  have hDcard : (E'.image (fun p => p.1 - p.2)).card = (E.image (fun p => p.1 - p.2)).card := by
    rw [hdiff_eq]
    refine Finset.card_image_of_injOn (hinj.mono ?_)
    intro d hd j
    rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Pi.sub_apply]
    have hmem := Finset.mem_product.mp (hE hab)
    have ha := hboundS a (Finset.mem_union_left B hmem.1) j
    have hb := hboundS b (Finset.mem_union_right A hmem.2) j
    have htri := Int.natAbs_sub_le (a j) (b j)
    omega
  have hmain := hc A' B' E' hE'
  rw [hAcard, hBcard, hScard, hDcard] at hmain
  exact hmain

theorem one_le_of_kakeya_bound {c : ℝ}
    (hc : ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
      E ⊆ A ×ˢ B →
      ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
        (max (A.card : ℝ) (max (B.card : ℝ) ((E.image (fun p => p.1 + p.2)).card : ℝ))) ^ c) :
    (1 : ℝ) ≤ c := by
  let A : Finset ℝ := {0, 1}
  let B : Finset ℝ := {0}
  let E : Finset (ℝ × ℝ) := {(0, 0), (1, 0)}
  have hE : E ⊆ A ×ˢ B := by
    intro p hp
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [A, B]
  have hA : A.card = 2 := by simp [A]
  have hB : B.card = 1 := by simp [B]
  have hS : (E.image (fun p => p.1 + p.2)).card = 2 := by
    have : E.image (fun p => p.1 + p.2) = ({0, 1} : Finset ℝ) := by
      ext x; simp [E]
    rw [this]; simp
  have hD : (E.image (fun p => p.1 - p.2)).card = 2 := by
    have : E.image (fun p => p.1 - p.2) = ({0, 1} : Finset ℝ) := by
      ext x; simp [E]
    rw [this]; simp
  have hbound := hc A B E hE
  rw [hA, hB, hS, hD] at hbound
  have hmax : max ((2 : ℕ) : ℝ) (max ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ)) = 2 := by norm_num
  rw [hmax] at hbound
  have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ c := by
    simpa [Real.rpow_one] using hbound
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2

theorem two_admissible_kakeya :
    ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
      E ⊆ A ×ˢ B →
      ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
        (max (A.card : ℝ) (max (B.card : ℝ) ((E.image (fun p => p.1 + p.2)).card : ℝ))) ^ (2 : ℝ) := by
  intro A B E hE
  let M : ℝ := max (A.card : ℝ) (max (B.card : ℝ) ((E.image (fun p => p.1 + p.2)).card : ℝ))
  have hA : (A.card : ℝ) ≤ M := le_max_left _ _
  have hB : (B.card : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcard : (E.image (fun p => p.1 - p.2)).card ≤ A.card * B.card :=
    le_trans Finset.card_image_le (by simpa [Finset.card_product] using Finset.card_le_card hE)
  have hreal : ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast hcard
  have hmul : (A.card : ℝ) * (B.card : ℝ) ≤ M * M :=
    mul_le_mul hA hB (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hA)
  have hM2 : M ^ (2 : ℝ) = M * M := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  change ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤ M ^ (2 : ℝ)
  rw [hM2]
  exact le_trans hreal hmul

end C3bLower
