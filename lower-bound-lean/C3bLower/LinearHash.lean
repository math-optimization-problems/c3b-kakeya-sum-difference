module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

namespace C3bLower

@[expose] def evalHash {q N k : ℕ} (H : Fin k → Fin N → ZMod q) (v : Fin N → ℤ) :
    Fin k → ZMod q :=
  fun i => ∑ j : Fin N, H i j * (v j : ZMod q)

lemma evalHash_add {q N k : ℕ} (H : Fin k → Fin N → ZMod q) (u v : Fin N → ℤ) :
    evalHash H (u + v) = evalHash H u + evalHash H v := by
  funext i
  simp only [evalHash, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

lemma evalHash_sub {q N k : ℕ} (H : Fin k → Fin N → ZMod q) (u v : Fin N → ℤ) :
    evalHash H (u - v) = evalHash H u - evalHash H v := by
  funext i
  simp only [evalHash, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

lemma card_hash_kernel {q N k : ℕ} [Fact q.Prime] {v : Fin N → ℤ}
    (hv_ne : v ≠ 0) (hv_bd : ∀ j : Fin N, (v j).natAbs < q) :
    (Finset.univ.filter (fun H : Fin k → Fin N → ZMod q => evalHash H v = 0)).card * q ^ k =
      Fintype.card (Fin k → Fin N → ZMod q) := by
  have hex : ∃ j0 : Fin N, v j0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  rcases hex with ⟨j0, hj0⟩
  have hmod_ne : (v j0 : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    rcases h0 with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := by
      intro hm0; rw [hm0, mul_zero] at hm; exact hj0 hm
    have hm1 : 1 ≤ m.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm_ne)
    have hle : q ≤ (v j0).natAbs := by
      rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right q hm1
    exact Nat.not_lt.mpr hle (hv_bd j0)
  have hbij : (Finset.univ.filter (fun H : Fin k → Fin N → ZMod q => evalHash H v = 0)).card =
      Fintype.card (Fin k → {j : Fin N // j ≠ j0} → ZMod q) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun H _ i j => H i j.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro H₁ hH₁ H₂ hH₂ heq
      have hz1 := (Finset.mem_filter.mp hH₁).2
      have hz2 := (Finset.mem_filter.mp hH₂).2
      funext i j
      by_cases hjj0 : j = j0
      · subst hjj0
        have hi1 : ∑ t : Fin N, H₁ i t * (v t : ZMod q) = 0 := congrFun hz1 i
        have hi2 : ∑ t : Fin N, H₂ i t * (v t : ZMod q) = 0 := congrFun hz2 i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hi1 hi2
        have hsum_eq : ∑ t ∈ Finset.univ.erase j, H₁ i t * (v t : ZMod q) =
            ∑ t ∈ Finset.univ.erase j, H₂ i t * (v t : ZMod q) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have htne : t ≠ j := (Finset.mem_erase.mp ht).1
          have := congrFun (congrFun heq i) ⟨t, htne⟩
          rw [this]
        have hmul : H₁ i j * (v j : ZMod q) = H₂ i j * (v j : ZMod q) := by
          have : H₁ i j * (v j : ZMod q) + ∑ t ∈ Finset.univ.erase j, H₁ i t * (v t : ZMod q) =
              H₂ i j * (v j : ZMod q) + ∑ t ∈ Finset.univ.erase j, H₁ i t * (v t : ZMod q) := by
            rw [hi1, hsum_eq, hi2]
          exact add_right_cancel this
        exact mul_right_cancel₀ hmod_ne hmul
      · exact congrFun (congrFun heq i) ⟨j, hjj0⟩
    · intro G _
      let H' : Fin k → Fin N → ZMod q := fun i j =>
        if hj : j = j0 then
          -(∑ t : {t : Fin N // t ≠ j0}, G i t * (v t.1 : ZMod q)) * (v j0 : ZMod q)⁻¹
        else G i ⟨j, hj⟩
      refine ⟨H', Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩, ?_⟩
      · change ∑ j : Fin N, H' i j * (v j : ZMod q) = 0
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
        have h0 : H' i j0 * (v j0 : ZMod q) =
            -(∑ t : {t : Fin N // t ≠ j0}, G i t * (v t.1 : ZMod q)) := by
          simp only [H', ↓reduceDIte, mul_assoc, inv_mul_cancel₀ hmod_ne, mul_one]
        have hrest : ∑ j ∈ Finset.univ.erase j0, H' i j * (v j : ZMod q) =
            ∑ t : {t : Fin N // t ≠ j0}, G i t * (v t.1 : ZMod q) := by
          refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {t : Fin N // t ≠ j0}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun t _ => ⟨t.1, Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩, rfl⟩)
            (fun j hj => by simp only [H', (Finset.mem_erase.mp hj).1, ↓reduceDIte])
        rw [h0, hrest, neg_add_cancel]
      · funext i t; simp only [H', t.2, ↓reduceDIte]
  rw [hbij]
  have hcard_sub : Fintype.card {j : Fin N // j ≠ j0} + 1 = N := by
    have h1 : Fintype.card {j : Fin N // j ≠ j0} = N - 1 := by
      calc Fintype.card {j : Fin N // j ≠ j0}
          = Fintype.card {j : Fin N // ¬j = j0} := Fintype.card_congr (Equiv.refl _)
        _ = N - 1 := by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hle : 1 ≤ N := Fin.pos j0
    omega
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  calc Fintype.card {j : Fin N // j ≠ j0} * k + k
      = (Fintype.card {j : Fin N // j ≠ j0} + 1) * k := by ring
    _ = N * k := by rw [hcard_sub]

private lemma sum_bucket_sq_eq {q N k : ℕ} [Fact q.Prime] (P : Finset (Fin N → ℤ))
    (hbd : ∀ x ∈ P, ∀ y ∈ P, ∀ j : Fin N, (x j - y j).natAbs < q) :
    let Htot : ℝ := (Fintype.card (Fin k → Fin N → ZMod q) : ℝ)
    let Q : ℝ := ((q : ℝ) ^ k)
    ∑ H : Fin k → Fin N → ZMod q,
      ∑ u : Fin k → ZMod q, ((P.filter (fun x => evalHash H x = u)).card : ℝ) ^ 2 =
      Htot * ((P.card : ℝ) + (P.card : ℝ) * ((P.card : ℝ) - 1) / Q) := by
  intro Htot Q
  have hQpos : 0 < Q := pow_pos (Nat.cast_pos.mpr (Fact.out : q.Prime).pos) k
  have hinner : ∀ H : Fin k → Fin N → ZMod q,
      ∑ u : Fin k → ZMod q, ((P.filter (fun x => evalHash H x = u)).card : ℝ) ^ 2 =
        ∑ x ∈ P, ∑ y ∈ P, (if evalHash H (x - y) = 0 then (1 : ℝ) else 0) := by
    intro H
    have h1 : ∀ u : Fin k → ZMod q,
        ((P.filter (fun x => evalHash H x = u)).card : ℝ) ^ 2 =
          ∑ x ∈ P, ∑ y ∈ P, (if evalHash H x = u ∧ evalHash H y = u then (1 : ℝ) else 0) := by
      intro u
      rw [sq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Nat.cast_one, one_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : evalHash H x = u
      · simp [hx]
      · simp [hx]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : evalHash H x = evalHash H y
    · have hsub0 : evalHash H (x - y) = 0 := by rw [evalHash_sub, hxy, sub_self]
      simp only [hsub0, ↓reduceIte]
      have huniq : ∑ u : Fin k → ZMod q, (if evalHash H x = u ∧ evalHash H y = u then (1 : ℝ) else 0) =
          ∑ u : Fin k → ZMod q, (if u = evalHash H x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hxy]; by_cases hu : u = evalHash H y <;> simp [hu, eq_comm]
      rw [huniq]; simp
    · have hsubne : evalHash H (x - y) ≠ 0 := by
        rw [evalHash_sub]; exact sub_ne_zero.mpr hxy
      simp only [hsubne, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hnot : ¬(evalHash H x = u ∧ evalHash H y = u) := fun ⟨h1, h2⟩ => hxy (h1.trans h2.symm)
      simp [hnot]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hpair : ∑ x ∈ P, ∑ H : Fin k → Fin N → ZMod q,
      ∑ y ∈ P, (if evalHash H (x - y) = 0 then (1 : ℝ) else 0) =
      ∑ x ∈ P, ∑ y ∈ P,
        ((Finset.univ.filter (fun H : Fin k → Fin N → ZMod q => evalHash H (x - y) = 0)).card : ℝ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  rw [hpair]
  have heval : ∀ x ∈ P, ∀ y ∈ P,
      ((Finset.univ.filter (fun H : Fin k → Fin N → ZMod q => evalHash H (x - y) = 0)).card : ℝ) =
        if x = y then Htot else Htot / Q := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, sub_self]
      have hzero : ∀ H : Fin k → Fin N → ZMod q, evalHash H 0 = 0 := fun H =>
        funext fun i => by simp [evalHash]
      have hfilt : Finset.univ.filter (fun H : Fin k → Fin N → ZMod q => evalHash H 0 = 0) = Finset.univ := by
        ext H; simp [hzero H]
      rw [hfilt, Finset.card_univ]
    · simp only [hxy, ↓reduceIte]
      have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hker := card_hash_kernel (q := q) (k := k) hsub_ne (hbd x hx y hy)
      have hkerR : ((Finset.univ.filter (fun H : Fin k → Fin N → ZMod q => evalHash H (x - y) = 0)).card : ℝ) * Q =
          Htot := by simp only [Q, Htot]; exact_mod_cast hker
      exact eq_div_of_mul_eq (ne_of_gt hQpos) hkerR
  calc ∑ x ∈ P, ∑ y ∈ P,
        ((Finset.univ.filter (fun H : Fin k → Fin N → ZMod q => evalHash H (x - y) = 0)).card : ℝ)
      = ∑ x ∈ P, ∑ y ∈ P, (if x = y then Htot else Htot / Q) :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => heval x hx y hy
    _ = ∑ x ∈ P, (Htot + ((P.card : ℝ) - 1) * (Htot / Q)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.add_sum_erase P _ hx]
        simp only [↓reduceIte]
        congr 1
        have herase : ∑ y ∈ P.erase x, (if x = y then Htot else Htot / Q) =
            ∑ _y ∈ P.erase x, (Htot / Q) := by
          refine Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1.symm]
        rw [herase, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx]
        have hpos1 : 1 ≤ P.card := Finset.one_le_card.mpr ⟨x, hx⟩
        rw [Nat.cast_sub hpos1, Nat.cast_one]
    _ = (P.card : ℝ) * (Htot + ((P.card : ℝ) - 1) * (Htot / Q)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = Htot * ((P.card : ℝ) + (P.card : ℝ) * ((P.card : ℝ) - 1) / Q) := by ring

theorem exists_good_hash_bucket {q N k : ℕ} [Fact q.Prime]
    (E_N : Finset (Fin N → ℤ × ℤ)) (hEne : E_N.Nonempty)
    (R : ℝ) (hRpos : 0 < R) :
    let projA : (Fin N → ℤ × ℤ) → (Fin N → ℤ) := fun f j => (f j).1
    let projB : (Fin N → ℤ × ℤ) → (Fin N → ℤ) := fun f j => (f j).2
    let projS : (Fin N → ℤ × ℤ) → (Fin N → ℤ) := fun f j => (f j).1 + (f j).2
    let projD : (Fin N → ℤ × ℤ) → (Fin N → ℤ) := fun f j => (f j).1 - (f j).2
    let A_N := E_N.image projA
    let B_N := E_N.image projB
    let S_N := E_N.image projS
    let M : ℝ := max (A_N.card : ℝ) (max (B_N.card : ℝ) (S_N.card : ℝ))
    let Q : ℝ := (q : ℝ) ^ k
    (∀ Bad ⊆ A_N, ((E_N.filter (fun f => projA f ∈ Bad)).card : ℝ) * (A_N.card : ℝ) = (Bad.card : ℝ) * (E_N.card : ℝ)) →
    (∀ Bad ⊆ B_N, ((E_N.filter (fun f => projB f ∈ Bad)).card : ℝ) * (B_N.card : ℝ) = (Bad.card : ℝ) * (E_N.card : ℝ)) →
    (∀ Bad ⊆ S_N, ((E_N.filter (fun f => projS f ∈ Bad)).card : ℝ) * (S_N.card : ℝ) = (Bad.card : ℝ) * (E_N.card : ℝ)) →
    (∀ x ∈ A_N, ∀ y ∈ A_N, ∀ j : Fin N, (x j - y j).natAbs < q) →
    (∀ x ∈ B_N, ∀ y ∈ B_N, ∀ j : Fin N, (x j - y j).natAbs < q) →
    (∀ x ∈ S_N, ∀ y ∈ S_N, ∀ j : Fin N, (x j - y j).natAbs < q) →
    (∀ d : Fin N → ℤ, ((E_N.filter (fun f => projD f = d)).card : ℝ) ≤ R) →
    40 * R ≤ Q →
    Q ≤ M →
    ∃ (A' B' : Finset (Fin N → ℤ)) (G' : Finset ((Fin N → ℤ) × (Fin N → ℤ))),
      G' ⊆ A' ×ˢ B' ∧
      (A'.card : ℝ) ≤ 80 * M / Q ∧
      (B'.card : ℝ) ≤ 80 * M / Q ∧
      ((G'.image (fun p => p.1 + p.2)).card : ℝ) ≤ 80 * M / Q ∧
      (9 / 10 : ℝ) * (E_N.card : ℝ) / Q ^ 2 ≤ ((G'.image (fun p => p.1 - p.2)).card : ℝ) := by
  intro projA projB projS projD A_N B_N S_N M Q hdegA hdegB hdegS hbdA hbdB hbdS hfib h40R hQM
  have hQpos : 0 < Q := pow_pos (Nat.cast_pos.mpr (Fact.out : q.Prime).pos) k
  have hEpos : (0 : ℝ) < (E_N.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hApos : (0 : ℝ) < (A_N.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hEne.image projA))
  have hBpos : (0 : ℝ) < (B_N.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hEne.image projB))
  have hSpos : (0 : ℝ) < (S_N.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hEne.image projS))
  have hMpos : 0 < M := lt_of_lt_of_le hQpos hQM
  let T : ℝ := 80 * M / Q
  have hTpos : 0 < T := div_pos (by positivity) hQpos
  let Htot : ℝ := (Fintype.card (Fin k → Fin N → ZMod q) : ℝ)
  have hHpos : 0 < Htot := by
    have : 0 < Fintype.card (Fin k → Fin N → ZMod q) := by
      simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_pos (pow_pos (Fact.out : q.Prime).pos N) k
    exact Nat.cast_pos.mpr this
  let YP (P : Finset (Fin N → ℤ)) (H : Fin k → Fin N → ZMod q) : ℝ :=
    ∑ u : Fin k → ZMod q, ((P.filter (fun x => evalHash H x = u)).card : ℝ) ^ 2
  let ColPairs : Finset ((Fin N → ℤ × ℤ) × (Fin N → ℤ × ℤ)) :=
    (E_N ×ˢ E_N).filter (fun p => p.1 ≠ p.2 ∧ projD p.1 = projD p.2)
  let Y4 (H : Fin k → Fin N → ZMod q) : ℝ :=
    ((ColPairs.filter (fun p => evalHash H (projA p.1 - projA p.2) = 0)).card : ℝ)
  let Ψ (H : Fin k → Fin N → ZMod q) : ℝ :=
    YP A_N H / (T * (A_N.card : ℝ)) +
    YP B_N H / (T * (B_N.card : ℝ)) +
    YP S_N H / (T * (S_N.card : ℝ)) +
    Y4 H / (E_N.card : ℝ)
  have havgP : ∀ (P : Finset (Fin N → ℤ)), (0 : ℝ) < (P.card : ℝ) → (P.card : ℝ) ≤ M →
      (∀ x ∈ P, ∀ y ∈ P, ∀ j : Fin N, (x j - y j).natAbs < q) →
      (∑ H : Fin k → Fin N → ZMod q, YP P H / (T * (P.card : ℝ))) ≤ Htot * (1 / 40 : ℝ) := by
    intro P hPpos hPM hbdP
    rw [← Finset.sum_div]
    have hsum := sum_bucket_sq_eq (q := q) (k := k) P hbdP
    change (∑ H : Fin k → Fin N → ZMod q, YP P H) =
      Htot * ((P.card : ℝ) + (P.card : ℝ) * ((P.card : ℝ) - 1) / Q) at hsum
    rw [hsum]
    have h1 : (P.card : ℝ) + (P.card : ℝ) * ((P.card : ℝ) - 1) / Q ≤
        (P.card : ℝ) * (1 + (P.card : ℝ) / Q) := by
      have hsub : (P.card : ℝ) - 1 ≤ (P.card : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hPpos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hQpos)
      have hrhs : (P.card : ℝ) * (1 + (P.card : ℝ) / Q) = (P.card : ℝ) + (P.card : ℝ) * (P.card : ℝ) / Q := by ring
      linarith
    have h2 : Htot * ((P.card : ℝ) + (P.card : ℝ) * ((P.card : ℝ) - 1) / Q) / (T * (P.card : ℝ)) ≤
        Htot * (1 + (P.card : ℝ) / Q) / T := by
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hHpos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt (mul_pos hTpos hPpos))
      refine le_trans hdiv (le_of_eq ?_)
      field_simp [ne_of_gt hPpos, ne_of_gt hTpos]
    refine le_trans h2 ?_
    have h3 : (1 + (P.card : ℝ) / Q) / T ≤ 1 / 40 := by
      simp only [T]
      rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 40)]
      have h4 : (1 + (P.card : ℝ) / Q) * Q = Q + (P.card : ℝ) := by
        field_simp [ne_of_gt hQpos]
      nlinarith
    have := mul_le_mul_of_nonneg_left h3 (le_of_lt hHpos)
    linarith [show Htot * (1 + (P.card : ℝ) / Q) / T = Htot * ((1 + (P.card : ℝ) / Q) / T) by ring]
  have havg4 : (∑ H : Fin k → Fin N → ZMod q, Y4 H / (E_N.card : ℝ)) ≤ Htot * (1 / 40 : ℝ) := by
    rw [← Finset.sum_div]
    have hcol_card : (ColPairs.card : ℝ) ≤ (E_N.card : ℝ) * R := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := E_N)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
      rw [Nat.cast_sum]
      calc ∑ f ∈ E_N, ((∑ _p ∈ ColPairs with _p.1 = f, 1 : ℕ) : ℝ)
          ≤ ∑ _f ∈ E_N, R := by
            refine Finset.sum_le_sum fun f hf => ?_
            rw [← Finset.card_eq_sum_ones]
            have hle : (ColPairs.filter (fun p => p.1 = f)).card ≤
                (E_N.filter (fun g => projD g = projD f)).card := by
              refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
              · intro p hp
                rw [Finset.mem_coe] at hp
                simp only [ColPairs, Finset.mem_filter, Finset.mem_product] at hp
                refine Finset.mem_filter.mpr ⟨hp.1.1.2, ?_⟩
                rw [← hp.1.2.2, hp.2]
              · intro p₁ hp₁ p₂ hp₂ h2
                rw [Finset.mem_coe] at hp₁ hp₂
                simp only [Finset.mem_filter] at hp₁ hp₂
                exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
            exact le_trans (Nat.cast_le.mpr hle) (hfib (projD f))
        _ = (E_N.card : ℝ) * R := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum4 : ∑ H : Fin k → Fin N → ZMod q, Y4 H = (ColPairs.card : ℝ) * (Htot / Q) := by
      simp only [Y4, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ p ∈ ColPairs,
          ∑ H : Fin k → Fin N → ZMod q, (((if evalHash H (projA p.1 - projA p.2) = 0 then 1 else 0) : ℕ) : ℝ) =
            Htot / Q := by
        intro ⟨f₁, f₂⟩ hp
        simp only [ColPairs, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hf₁, hf₂⟩, hne, hDeq⟩
        have hAne : projA f₁ - projA f₂ ≠ 0 := by
          intro h0
          have hAeq : projA f₁ = projA f₂ := sub_eq_zero.mp h0
          apply hne; funext j
          have h1 : (f₁ j).1 = (f₂ j).1 := congrFun hAeq j
          have h2 : (f₁ j).1 - (f₁ j).2 = (f₂ j).1 - (f₂ j).2 := congrFun hDeq j
          exact Prod.ext h1 (by linarith)
        have hker := card_hash_kernel (q := q) (k := k) hAne
          (hbdA (projA f₁) (Finset.mem_image_of_mem projA hf₁)
                (projA f₂) (Finset.mem_image_of_mem projA hf₂))
        have hkerR : ((Finset.univ.filter (fun H : Fin k → Fin N → ZMod q =>
            evalHash H (projA f₁ - projA f₂) = 0)).card : ℝ) * Q = Htot := by
          simp only [Q, Htot]; exact_mod_cast hker
        rw [← Nat.cast_sum, ← Finset.card_filter]
        exact eq_div_of_mul_eq (ne_of_gt hQpos) hkerR
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum4]
    have h1 : (ColPairs.card : ℝ) * (Htot / Q) / (E_N.card : ℝ) ≤ (E_N.card : ℝ) * R * (Htot / Q) / (E_N.card : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcol_card (div_nonneg (le_of_lt hHpos) (le_of_lt hQpos)))
        (le_of_lt hEpos)
    refine le_trans h1 ?_
    have h2 : (E_N.card : ℝ) * R * (Htot / Q) / (E_N.card : ℝ) = Htot * (R / Q) := by
      field_simp [ne_of_gt hEpos, ne_of_gt hQpos]
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hHpos)
    rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 40)]
    linarith
  have havgΨ : ∑ H : Fin k → Fin N → ZMod q, Ψ H ≤ Htot * (1 / 10 : ℝ) := by
    have hsplit : ∑ H : Fin k → Fin N → ZMod q, Ψ H =
        (∑ H, YP A_N H / (T * (A_N.card : ℝ))) +
        (∑ H, YP B_N H / (T * (B_N.card : ℝ))) +
        (∑ H, YP S_N H / (T * (S_N.card : ℝ))) +
        (∑ H, Y4 H / (E_N.card : ℝ)) := by
      simp only [Ψ, Finset.sum_add_distrib]
    rw [hsplit]
    have hA := havgP A_N hApos (le_max_left _ _) hbdA
    have hB := havgP B_N hBpos (le_trans (le_max_left _ _) (le_max_right _ _)) hbdB
    have hS := havgP S_N hSpos (le_trans (le_max_right _ _) (le_max_right _ _)) hbdS
    linarith
  have hexH : ∃ H : Fin k → Fin N → ZMod q, Ψ H ≤ 1 / 10 := by
    by_contra hall
    push Not at hall
    have hgt : Htot * (1 / 10 : ℝ) < ∑ H : Fin k → Fin N → ZMod q, Ψ H := by
      have hne : (Finset.univ : Finset (Fin k → Fin N → ZMod q)).Nonempty :=
        ⟨fun _ _ => 0, Finset.mem_univ _⟩
      calc Htot * (1 / 10 : ℝ)
          = ∑ _H : Fin k → Fin N → ZMod q, (1 / 10 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < ∑ H : Fin k → Fin N → ZMod q, Ψ H := Finset.sum_lt_sum_of_nonempty hne fun H _ => hall H
    linarith
  rcases hexH with ⟨H, hHle⟩
  let BadA : Finset (Fin N → ℤ) :=
    A_N.filter (fun x => T < ((A_N.filter (fun y => evalHash H y = evalHash H x)).card : ℝ))
  let BadB : Finset (Fin N → ℤ) :=
    B_N.filter (fun x => T < ((B_N.filter (fun y => evalHash H y = evalHash H x)).card : ℝ))
  let BadS : Finset (Fin N → ℤ) :=
    S_N.filter (fun x => T < ((S_N.filter (fun y => evalHash H y = evalHash H x)).card : ℝ))
  have hBad_bound : ∀ (P : Finset (Fin N → ℤ)),
      ((P.filter (fun x => T < ((P.filter (fun y => evalHash H y = evalHash H x)).card : ℝ))).card : ℝ) * T ≤
        YP P H := by
    intro P
    let Bad := P.filter (fun x => T < ((P.filter (fun y => evalHash H y = evalHash H x)).card : ℝ))
    have h1 : (Bad.card : ℝ) * T = ∑ _x ∈ Bad, T := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 : ∑ _x ∈ Bad, T ≤
        ∑ x ∈ Bad, ((P.filter (fun y => evalHash H y = evalHash H x)).card : ℝ) :=
      Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2
    refine le_trans h2 ?_
    have h3 : ∑ x ∈ Bad, ((P.filter (fun y => evalHash H y = evalHash H x)).card : ℝ) ≤
        ∑ x ∈ P, ((P.filter (fun y => evalHash H y = evalHash H x)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    refine le_trans h3 (le_of_eq ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (g := evalHash H) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcongr : ∑ x ∈ P with evalHash H x = u,
        ((P.filter (fun y => evalHash H y = evalHash H x)).card : ℝ) =
        ∑ _x ∈ P with evalHash H _x = u, ((P.filter (fun y => evalHash H y = u)).card : ℝ) :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, sq]
  let DelA := E_N.filter (fun f => projA f ∈ BadA)
  let DelB := E_N.filter (fun f => projB f ∈ BadB)
  let DelS := E_N.filter (fun f => projS f ∈ BadS)
  let Del4 := E_N.filter (fun f₁ => ∃ f₂ ∈ E_N, f₁ ≠ f₂ ∧ projD f₁ = projD f₂ ∧ evalHash H (projA f₁ - projA f₂) = 0)
  have hDelA : (DelA.card : ℝ) ≤ (YP A_N H / (T * (A_N.card : ℝ))) * (E_N.card : ℝ) := by
    have h1 := hdegA BadA (Finset.filter_subset _ _)
    have h2 := hBad_bound A_N
    have h3 : (BadA.card : ℝ) ≤ YP A_N H / T := (le_div_iff₀ hTpos).mpr h2
    have h4 : (DelA.card : ℝ) = ((BadA.card : ℝ) / (A_N.card : ℝ)) * (E_N.card : ℝ) := by
      have : (DelA.card : ℝ) * (A_N.card : ℝ) = (BadA.card : ℝ) * (E_N.card : ℝ) := h1
      field_simp [ne_of_gt hApos]; linarith
    rw [h4]
    have h5 : (BadA.card : ℝ) / (A_N.card : ℝ) ≤ YP A_N H / (T * (A_N.card : ℝ)) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right h3 (le_of_lt hApos)
    exact mul_le_mul_of_nonneg_right h5 (le_of_lt hEpos)
  have hDelB : (DelB.card : ℝ) ≤ (YP B_N H / (T * (B_N.card : ℝ))) * (E_N.card : ℝ) := by
    have h1 := hdegB BadB (Finset.filter_subset _ _)
    have h2 := hBad_bound B_N
    have h3 : (BadB.card : ℝ) ≤ YP B_N H / T := (le_div_iff₀ hTpos).mpr h2
    have h4 : (DelB.card : ℝ) = ((BadB.card : ℝ) / (B_N.card : ℝ)) * (E_N.card : ℝ) := by
      have : (DelB.card : ℝ) * (B_N.card : ℝ) = (BadB.card : ℝ) * (E_N.card : ℝ) := h1
      field_simp [ne_of_gt hBpos]; linarith
    rw [h4]
    have h5 : (BadB.card : ℝ) / (B_N.card : ℝ) ≤ YP B_N H / (T * (B_N.card : ℝ)) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right h3 (le_of_lt hBpos)
    exact mul_le_mul_of_nonneg_right h5 (le_of_lt hEpos)
  have hDelS : (DelS.card : ℝ) ≤ (YP S_N H / (T * (S_N.card : ℝ))) * (E_N.card : ℝ) := by
    have h1 := hdegS BadS (Finset.filter_subset _ _)
    have h2 := hBad_bound S_N
    have h3 : (BadS.card : ℝ) ≤ YP S_N H / T := (le_div_iff₀ hTpos).mpr h2
    have h4 : (DelS.card : ℝ) = ((BadS.card : ℝ) / (S_N.card : ℝ)) * (E_N.card : ℝ) := by
      have : (DelS.card : ℝ) * (S_N.card : ℝ) = (BadS.card : ℝ) * (E_N.card : ℝ) := h1
      field_simp [ne_of_gt hSpos]; linarith
    rw [h4]
    have h5 : (BadS.card : ℝ) / (S_N.card : ℝ) ≤ YP S_N H / (T * (S_N.card : ℝ)) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right h3 (le_of_lt hSpos)
    exact mul_le_mul_of_nonneg_right h5 (le_of_lt hEpos)
  have hDel4 : (Del4.card : ℝ) ≤ Y4 H := by
    have hnat : Del4.card ≤ (ColPairs.filter (fun p => evalHash H (projA p.1 - projA p.2) = 0)).card := by
      have hsub : Del4 ⊆ (ColPairs.filter (fun p => evalHash H (projA p.1 - projA p.2) = 0)).image Prod.fst := by
        intro f₁ hf₁
        rcases Finset.mem_filter.mp hf₁ with ⟨hf₁E, f₂, hf₂E, hne, hDeq, hH0⟩
        refine Finset.mem_image.mpr ⟨(f₁, f₂), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf₁E, hf₂E⟩, hne, hDeq⟩, hH0⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    simp only [Y4]; exact_mod_cast hnat
  let E_good := E_N \ (DelA ∪ DelB ∪ DelS ∪ Del4)
  have hEgood_card : (9 / 10 : ℝ) * (E_N.card : ℝ) ≤ (E_good.card : ℝ) := by
    have hsub_tot : E_N.card ≤ E_good.card + (DelA ∪ DelB ∪ DelS ∪ Del4).card := by
      have h1 := Finset.card_sdiff_add_card_inter E_N (DelA ∪ DelB ∪ DelS ∪ Del4)
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := E_N) (s₂ := DelA ∪ DelB ∪ DelS ∪ Del4))
      change E_N.card ≤ (E_N \ (DelA ∪ DelB ∪ DelS ∪ Del4)).card + (DelA ∪ DelB ∪ DelS ∪ Del4).card
      omega
    have hunion : (DelA ∪ DelB ∪ DelS ∪ Del4).card ≤ DelA.card + DelB.card + DelS.card + Del4.card := by
      have h1 := Finset.card_union_le (DelA ∪ DelB ∪ DelS) Del4
      have h2 := Finset.card_union_le (DelA ∪ DelB) DelS
      have h3 := Finset.card_union_le DelA DelB
      omega
    have htotR : (E_N.card : ℝ) ≤ (E_good.card : ℝ) + (DelA.card : ℝ) + (DelB.card : ℝ) + (DelS.card : ℝ) + (Del4.card : ℝ) := by
      have : E_N.card ≤ E_good.card + DelA.card + DelB.card + DelS.card + Del4.card := by omega
      exact_mod_cast this
    have hdel_le : (DelA.card : ℝ) + (DelB.card : ℝ) + (DelS.card : ℝ) + (Del4.card : ℝ) ≤
        Ψ H * (E_N.card : ℝ) := by
      have h4' : Y4 H / (E_N.card : ℝ) * (E_N.card : ℝ) = Y4 H := div_mul_cancel₀ _ (ne_of_gt hEpos)
      have hΨ : Ψ H * (E_N.card : ℝ) =
          (YP A_N H / (T * (A_N.card : ℝ))) * (E_N.card : ℝ) +
          (YP B_N H / (T * (B_N.card : ℝ))) * (E_N.card : ℝ) +
          (YP S_N H / (T * (S_N.card : ℝ))) * (E_N.card : ℝ) + Y4 H := by
        simp only [Ψ]; rw [add_mul, add_mul, add_mul, h4']
      linarith
    have hΨ10 : Ψ H * (E_N.card : ℝ) ≤ (1 / 10 : ℝ) * (E_N.card : ℝ) :=
      mul_le_mul_of_nonneg_right hHle (le_of_lt hEpos)
    linarith
  let bucketMap (f : Fin N → ℤ × ℤ) : (Fin k → ZMod q) × (Fin k → ZMod q) :=
    (evalHash H (projA f), evalHash H (projB f))
  have hQ2_card : ((Finset.univ : Finset ((Fin k → ZMod q) × (Fin k → ZMod q))).card : ℝ) = Q ^ 2 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast [Q]; ring
  have hex_uv : ∃ uv : (Fin k → ZMod q) × (Fin k → ZMod q),
      (9 / 10 : ℝ) * (E_N.card : ℝ) / Q ^ 2 ≤ ((E_good.filter (fun f => bucketMap f = uv)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_fib : (E_good.card : ℝ) =
        ∑ uv : (Fin k → ZMod q) × (Fin k → ZMod q),
          ((E_good.filter (fun f => bucketMap f = uv)).card : ℝ) := by
      have hnat : E_good.card = ∑ uv : (Fin k → ZMod q) × (Fin k → ZMod q),
          (E_good.filter (fun f => bucketMap f = uv)).card := by
        simp_rw [Finset.card_eq_sum_ones]
        rw [Finset.sum_fiberwise_of_maps_to (g := bucketMap) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      exact_mod_cast hnat
    have hne_uv : (Finset.univ : Finset ((Fin k → ZMod q) × (Fin k → ZMod q))).Nonempty :=
      ⟨(0, 0), Finset.mem_univ _⟩
    have hlt : (E_good.card : ℝ) <
        ∑ _uv : (Fin k → ZMod q) × (Fin k → ZMod q), ((9 / 10 : ℝ) * (E_N.card : ℝ) / Q ^ 2) := by
      rw [hsum_fib]
      exact Finset.sum_lt_sum_of_nonempty hne_uv fun uv _ => hall uv
    rw [Finset.sum_const, nsmul_eq_mul, hQ2_card, mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hQpos))] at hlt
    linarith
  rcases hex_uv with ⟨⟨u, v⟩, huv_card⟩
  let Gfib := E_good.filter (fun f => bucketMap f = (u, v))
  have hGne : Gfib.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ((Gfib.card : ℕ) : ℝ) = 0 := by simp [hemp]
    have hpos_lhs : (0 : ℝ) < (9 / 10 : ℝ) * (E_N.card : ℝ) / Q ^ 2 := by positivity
    linarith
  obtain ⟨f0, hf0⟩ := hGne
  have hf0_good := (Finset.mem_filter.mp hf0).1
  have hf0_uv := (Finset.mem_filter.mp hf0).2
  have hf0_E := (Finset.mem_sdiff.mp hf0_good).1
  have hf0_ndel := (Finset.mem_sdiff.mp hf0_good).2
  have hf0_u : evalHash H (projA f0) = u := congrArg Prod.fst hf0_uv
  have hf0_v : evalHash H (projB f0) = v := congrArg Prod.snd hf0_uv
  have hf0_uv_sum : evalHash H (projS f0) = u + v := by
    have hS_eq : projS f0 = projA f0 + projB f0 := rfl
    rw [hS_eq, evalHash_add, hf0_u, hf0_v]
  let A' := A_N.filter (fun x => evalHash H x = u)
  let B' := B_N.filter (fun y => evalHash H y = v)
  let G' := Gfib.image (fun f => (projA f, projB f))
  refine ⟨A', B', G', ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
    have hfE := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1
    have hfuv := (Finset.mem_filter.mp hf).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem projA hfE, congrArg Prod.fst hfuv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem projB hfE, congrArg Prod.snd hfuv⟩⟩
  ·
    have hnotBad : projA f0 ∉ BadA := fun h =>
      hf0_ndel (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hf0_E, h⟩))))
    have hmemA : projA f0 ∈ A_N := Finset.mem_image_of_mem projA hf0_E
    simp only [BadA, Finset.mem_filter, hmemA, true_and, not_lt, hf0_u] at hnotBad
    exact hnotBad
  ·
    have hnotBad : projB f0 ∉ BadB := fun h =>
      hf0_ndel (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hf0_E, h⟩))))
    have hmemB : projB f0 ∈ B_N := Finset.mem_image_of_mem projB hf0_E
    simp only [BadB, Finset.mem_filter, hmemB, true_and, not_lt, hf0_v] at hnotBad
    exact hnotBad
  ·
    have hnotBad : projS f0 ∉ BadS := fun h =>
      hf0_ndel (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hf0_E, h⟩)))
    have hmemS : projS f0 ∈ S_N := Finset.mem_image_of_mem projS hf0_E
    simp only [BadS, Finset.mem_filter, hmemS, true_and, not_lt, hf0_uv_sum] at hnotBad
    have hsubS : G'.image (fun p => p.1 + p.2) ⊆ S_N.filter (fun s => evalHash H s = u + v) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
      have hfE := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1
      have hfuv := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem projS hfE, ?_⟩
      change evalHash H (projA f + projB f) = u + v
      simp only [bucketMap, Prod.mk.injEq] at hfuv
      rw [evalHash_add, hfuv.1, hfuv.2]
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsubS)) hnotBad
  ·
    have hdiff_eq : G'.image (fun p => p.1 - p.2) = Gfib.image projD := by
      ext d
      simp only [G', Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(projA f, projB f), ⟨f, hf, rfl⟩, rfl⟩
    rw [hdiff_eq]
    have hinjD : Set.InjOn projD (Gfib : Set (Fin N → ℤ × ℤ)) := by
      intro f₁ hf₁ f₂ hf₂ hDeq
      by_contra hne
      have hf₁_good := (Finset.mem_filter.mp hf₁).1
      have hf₁_uv := (Finset.mem_filter.mp hf₁).2
      have hf₂_uv := (Finset.mem_filter.mp hf₂).2
      have hf₁E := (Finset.mem_sdiff.mp hf₁_good).1
      have hf₁_ndel := (Finset.mem_sdiff.mp hf₁_good).2
      have hf₂E := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf₂).1).1
      have hH0 : evalHash H (projA f₁ - projA f₂) = 0 := by
        simp only [bucketMap, Prod.mk.injEq] at hf₁_uv hf₂_uv
        rw [evalHash_sub, hf₁_uv.1, hf₂_uv.1, sub_self]
      have hmem4 : f₁ ∈ Del4 := Finset.mem_filter.mpr ⟨hf₁E, f₂, hf₂E, hne, hDeq, hH0⟩
      exact hf₁_ndel (Finset.mem_union_right _ hmem4)
    rw [Finset.card_image_of_injOn hinjD]
    exact huv_card

end C3bLower
