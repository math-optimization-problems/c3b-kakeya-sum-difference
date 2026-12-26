module

public import C3bLower.Reduction
public import C3bLower.TypeClass
public import C3bLower.LinearHash
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

namespace C3bLower

open Filter Topology

private lemma tendsto_log_add_one_div_atTop :
    Tendsto (fun x : ℝ => Real.log (x + 1) / x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x : ℝ => 2 * Real.sqrt (x + 1) / x) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx1 : 1 ≤ x + 1 := by linarith
    have hlog_nonneg : 0 ≤ Real.log (x + 1) := Real.log_nonneg hx1
    have hsqrt_pos : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log (x + 1) ≤ 2 * Real.sqrt (x + 1) := by
      have h1 : Real.log (Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log (Real.sqrt (x + 1)) = Real.log (x + 1) / 2 := Real.log_sqrt (by linarith)
      linarith
    rw [Real.norm_of_nonneg (div_nonneg hlog_nonneg (by linarith))]
    exact div_le_div_of_nonneg_right hlog_le (by linarith)
  · have hbound : ∀ᶠ x : ℝ in atTop, 2 * Real.sqrt (x + 1) / x ≤ 4 / Real.sqrt x := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hsq : Real.sqrt (x + 1) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt (by linarith)
      have hsq2 : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        nlinarith [Real.sqrt_nonneg x]
      have hnum : 2 * Real.sqrt (x + 1) ≤ 4 * Real.sqrt x := by linarith
      calc 2 * Real.sqrt (x + 1) / x
          ≤ 4 * Real.sqrt x / x := div_le_div_of_nonneg_right hnum (le_of_lt hxpos)
        _ = 4 / Real.sqrt x := by
            have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
            rw [div_eq_div_iff (ne_of_gt hxpos) (ne_of_gt hsq_pos)]
            have hx_eq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hxpos)
            nlinarith
    refine squeeze_zero' ?_ hbound ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (by positivity) (by linarith)
    · have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
        Filter.tendsto_atTop.mpr fun b => by
          filter_upwards [eventually_ge_atTop ((max b 0) ^ 2)] with x hx
          have h1 : max b 0 ≤ Real.sqrt x := by
            rw [Real.le_sqrt (le_max_right b 0) (le_trans (sq_nonneg _) hx)]
            exact hx
          exact le_trans (le_max_left b 0) h1
      simpa using tendsto_const_nhds.div_atTop (a := (4 : ℝ)) hsqrt_top

private lemma tendsto_poly_mul_exp_neg_zero {r : ℕ} {η : ℝ} (hη : 0 < η) :
    Tendsto (fun x : ℝ => (x + 1) ^ r * Real.exp (-x * η)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ r * Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r
  have hlin : Tendsto (fun x : ℝ => η * (x + 1)) atTop atTop :=
    (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).const_mul_atTop hη
  have hcomp := (h1.comp hlin).const_mul (Real.exp η / η ^ r)
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  dsimp only [Function.comp_apply]
  have hηne : η ^ r ≠ 0 := pow_ne_zero r (ne_of_gt hη)
  rw [mul_pow, show -(η * (x + 1)) = -x * η + (-η) by ring, Real.exp_add]
  have hexp_cancel : Real.exp η * Real.exp (-η) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hηne]
  exact hexp_cancel

theorem entropy_ineq_rational {c : ℝ}
    (hc : ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
      E ⊆ A ×ˢ B →
      ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
        (max (A.card : ℝ) (max (B.card : ℝ) ((E.image (fun p => p.1 + p.2)).card : ℝ))) ^ c)
    (Ω : Finset (ℤ × ℤ)) (hΩ : Ω.Nonempty) (w : ℤ × ℤ → ℕ) (hw : ∀ z ∈ Ω, 0 < w z) :
    let D : ℕ := ∑ z ∈ Ω, w z
    let p (z : ℤ × ℤ) : ℝ := (w z : ℝ) / (D : ℝ)
    let ΩX := Ω.image Prod.fst
    let ΩY := Ω.image Prod.snd
    let ΩS := Ω.image (fun z => z.1 + z.2)
    let ΩD := Ω.image (fun z => z.1 - z.2)
    let pX (x : ℤ) := ∑ z ∈ Ω with z.1 = x, p z
    let pY (y : ℤ) := ∑ z ∈ Ω with z.2 = y, p z
    let pS (s : ℤ) := ∑ z ∈ Ω with z.1 + z.2 = s, p z
    let pD (d : ℤ) := ∑ z ∈ Ω with z.1 - z.2 = d, p z
    let HXY := shannonH Ω p
    let HX := shannonH ΩX pX
    let HY := shannonH ΩY pY
    let HS := shannonH ΩS pS
    let HD := shannonH ΩD pD
    let Hmax := max HX (max HY HS)
    0 < Hmax + HD - HXY →
    2 * HD - HXY ≤ c * (Hmax + HD - HXY) := by
  intro D p ΩX ΩY ΩS ΩD pX pY pS pD HXY HX HY HS HD Hmax hηpos
  have hc1 : 1 ≤ c := one_le_of_kakeya_bound hc
  have hc0 : 0 ≤ c := by linarith
  have hD : 0 < D := by
    rcases hΩ with ⟨z0, hz0⟩
    exact lt_of_lt_of_le (hw z0 hz0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz0)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hp_pos : ∀ z ∈ Ω, 0 < p z := fun z hz => div_pos (Nat.cast_pos.mpr (hw z hz)) hDpos
  have hΔ_nonneg : 0 ≤ HXY - HD := by
    have := shannonH_pushforward_le hp_pos (fun z : ℤ × ℤ => z.1 - z.2)
    linarith
  let Δ : ℝ := HXY - HD
  let η : ℝ := Hmax - Δ
  have hη : 0 < η := by simp only [η, Δ]; linarith
  let L : ℕ := Ω.sup (fun z => max z.1.natAbs z.2.natAbs)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (4 * L + 2)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
    have : 2 ≤ q := hq_prime.two_le
    exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hΩ_bd : ∀ z ∈ Ω, z.1.natAbs ≤ L ∧ z.2.natAbs ≤ L := by
    intro z hz
    have h1 : max z.1.natAbs z.2.natAbs ≤ L :=
      Finset.le_sup (f := fun z : ℤ × ℤ => max z.1.natAbs z.2.natAbs) hz
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1⟩
  let C1 : ℝ := 9 / (16000 * (q : ℝ) ^ 2)
  have hC1_pos : 0 < C1 := by positivity
  have hstep : ∀ᶠ m : ℕ in atTop,
      (Real.log C1 - (Ω.card : ℝ) * Real.log (((m * D : ℕ) : ℝ) + 1)) / ((m * D : ℕ) : ℝ) +
        (2 * HD - HXY) ≤
      (c * Real.log 2) / ((m * D : ℕ) : ℝ) + c * (Hmax + HD - HXY) := by
    have hN_top : Tendsto (fun m : ℕ => ((m * D : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun m : ℕ => (m : ℝ) * (D : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hDpos
      exact h1.congr fun m => by push_cast; rfl
    have hsmall : Tendsto (fun m : ℕ =>
        40 * (q : ℝ) * ((((m * D : ℕ) : ℝ) + 1) ^ Ω.card * Real.exp (-((m * D : ℕ) : ℝ) * η)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_poly_mul_exp_neg_zero (r := Ω.card) hη).comp hN_top).const_mul (40 * (q : ℝ))
    have hev_small : ∀ᶠ m : ℕ in atTop,
        40 * (q : ℝ) * ((((m * D : ℕ) : ℝ) + 1) ^ Ω.card * Real.exp (-((m * D : ℕ) : ℝ) * η)) ≤ 1 :=
      hsmall.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [eventually_ge_atTop 1, hev_small] with m hm hsm
    have hm_pos : 0 < m := by omega
    let N : ℕ := m * D
    have hN : 0 < N := Nat.mul_pos hm_pos hD
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let E_N := typeClass Ω (fun z => m * w z) N
    let projA : (Fin N → ℤ × ℤ) → (Fin N → ℤ) := fun f j => (f j).1
    let projB : (Fin N → ℤ × ℤ) → (Fin N → ℤ) := fun f j => (f j).2
    let projS : (Fin N → ℤ × ℤ) → (Fin N → ℤ) := fun f j => (f j).1 + (f j).2
    let projD : (Fin N → ℤ × ℤ) → (Fin N → ℤ) := fun f j => (f j).1 - (f j).2
    let A_N := E_N.image projA
    let B_N := E_N.image projB
    let S_N := E_N.image projS
    let M : ℝ := max (A_N.card : ℝ) (max (B_N.card : ℝ) (S_N.card : ℝ))
    have hE_low : Real.exp ((N : ℝ) * HXY) ≤ (((N + 1 : ℕ) : ℝ) ^ Ω.card) * (E_N.card : ℝ) :=
      card_typeClass_ge_exp hm_pos hΩ hw
    have hEne : E_N.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (E_N.card : ℝ) = 0 := by simp [hemp]
      linarith [Real.exp_pos ((N : ℝ) * HXY), show (((N + 1 : ℕ) : ℝ) ^ Ω.card) * (E_N.card : ℝ) = 0 by simp [h0]]
    have hmarg : ∀ (φ : ℤ × ℤ → ℤ),
        let Ωφ := Ω.image φ
        let wφ (x : ℤ) := ∑ z ∈ Ω with φ z = x, w z
        let pφ (x : ℤ) := ∑ z ∈ Ω with φ z = x, p z
        let P_N := E_N.image (fun f j => φ (f j))
        (P_N.card : ℝ) ≤ Real.exp ((N : ℝ) * shannonH Ωφ pφ) ∧
        Real.exp ((N : ℝ) * shannonH Ωφ pφ) ≤ (((N + 1 : ℕ) : ℝ) ^ Ω.card) * (P_N.card : ℝ) := by
      intro φ Ωφ wφ pφ P_N
      have hPeq := image_proj_eq_typeClass hm_pos hΩ hw φ
      dsimp only at hPeq
      have hΩφ_ne : Ωφ.Nonempty := hΩ.image φ
      have hwφ_pos : ∀ x ∈ Ωφ, 0 < wφ x := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        exact lt_of_lt_of_le (hw z hz)
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hz, rfl⟩))
      have hsum_wφ : ∑ x ∈ Ωφ, wφ x = D := by
        simp only [wφ, D]
        exact Finset.sum_fiberwise_of_maps_to (g := φ) (t := Ωφ) (fun z hz => Finset.mem_image_of_mem φ hz) w
      have hpφ_eq : ∀ x, pφ x = (wφ x : ℝ) / (D : ℝ) := by
        intro x; simp only [pφ, p, wφ, ← Finset.sum_div, Nat.cast_sum]
      have hH_eq : shannonH Ωφ pφ = shannonH Ωφ (fun x => ((m * wφ x : ℕ) : ℝ) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hpφ_eq x]
        congr 1
        simp only [N, Nat.cast_mul]
        have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
        field_simp [hmne, ne_of_gt hDpos]
      constructor
      · change ((E_N.image (fun f j => φ (f j))).card : ℝ) ≤ Real.exp ((N : ℝ) * shannonH Ωφ pφ)
        rw [hPeq, hH_eq]
        refine card_typeClass_le_exp hN (fun x hx => Nat.mul_pos hm_pos (hwφ_pos x hx)) ?_
        rw [← Finset.mul_sum, hsum_wφ]
      · have hlow := card_typeClass_ge_exp hm_pos hΩφ_ne hwφ_pos
        dsimp only at hlow
        rw [hsum_wφ] at hlow
        have hH_eq2 : shannonH Ωφ (fun x => (wφ x : ℝ) / (D : ℝ)) = shannonH Ωφ pφ :=
          Finset.sum_congr rfl fun x _ => by rw [hpφ_eq x]
        rw [hH_eq2, ← hPeq] at hlow
        refine le_trans hlow (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
        exact pow_le_pow_right₀ h1 Finset.card_image_le
    obtain ⟨hA_up, hA_low⟩ := hmarg Prod.fst
    obtain ⟨hB_up, hB_low⟩ := hmarg Prod.snd
    obtain ⟨hS_up, hS_low⟩ := hmarg (fun z => z.1 + z.2)
    have hM_up : M ≤ Real.exp ((N : ℝ) * Hmax) := by
      refine max_le (le_trans hA_up (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hNpos))))
        (max_le (le_trans hB_up (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hNpos))))
          (le_trans hS_up (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hNpos)))))
    have hM_low : Real.exp ((N : ℝ) * Hmax) ≤ (((N + 1 : ℕ) : ℝ) ^ Ω.card) * M := by
      simp only [Hmax]
      rcases max_cases HX (max HY HS) with ⟨hmax1, _⟩ | ⟨hmax1, _⟩
      · rw [hmax1]
        exact le_trans hA_low (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      · rcases max_cases HY HS with ⟨hmax2, _⟩ | ⟨hmax2, _⟩
        · rw [hmax1, hmax2]
          exact le_trans hB_low (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity))
        · rw [hmax1, hmax2]
          exact le_trans hS_low (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))
    let R : ℝ := Real.exp ((N : ℝ) * Δ)
    have hR_ge1 : 1 ≤ R := Real.one_le_exp (mul_nonneg (le_of_lt hNpos) hΔ_nonneg)
    have hRpos : 0 < R := by linarith
    have hex_k : ∃ k : ℕ, 40 * R ≤ (q : ℝ) ^ k :=
      (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq_gt1) (40 * R)).exists
    classical
    let k : ℕ := Nat.find hex_k
    have hk_ge : 40 * R ≤ (q : ℝ) ^ k := Nat.find_spec hex_k
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk_ge
      linarith
    have hk_lt : (q : ℝ) ^ (k - 1) < 40 * R := by
      by_contra hle
      push Not at hle
      exact Nat.find_min hex_k (by omega : k - 1 < k) hle
    let Q : ℝ := (q : ℝ) ^ k
    have hQpos : 0 < Q := pow_pos hq_pos k
    have hQ_up : Q < 40 * (q : ℝ) * R := by
      have hpow : Q = (q : ℝ) * (q : ℝ) ^ (k - 1) := by
        simp only [Q]
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
      rw [hpow]
      nlinarith
    have hQM : Q ≤ M := by
      have hN1 : (((N + 1 : ℕ) : ℝ) ^ Ω.card) = (((N : ℝ) + 1) ^ Ω.card) := by push_cast; rfl
      have h1 : Q * (((N + 1 : ℕ) : ℝ) ^ Ω.card) ≤ Real.exp ((N : ℝ) * Hmax) := by
        have hmul_pos : 0 < Real.exp ((N : ℝ) * Hmax) := Real.exp_pos _
        have hsm' : 40 * (q : ℝ) * (((N + 1 : ℕ) : ℝ) ^ Ω.card) * Real.exp (-(N : ℝ) * η) ≤ 1 := by
          rw [hN1]; linarith
        have hmul := mul_le_mul_of_nonneg_right hsm' (le_of_lt hmul_pos)
        rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
        have hexp_eq : -(N : ℝ) * η + (N : ℝ) * Hmax = (N : ℝ) * Δ := by simp only [η]; ring
        rw [hexp_eq] at hmul
        have hQ_mul : Q * (((N + 1 : ℕ) : ℝ) ^ Ω.card) ≤
            (40 * (q : ℝ) * R) * (((N + 1 : ℕ) : ℝ) ^ Ω.card) :=
          mul_le_mul_of_nonneg_right (le_of_lt hQ_up) (by positivity)
        linarith [show (40 * (q : ℝ) * R) * (((N + 1 : ℕ) : ℝ) ^ Ω.card) =
          40 * (q : ℝ) * (((N + 1 : ℕ) : ℝ) ^ Ω.card * Real.exp ((N : ℝ) * Δ)) by simp only [R]; ring]
      have hden_pos : 0 < (((N + 1 : ℕ) : ℝ) ^ Ω.card) := by positivity
      have h2 : Q * (((N + 1 : ℕ) : ℝ) ^ Ω.card) ≤ M * (((N + 1 : ℕ) : ℝ) ^ Ω.card) := by linarith
      exact le_of_mul_le_mul_right h2 hden_pos
    have hbdA : ∀ x ∈ A_N, ∀ y ∈ A_N, ∀ j : Fin N, (x j - y j).natAbs < q := by
      intro x hx y hy j
      rcases Finset.mem_image.mp hx with ⟨fx, hfx, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨fy, hfy, rfl⟩
      simp only [projA]
      have h1 := (hΩ_bd (fx j) ((mem_typeClass.mp hfx).1 j)).1
      have h2 := (hΩ_bd (fy j) ((mem_typeClass.mp hfy).1 j)).1
      have htri := Int.natAbs_sub_le (fx j).1 (fy j).1
      omega
    have hbdB : ∀ x ∈ B_N, ∀ y ∈ B_N, ∀ j : Fin N, (x j - y j).natAbs < q := by
      intro x hx y hy j
      rcases Finset.mem_image.mp hx with ⟨fx, hfx, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨fy, hfy, rfl⟩
      simp only [projB]
      have h1 := (hΩ_bd (fx j) ((mem_typeClass.mp hfx).1 j)).2
      have h2 := (hΩ_bd (fy j) ((mem_typeClass.mp hfy).1 j)).2
      have htri := Int.natAbs_sub_le (fx j).2 (fy j).2
      omega
    have hbdS : ∀ x ∈ S_N, ∀ y ∈ S_N, ∀ j : Fin N, (x j - y j).natAbs < q := by
      intro x hx y hy j
      rcases Finset.mem_image.mp hx with ⟨fx, hfx, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨fy, hfy, rfl⟩
      simp only [projS]
      have h1 := hΩ_bd (fx j) ((mem_typeClass.mp hfx).1 j)
      have h2 := hΩ_bd (fy j) ((mem_typeClass.mp hfy).1 j)
      have ht1 := Int.natAbs_add_le (fx j).1 (fx j).2
      have ht2 := Int.natAbs_add_le (fy j).1 (fy j).2
      have htri := Int.natAbs_sub_le ((fx j).1 + (fx j).2) ((fy j).1 + (fy j).2)
      omega
    have hfib : ∀ d : Fin N → ℤ, ((E_N.filter (fun f => projD f = d)).card : ℝ) ≤ R := by
      intro d
      have h := fiber_card_le_exp_diff hm_pos hΩ hw (fun z : ℤ × ℤ => z.1 - z.2) d
      dsimp only at h
      have hHD_eq : shannonH ΩD (fun x => ((∑ z ∈ Ω with z.1 - z.2 = x, w z : ℕ) : ℝ) / (D : ℝ)) = HD := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; simp only [pD, p, ← Finset.sum_div, Nat.cast_sum]
      change ((E_N.filter (fun f => (fun j => (f j).1 - (f j).2) = d)).card : ℝ) ≤
        Real.exp ((N : ℝ) * (shannonH Ω p - HD))
      rw [← hHD_eq]
      exact h
    obtain ⟨A', B', G', hGsub, hA'le, hB'le, hS'le, hD'ge⟩ :=
      exists_good_hash_bucket (q := q) (k := k) E_N hEne R hRpos
        (card_filter_proj_mem_mul hm_pos hΩ hw Prod.fst)
        (card_filter_proj_mem_mul hm_pos hΩ hw Prod.snd)
        (card_filter_proj_mem_mul hm_pos hΩ hw (fun z => z.1 + z.2))
        hbdA hbdB hbdS hfib hk_ge hQM
    have hkak := fin_int_kakeya_bound hc A' B' G' hGsub
    have hmax_le : max (A'.card : ℝ) (max (B'.card : ℝ) ((G'.image (fun p => p.1 + p.2)).card : ℝ)) ≤
        80 * M / Q := max_le hA'le (max_le hB'le hS'le)
    have hrpow_le : (max (A'.card : ℝ) (max (B'.card : ℝ) ((G'.image (fun p => p.1 + p.2)).card : ℝ))) ^ c ≤
        (80 * M / Q) ^ c :=
      Real.rpow_le_rpow (le_max_of_le_left (Nat.cast_nonneg _)) hmax_le hc0
    have hcomb : (9 / 10 : ℝ) * (E_N.card : ℝ) / Q ^ 2 ≤ (80 * M / Q) ^ c :=
      le_trans hD'ge (le_trans hkak hrpow_le)
    have hlhs : C1 * (((N + 1 : ℕ) : ℝ) ^ Ω.card)⁻¹ * Real.exp ((N : ℝ) * (2 * HD - HXY)) ≤
        (9 / 10 : ℝ) * (E_N.card : ℝ) / Q ^ 2 := by
      have hE_ge : (((N + 1 : ℕ) : ℝ) ^ Ω.card)⁻¹ * Real.exp ((N : ℝ) * HXY) ≤ (E_N.card : ℝ) := by
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ Ω.card)]
        exact hE_low
      have hQ2_le : Q ^ 2 ≤ (40 * (q : ℝ) * R) ^ 2 := sq_le_sq' (by linarith) (le_of_lt hQ_up)
      have h1 : (9 / 10 : ℝ) * ((((N + 1 : ℕ) : ℝ) ^ Ω.card)⁻¹ * Real.exp ((N : ℝ) * HXY)) /
          (40 * (q : ℝ) * R) ^ 2 ≤ (9 / 10 : ℝ) * (E_N.card : ℝ) / Q ^ 2 := by
        refine le_trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hQpos) hQ2_le) ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_ge (by norm_num)) (sq_nonneg Q)
      refine le_trans (le_of_eq ?_) h1
      have hR2 : R ^ 2 = Real.exp ((N : ℝ) * (2 * Δ)) := by
        simp only [R, sq, ← Real.exp_add]; congr 1; ring
      have hexp_div : Real.exp ((N : ℝ) * HXY) / Real.exp ((N : ℝ) * (2 * Δ)) =
          Real.exp ((N : ℝ) * (2 * HD - HXY)) := by
        rw [← Real.exp_sub]; congr 1; simp only [Δ]; ring
      calc C1 * (((N + 1 : ℕ) : ℝ) ^ Ω.card)⁻¹ * Real.exp ((N : ℝ) * (2 * HD - HXY))
          = (9 / (16000 * (q : ℝ) ^ 2)) * (((N + 1 : ℕ) : ℝ) ^ Ω.card)⁻¹ *
            (Real.exp ((N : ℝ) * HXY) / R ^ 2) := by rw [hR2, hexp_div]
        _ = (9 / 10 : ℝ) * ((((N + 1 : ℕ) : ℝ) ^ Ω.card)⁻¹ * Real.exp ((N : ℝ) * HXY)) /
            (40 * (q : ℝ) * R) ^ 2 := by
            have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
            have hRne : R ≠ 0 := ne_of_gt hRpos
            field_simp [hqne, hRne]; ring
    have hrhs : (80 * M / Q) ^ c ≤ (2 : ℝ) ^ c * Real.exp ((N : ℝ) * (c * (Hmax + HD - HXY))) := by
      have hfrac : 80 * M / Q ≤ 2 * Real.exp ((N : ℝ) * (Hmax + HD - HXY)) := by
        have h1 : 80 * M / Q ≤ 80 * Real.exp ((N : ℝ) * Hmax) / (40 * R) := by
          refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hk_ge) ?_
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_up (by norm_num)) (by positivity)
        refine le_trans h1 (le_of_eq ?_)
        have hexp_sub : Real.exp ((N : ℝ) * Hmax) / R = Real.exp ((N : ℝ) * (Hmax + HD - HXY)) := by
          simp only [R, ← Real.exp_sub]; congr 1; simp only [Δ]; ring
        rw [show 80 * Real.exp ((N : ℝ) * Hmax) / (40 * R) = 2 * (Real.exp ((N : ℝ) * Hmax) / R) by
          field_simp [ne_of_gt hRpos]; ring, hexp_sub]
      have hpow := Real.rpow_le_rpow (by positivity) hfrac hc0
      refine le_trans hpow (le_of_eq ?_)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt (Real.exp_pos _)), ← Real.exp_mul]
      congr 2; ring
    have hineq : C1 * (((N + 1 : ℕ) : ℝ) ^ Ω.card)⁻¹ * Real.exp ((N : ℝ) * (2 * HD - HXY)) ≤
        (2 : ℝ) ^ c * Real.exp ((N : ℝ) * (c * (Hmax + HD - HXY))) :=
      le_trans hlhs (le_trans hcomb hrhs)
    have hlog := Real.log_le_log (by positivity) hineq
    have hlog_lhs : Real.log (C1 * (((N + 1 : ℕ) : ℝ) ^ Ω.card)⁻¹ * Real.exp ((N : ℝ) * (2 * HD - HXY))) =
        Real.log C1 - (Ω.card : ℝ) * Real.log ((N : ℝ) + 1) + (N : ℝ) * (2 * HD - HXY) := by
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
        Real.log_mul (ne_of_gt hC1_pos) (inv_ne_zero (by positivity)),
        Real.log_inv, Real.log_pow, Real.log_exp]
      push_cast; ring
    have hlog_rhs : Real.log ((2 : ℝ) ^ c * Real.exp ((N : ℝ) * (c * (Hmax + HD - HXY)))) =
        c * Real.log 2 + (N : ℝ) * (c * (Hmax + HD - HXY)) := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) c)) (ne_of_gt (Real.exp_pos _)),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_exp]
    rw [hlog_lhs, hlog_rhs] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hNpos)
    have hsimp_l : (Real.log C1 - (Ω.card : ℝ) * Real.log ((N : ℝ) + 1) + (N : ℝ) * (2 * HD - HXY)) / (N : ℝ) =
        (Real.log C1 - (Ω.card : ℝ) * Real.log ((N : ℝ) + 1)) / (N : ℝ) + (2 * HD - HXY) := by
      field_simp [ne_of_gt hNpos]
    have hsimp_r : (c * Real.log 2 + (N : ℝ) * (c * (Hmax + HD - HXY))) / (N : ℝ) =
        (c * Real.log 2) / (N : ℝ) + c * (Hmax + HD - HXY) := by
      field_simp [ne_of_gt hNpos]
    rw [hsimp_l, hsimp_r] at hdiv
    exact hdiv
  have hN_top : Tendsto (fun m : ℕ => ((m * D : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) * (D : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hDpos
    exact h1.congr fun m => by push_cast; rfl
  have hlim_l : Tendsto (fun m : ℕ =>
      (Real.log C1 - (Ω.card : ℝ) * Real.log (((m * D : ℕ) : ℝ) + 1)) / ((m * D : ℕ) : ℝ) +
        (2 * HD - HXY)) atTop (𝓝 (2 * HD - HXY)) := by
    have h1 : Tendsto (fun m : ℕ => Real.log C1 / ((m * D : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN_top
    have h2 : Tendsto (fun m : ℕ => (Ω.card : ℝ) * (Real.log (((m * D : ℕ) : ℝ) + 1) / ((m * D : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_log_add_one_div_atTop.comp hN_top).const_mul (Ω.card : ℝ)
    have h3 := (h1.sub h2).add (tendsto_const_nhds (x := 2 * HD - HXY))
    simp only [sub_zero, zero_add] at h3
    exact h3.congr fun m => by ring
  have hlim_r : Tendsto (fun m : ℕ =>
      (c * Real.log 2) / ((m * D : ℕ) : ℝ) + c * (Hmax + HD - HXY))
      atTop (𝓝 (c * (Hmax + HD - HXY))) := by
    have h1 : Tendsto (fun m : ℕ => (c * Real.log 2) / ((m * D : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN_top
    simpa using h1.add (tendsto_const_nhds (x := c * (Hmax + HD - HXY)))
  exact le_of_tendsto_of_tendsto hlim_l hlim_r hstep

private lemma tendsto_sum {ι α : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → α → ℝ} {a : ι → ℝ} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem entropy_ineq_real {c : ℝ}
    (hc : ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
      E ⊆ A ×ˢ B →
      ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
        (max (A.card : ℝ) (max (B.card : ℝ) ((E.image (fun p => p.1 + p.2)).card : ℝ))) ^ c)
    (Ω : Finset (ℤ × ℤ)) (hΩ : Ω.Nonempty) (p : ℤ × ℤ → ℝ)
    (hp_pos : ∀ z ∈ Ω, 0 < p z) (hp_sum : ∑ z ∈ Ω, p z = 1) :
    let ΩX := Ω.image Prod.fst
    let ΩY := Ω.image Prod.snd
    let ΩS := Ω.image (fun z => z.1 + z.2)
    let ΩD := Ω.image (fun z => z.1 - z.2)
    let pX (x : ℤ) := ∑ z ∈ Ω with z.1 = x, p z
    let pY (y : ℤ) := ∑ z ∈ Ω with z.2 = y, p z
    let pS (s : ℤ) := ∑ z ∈ Ω with z.1 + z.2 = s, p z
    let pD (d : ℤ) := ∑ z ∈ Ω with z.1 - z.2 = d, p z
    let HXY := shannonH Ω p
    let HX := shannonH ΩX pX
    let HY := shannonH ΩY pY
    let HS := shannonH ΩS pS
    let HD := shannonH ΩD pD
    let Hmax := max HX (max HY HS)
    0 < Hmax + HD - HXY →
    2 * HD - HXY ≤ c * (Hmax + HD - HXY) := by
  intro ΩX ΩY ΩS ΩD pX pY pS pD HXY HX HY HS HD Hmax hηpos
  let w (n : ℕ) (z : ℤ × ℤ) : ℕ := Nat.floor ((n : ℝ) * p z) + 1
  let Dn (n : ℕ) : ℕ := ∑ z ∈ Ω, w n z
  let pn (n : ℕ) (z : ℤ × ℤ) : ℝ := (w n z : ℝ) / (Dn n : ℝ)
  have hw_pos : ∀ n, ∀ z ∈ Ω, 0 < w n z := fun _ _ _ => Nat.succ_pos _
  have hw_lim_any : ∀ u ∈ Ω, Tendsto (fun n : ℕ => (w n u : ℝ) / (n : ℝ)) atTop (𝓝 (p u)) := by
    intro u hu
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hup : Tendsto (fun n : ℕ => p u + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (p u)) := by
      simpa [add_zero] using (tendsto_const_nhds (x := p u)).add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := p u)) hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfl : (n : ℝ) * p u < (w n u : ℝ) := by
        simp only [w, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      rw [le_div_iff₀ hn_pos]; linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfl : (w n u : ℝ) ≤ (n : ℝ) * p u + 1 := by
        simp only [w, Nat.cast_add, Nat.cast_one]
        have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (le_of_lt (hp_pos u hu)))
        linarith
      rw [div_le_iff₀ hn_pos]
      calc (w n u : ℝ) ≤ (n : ℝ) * p u + 1 := hfl
        _ = (p u + 1 / (n : ℝ)) * (n : ℝ) := by field_simp [ne_of_gt hn_pos]
  have hD_lim : Tendsto (fun n : ℕ => (Dn n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hsum_lim : Tendsto (fun n : ℕ => ∑ u ∈ Ω, (w n u : ℝ) / (n : ℝ)) atTop (𝓝 (∑ u ∈ Ω, p u)) :=
      tendsto_sum fun u hu => hw_lim_any u hu
    rw [hp_sum] at hsum_lim
    exact hsum_lim.congr fun n => by simp only [Dn, Nat.cast_sum, Finset.sum_div]
  have hlim_p : ∀ z ∈ Ω, Tendsto (fun n : ℕ => pn n z) atTop (𝓝 (p z)) := by
    intro z hz
    have hdiv := (hw_lim_any z hz).div hD_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply, pn]
    field_simp [hn_ne]
  have hcont_ent : ∀ {f : ℕ → ℝ} {a : ℝ}, 0 < a → Tendsto f atTop (𝓝 a) →
      Tendsto (fun n => entTerm (f n)) atTop (𝓝 (entTerm a)) := by
    intro f a ha hf
    have hneg : Tendsto (fun n => -(f n * Real.log (f n))) atTop (𝓝 (-(a * Real.log a))) :=
      (Real.continuous_mul_log.continuousAt.tendsto.comp hf).neg
    rw [entTerm_eq_neg_mul_log (le_of_lt ha)]
    refine hneg.congr' ?_
    filter_upwards [hf.eventually (Ioi_mem_nhds ha)] with n hn
    exact (entTerm_eq_neg_mul_log (le_of_lt hn)).symm
  have hlim_HXY : Tendsto (fun n => shannonH Ω (pn n)) atTop (𝓝 HXY) :=
    tendsto_sum fun z hz => hcont_ent (hp_pos z hz) (hlim_p z hz)
  have hlim_marg : ∀ (φ : ℤ × ℤ → ℤ),
      Tendsto (fun n => shannonH (Ω.image φ) (fun x => ∑ z ∈ Ω with φ z = x, pn n z))
        atTop (𝓝 (shannonH (Ω.image φ) (fun x => ∑ z ∈ Ω with φ z = x, p z))) := by
    intro φ
    refine tendsto_sum fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨z0, hz0, rfl⟩
    have hxpos : 0 < ∑ z ∈ Ω with φ z = φ z0, p z :=
      lt_of_lt_of_le (hp_pos z0 hz0)
        (Finset.single_le_sum (fun u hu => le_of_lt (hp_pos u (Finset.mem_filter.mp hu).1))
          (Finset.mem_filter.mpr ⟨hz0, rfl⟩))
    exact hcont_ent hxpos (tendsto_sum fun z hz => hlim_p z (Finset.mem_filter.mp hz).1)
  have hlim_HX := hlim_marg Prod.fst
  have hlim_HY := hlim_marg Prod.snd
  have hlim_HS := hlim_marg (fun z => z.1 + z.2)
  have hlim_HD := hlim_marg (fun z => z.1 - z.2)
  have hlim_Hmax : Tendsto (fun n =>
      max (shannonH ΩX (fun x => ∑ z ∈ Ω with z.1 = x, pn n z))
        (max (shannonH ΩY (fun y => ∑ z ∈ Ω with z.2 = y, pn n z))
          (shannonH ΩS (fun s => ∑ z ∈ Ω with z.1 + z.2 = s, pn n z))))
      atTop (𝓝 Hmax) :=
    hlim_HX.max (hlim_HY.max hlim_HS)
  have hlim_den : Tendsto (fun n =>
      max (shannonH ΩX (fun x => ∑ z ∈ Ω with z.1 = x, pn n z))
        (max (shannonH ΩY (fun y => ∑ z ∈ Ω with z.2 = y, pn n z))
          (shannonH ΩS (fun s => ∑ z ∈ Ω with z.1 + z.2 = s, pn n z))) +
      shannonH ΩD (fun d => ∑ z ∈ Ω with z.1 - z.2 = d, pn n z) -
      shannonH Ω (pn n)) atTop (𝓝 (Hmax + HD - HXY)) :=
    (hlim_Hmax.add hlim_HD).sub hlim_HXY
  have hlim_num : Tendsto (fun n =>
      2 * shannonH ΩD (fun d => ∑ z ∈ Ω with z.1 - z.2 = d, pn n z) - shannonH Ω (pn n))
      atTop (𝓝 (2 * HD - HXY)) :=
    (hlim_HD.const_mul 2).sub hlim_HXY
  have hev : ∀ᶠ n : ℕ in atTop,
      2 * shannonH ΩD (fun d => ∑ z ∈ Ω with z.1 - z.2 = d, pn n z) - shannonH Ω (pn n) ≤
        c * (max (shannonH ΩX (fun x => ∑ z ∈ Ω with z.1 = x, pn n z))
              (max (shannonH ΩY (fun y => ∑ z ∈ Ω with z.2 = y, pn n z))
                (shannonH ΩS (fun s => ∑ z ∈ Ω with z.1 + z.2 = s, pn n z))) +
            shannonH ΩD (fun d => ∑ z ∈ Ω with z.1 - z.2 = d, pn n z) - shannonH Ω (pn n)) := by
    filter_upwards [hlim_den.eventually (Ioi_mem_nhds hηpos)] with n hn
    exact entropy_ineq_rational hc Ω hΩ (w n) (hw_pos n) hn
  exact le_of_tendsto_of_tendsto hlim_num (hlim_den.const_mul c) hev

end C3bLower
