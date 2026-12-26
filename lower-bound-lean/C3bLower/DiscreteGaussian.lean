module

public import C3bLower.TypeClass
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

namespace C3bLower

open Filter Topology

@[expose] def dIdx (b : Bool) (L : ℕ) : Finset ℤ :=
  if b then Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) else Finset.Icc (-(L : ℤ)) (L : ℤ)

@[expose] noncomputable def shift (b : Bool) (k : ℤ) : ℝ :=
  if b then (k : ℝ) + 1 / 2 else (k : ℝ)

@[expose] noncomputable def Z_gauss (b : Bool) (β : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ dIdx b L, Real.exp (-β * (shift b k) ^ 2)

@[expose] noncomputable def M2_gauss (b : Bool) (β : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ dIdx b L, (shift b k) ^ 2 * Real.exp (-β * (shift b k) ^ 2)

@[expose] noncomputable def H_gauss (b : Bool) (β : ℝ) (L : ℕ) : ℝ :=
  shannonH (dIdx b L) (fun k => Real.exp (-β * (shift b k) ^ 2) / Z_gauss b β L)

lemma dIdx_nonempty (b : Bool) {L : ℕ} (hL : 1 ≤ L) : (dIdx b L).Nonempty := by
  cases b
  · exact ⟨0, by simp [dIdx]⟩
  · exact ⟨0, by simp only [dIdx, ↓reduceIte, Finset.mem_Icc]; omega⟩

lemma Z_gauss_pos (b : Bool) (β : ℝ) {L : ℕ} (hL : 1 ≤ L) : 0 < Z_gauss b β L :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (dIdx_nonempty b hL)

lemma sum_even_dIdx_false (L : ℕ) {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t) :
    ∑ k ∈ dIdx false L, f (shift false k) =
      f 0 + 2 * ∑ j ∈ Finset.range L, f ((j : ℝ) + 1) := by
  simp only [dIdx, shift, Bool.false_eq_true, ↓reduceIte]
  have hsplit : Finset.Icc (-(L : ℤ)) (L : ℤ) =
      insert (0 : ℤ) ((Finset.Icc (1 : ℤ) (L : ℤ)) ∪ (Finset.Icc (-(L : ℤ)) (-1 : ℤ))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hnot0 : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (L : ℤ) ∪ Finset.Icc (-(L : ℤ)) (-1 : ℤ) := by simp
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) (L : ℤ)) (Finset.Icc (-(L : ℤ)) (-1 : ℤ)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_insert hnot0, Finset.sum_union hdisj]
  have hneg_eq : ∑ k ∈ Finset.Icc (-(L : ℤ)) (-1 : ℤ), f (k : ℝ) =
      ∑ k ∈ Finset.Icc (1 : ℤ) (L : ℤ), f (k : ℝ) := by
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ _ k₂ _ h; omega
    · intro k hk; refine ⟨-k, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k _; rw [Int.cast_neg, heven]
  have hpos_eq : ∑ k ∈ Finset.Icc (1 : ℤ) (L : ℤ), f (k : ℝ) =
      ∑ j ∈ Finset.range L, f ((j : ℝ) + 1) := by
    refine Finset.sum_bij (fun k _ => (k - 1).toNat) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨(j : ℤ) + 1, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      congr 1
      have : (((k - 1).toNat : ℤ) : ℝ) + 1 = (k : ℝ) := by
        have h1 : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        rw [h1]; push_cast; ring
      simpa using this.symm
  rw [hneg_eq, hpos_eq, Int.cast_zero]; ring

lemma sum_even_dIdx_true (L : ℕ) {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t) :
    ∑ k ∈ dIdx true L, f (shift true k) =
      2 * ∑ j ∈ Finset.range L, f ((j : ℝ) + 1 / 2) := by
  simp only [dIdx, shift, ↓reduceIte]
  have hsplit : Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) =
      Finset.Icc (0 : ℤ) ((L : ℤ) - 1) ∪ Finset.Icc (-(L : ℤ)) (-1 : ℤ) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (0 : ℤ) ((L : ℤ) - 1)) (Finset.Icc (-(L : ℤ)) (-1 : ℤ)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hneg_eq : ∑ k ∈ Finset.Icc (-(L : ℤ)) (-1 : ℤ), f ((k : ℝ) + 1 / 2) =
      ∑ k ∈ Finset.Icc (0 : ℤ) ((L : ℤ) - 1), f ((k : ℝ) + 1 / 2) := by
    refine Finset.sum_bij (fun k _ => -1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ _ k₂ _ h; omega
    · intro k hk; refine ⟨-1 - k, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k _
      have harg : ((-1 - k : ℤ) : ℝ) + 1 / 2 = -((k : ℝ) + 1 / 2) := by push_cast; ring
      rw [harg, heven]
  have hpos_eq : ∑ k ∈ Finset.Icc (0 : ℤ) ((L : ℤ) - 1), f ((k : ℝ) + 1 / 2) =
      ∑ j ∈ Finset.range L, f ((j : ℝ) + 1 / 2) := by
    refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨(j : ℤ), ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      congr 1
      have h1 : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.1]
      linarith
  rw [hneg_eq, hpos_eq]; ring

lemma sum_shift_eq_zero (b : Bool) (L : ℕ) {w : ℝ → ℝ} (heven : ∀ t, w (-t) = w t) :
    ∑ k ∈ dIdx b L, shift b k * w (shift b k) = 0 := by
  cases b
  · simp only [dIdx, shift, Bool.false_eq_true, ↓reduceIte]
    have hneg : ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (k : ℝ) * w (k : ℝ) =
        -(∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (k : ℝ) * w (k : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; refine ⟨-k, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k _; rw [Int.cast_neg, heven]; ring
    linarith
  · simp only [dIdx, shift, ↓reduceIte]
    have hneg : ∑ k ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), ((k : ℝ) + 1 / 2) * w ((k : ℝ) + 1 / 2) =
        -(∑ k ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), ((k : ℝ) + 1 / 2) * w ((k : ℝ) + 1 / 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ => -1 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; refine ⟨-1 - k, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k _
        have harg : ((-1 - k : ℤ) : ℝ) + 1 / 2 = -((k : ℝ) + 1 / 2) := by push_cast; ring
        rw [harg, heven]; ring
    linarith

lemma H_gauss_eq (b : Bool) (β : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    H_gauss b β L = Real.log (Z_gauss b β L) + β * M2_gauss b β L / Z_gauss b β L := by
  have hZpos : 0 < Z_gauss b β L := Z_gauss_pos b β hL
  simp only [H_gauss, shannonH]
  have hterm : ∀ k ∈ dIdx b L,
      entTerm (Real.exp (-β * (shift b k) ^ 2) / Z_gauss b β L) =
        (Real.exp (-β * (shift b k) ^ 2) / Z_gauss b β L) * Real.log (Z_gauss b β L) +
        β * ((shift b k) ^ 2 * Real.exp (-β * (shift b k) ^ 2)) / Z_gauss b β L := by
    intro k _
    have hp : 0 < Real.exp (-β * (shift b k) ^ 2) / Z_gauss b β L := div_pos (Real.exp_pos _) hZpos
    rw [entTerm_of_pos hp, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZpos), Real.log_exp]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.mul_sum]
  change (Z_gauss b β L / Z_gauss b β L) * Real.log (Z_gauss b β L) +
      β * M2_gauss b β L / Z_gauss b β L = _
  rw [div_self (ne_of_gt hZpos), one_mul]

private lemma Z_gauss_false_eq (β : ℝ) (L : ℕ) :
    Z_gauss false β L = 1 + 2 * ∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + 1) ^ 2) := by
  have h := sum_even_dIdx_false L (f := fun t => Real.exp (-β * t ^ 2)) (fun t => by ring_nf)
  simpa [Z_gauss] using h

private lemma Z_gauss_true_eq (β : ℝ) (L : ℕ) :
    Z_gauss true β L = 2 * ∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + 1 / 2) ^ 2) := by
  have h := sum_even_dIdx_true L (f := fun t => Real.exp (-β * t ^ 2)) (fun t => by ring_nf)
  simpa [Z_gauss] using h

private lemma Z_gauss_antitone_beta (b : Bool) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (L : ℕ) :
    Z_gauss b β₂ L ≤ Z_gauss b β₁ L := by
  refine Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (shift b k)]

lemma abs_Z_true_sub_false {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) :
    |Z_gauss true β L - Z_gauss false β L| ≤ 1 := by
  rw [Z_gauss_true_eq, Z_gauss_false_eq]
  have hlow : ∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + 1) ^ 2) ≤
      ∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + 1 / 2) ^ 2) := by
    refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hsq : ((j : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hup : ∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + 1 / 2) ^ 2) ≤
      1 + ∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + 1) ^ 2) := by
    have h1 : ∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + 1 / 2) ^ 2) ≤
        ∑ j ∈ Finset.range L, Real.exp (-β * (j : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hsq : (j : ℝ) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 := by nlinarith
      nlinarith
    refine le_trans h1 ?_
    cases L with
    | zero => simp
    | succ L' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have h0 : Real.exp (-β * ((0 : ℕ) : ℝ) ^ 2) = 1 := by simp
      have hnonneg : 0 ≤ Real.exp (-β * ((L' : ℝ) + 1) ^ 2) := le_of_lt (Real.exp_pos _)
      have hcast : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := fun j => by push_cast; rfl
      simp_rw [hcast]
      linarith
  rw [abs_le]; constructor <;> linarith

lemma tendsto_Z_gauss_atTop (b : Bool) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1)) atTop atTop := by
  have hlow : ∀ n : ℕ,
      2 * min ((Nat.floor (1 / Real.sqrt (κ / ((n : ℝ) + 1))) : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) *
        Real.exp (-1) ≤
        Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1) := by
    intro n
    let β : ℝ := κ / ((n : ℝ) + 1)
    have hβ : 0 < β := div_pos hκ (by positivity)
    let m : ℕ := min (Nat.floor (1 / Real.sqrt β)) (n + 1)
    have hm_le : m ≤ n + 1 := min_le_right _ _
    have hm_fl : (m : ℝ) ≤ 1 / Real.sqrt β := by
      have h1 : m ≤ Nat.floor (1 / Real.sqrt β) := min_le_left _ _
      have h2 : (m : ℝ) ≤ (Nat.floor (1 / Real.sqrt β) : ℝ) := by exact_mod_cast h1
      exact le_trans h2 (Nat.floor_le (by positivity))
    have hmin_le : min ((Nat.floor (1 / Real.sqrt β) : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      rcases le_total (Nat.floor (1 / Real.sqrt β)) (n + 1) with h | h
      · rw [show m = Nat.floor (1 / Real.sqrt β) from min_eq_left h]; exact min_le_left _ _
      · rw [show m = n + 1 from min_eq_right h]; exact min_le_right _ _
    have hmul_m :
        2 * min ((Nat.floor (1 / Real.sqrt β) : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) * Real.exp (-1) ≤
          2 * (m : ℝ) * Real.exp (-1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin_le (by norm_num : (0 : ℝ) ≤ 2))
        (le_of_lt (Real.exp_pos (-1)))
    have hterm_ge : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        (m : ℝ) * Real.exp (-1) ≤ ∑ j ∈ Finset.range (n + 1), Real.exp (-β * ((j : ℝ) + c) ^ 2) := by
      intro c hc0 hc1
      have hsub : Finset.range m ⊆ Finset.range (n + 1) := Finset.range_mono hm_le
      calc (m : ℝ) * Real.exp (-1)
          = ∑ _j ∈ Finset.range m, Real.exp (-1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range m, Real.exp (-β * ((j : ℝ) + c) ^ 2) := by
            refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
            have hj1 : (j : ℝ) + c ≤ (m : ℝ) := by
              have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
              have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
              linarith
            have hle_inv : (j : ℝ) + c ≤ 1 / Real.sqrt β := le_trans hj1 hm_fl
            have hsq : ((j : ℝ) + c) ^ 2 ≤ (1 / Real.sqrt β) ^ 2 :=
              sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) j]) hle_inv
            rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hβ)] at hsq
            have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hβ)
            rw [mul_one_div_cancel (ne_of_gt hβ)] at hmul
            linarith
        _ ≤ ∑ j ∈ Finset.range (n + 1), Real.exp (-β * ((j : ℝ) + c) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (Real.exp_pos _)
    cases b
    · rw [Z_gauss_false_eq]
      have h1 := hterm_ge 1 (by norm_num) le_rfl
      have h2 : 2 * (m : ℝ) * Real.exp (-1) ≤
          1 + 2 * ∑ j ∈ Finset.range (n + 1), Real.exp (-β * ((j : ℝ) + 1) ^ 2) := by linarith
      exact le_trans hmul_m h2
    · rw [Z_gauss_true_eq]
      have h1 := hterm_ge (1 / 2) (by norm_num) (by norm_num)
      have h2 : 2 * (m : ℝ) * Real.exp (-1) ≤
          2 * ∑ j ∈ Finset.range (n + 1), Real.exp (-β * ((j : ℝ) + 1 / 2) ^ 2) := by linarith
      exact le_trans hmul_m h2
  have htop_fl : Tendsto (fun n : ℕ => (Nat.floor (1 / Real.sqrt (κ / ((n : ℝ) + 1))) : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B => ?_
    have hsqrt_top : Tendsto (fun n : ℕ => 1 / Real.sqrt (κ / ((n : ℝ) + 1))) atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun C => ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (κ * (max C 1) ^ 2))] with n hn
      have hC1 : 1 ≤ max C 1 := le_max_right C 1
      have hCpos : 0 < max C 1 := by linarith
      have hn1 : κ * (max C 1) ^ 2 ≤ (n : ℝ) + 1 := by
        have h1 : κ * (max C 1) ^ 2 ≤ (Nat.ceil (κ * (max C 1) ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (κ * (max C 1) ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hdiv : κ / ((n : ℝ) + 1) ≤ (1 / max C 1) ^ 2 := by
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hCpos)]
        linarith
      have hsq : Real.sqrt (κ / ((n : ℝ) + 1)) ≤ 1 / max C 1 := by
        have := Real.sqrt_le_sqrt hdiv
        rwa [Real.sqrt_sq (by positivity)] at this
      have hinv : max C 1 ≤ 1 / Real.sqrt (κ / ((n : ℝ) + 1)) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (div_pos hκ (by positivity)))]
        have := mul_le_mul_of_nonneg_left hsq (le_of_lt hCpos)
        rwa [mul_one_div_cancel (ne_of_gt hCpos)] at this
      exact le_trans (le_max_left C 1) hinv
    filter_upwards [hsqrt_top.eventually (eventually_ge_atTop (B + 1))] with n hn
    have hlt := Nat.lt_floor_add_one (1 / Real.sqrt (κ / ((n : ℝ) + 1)))
    linarith
  have htop_min : Tendsto (fun n : ℕ =>
      min ((Nat.floor (1 / Real.sqrt (κ / ((n : ℝ) + 1))) : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ))
      atTop atTop := by
    have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).congr
        fun n => by push_cast; rfl
    refine Filter.tendsto_atTop.mpr fun B => ?_
    filter_upwards [htop_fl.eventually (eventually_ge_atTop B), hnat.eventually (eventually_ge_atTop B)] with n h1 h2
    exact le_min h1 h2
  have htop_prod : Tendsto (fun n : ℕ =>
      2 * min ((Nat.floor (1 / Real.sqrt (κ / ((n : ℝ) + 1))) : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) *
        Real.exp (-1)) atTop atTop := by
    have h1 := (htop_min.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const (Real.exp_pos (-1))
    exact h1.congr fun n => by ring
  exact tendsto_atTop_mono hlow htop_prod

lemma tendsto_Z_true_div_false {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ =>
        Z_gauss true (κ / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (κ / ((n : ℝ) + 1)) (n + 1))
      atTop (𝓝 1) := by
  have hZtop := tendsto_Z_gauss_atTop false hκ
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / Z_gauss false (κ / ((n : ℝ) + 1)) (n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hZtop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hinv)
  filter_upwards with n
  have hZpos := Z_gauss_pos false (κ / ((n : ℝ) + 1)) (Nat.succ_pos n)
  have hdiff := abs_Z_true_sub_false (by positivity : 0 ≤ κ / ((n : ℝ) + 1)) (n + 1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hrewrite : Z_gauss true (κ / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (κ / ((n : ℝ) + 1)) (n + 1) - 1 =
      (Z_gauss true (κ / ((n : ℝ) + 1)) (n + 1) - Z_gauss false (κ / ((n : ℝ) + 1)) (n + 1)) /
        Z_gauss false (κ / ((n : ℝ) + 1)) (n + 1) := by
    field_simp [ne_of_gt hZpos]
  rw [hrewrite, abs_div, abs_of_pos hZpos]
  exact div_le_div_of_nonneg_right hdiff (le_of_lt hZpos)

private lemma Z_gauss_tail_le {β : ℝ} (hβ : 0 < β) {L M : ℕ} (hLM : L ≤ M) (hL : 1 ≤ L) :
    0 ≤ Z_gauss false β M - Z_gauss false β L ∧
    Z_gauss false β M - Z_gauss false β L ≤
      2 * Real.exp (-β * (L : ℝ) ^ 2) / (1 - Real.exp (-β * (L : ℝ))) := by
  rw [Z_gauss_false_eq, Z_gauss_false_eq]
  have hsplit : Finset.range M = Finset.range L ∪ Finset.Ico L M := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range L) (Finset.Ico L M) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
  have hdiff : (1 + 2 * ∑ j ∈ Finset.range M, Real.exp (-β * ((j : ℝ) + 1) ^ 2)) -
      (1 + 2 * ∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + 1) ^ 2)) =
      2 * ∑ j ∈ Finset.Ico L M, Real.exp (-β * ((j : ℝ) + 1) ^ 2) := by
    rw [hsplit, Finset.sum_union hdisj]; ring
  rw [hdiff]
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  · let r : ℝ := Real.exp (-β * (L : ℝ))
    have hβL_pos : 0 < β * (L : ℝ) := mul_pos hβ (Nat.cast_pos.mpr hL)
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr_pos : 0 < r := Real.exp_pos _
    have h1mr : 0 < 1 - r := by linarith
    have hgeom : ∀ m : ℕ, (1 - r) * ∑ j ∈ Finset.Ico L (L + m), r ^ j = r ^ L - r ^ (L + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show L + (m + 1) = (L + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
          mul_add, ih, pow_succ]
        ring
    have hsum_r : ∑ j ∈ Finset.Ico L M, r ^ j ≤ r ^ L / (1 - r) := by
      have hg := hgeom (M - L)
      rw [Nat.add_sub_cancel' hLM] at hg
      have hle : (1 - r) * ∑ j ∈ Finset.Ico L M, r ^ j ≤ r ^ L := by
        linarith [pow_nonneg (le_of_lt hr_pos) M]
      exact (le_div_iff₀ h1mr).mpr (by linarith)
    have hterm_le : ∑ j ∈ Finset.Ico L M, Real.exp (-β * ((j : ℝ) + 1) ^ 2) ≤
        ∑ j ∈ Finset.Ico L M, r ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjL : (L : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      have hrj : r ^ j = Real.exp (-β * (L : ℝ) * (j : ℝ)) := by
        simp only [r, ← Real.exp_nat_mul]; congr 1; ring
      rw [hrj]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (L : ℝ) * (j : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith
    have hrL : r ^ L = Real.exp (-β * (L : ℝ) ^ 2) := by
      simp only [r, ← Real.exp_nat_mul]; congr 1; ring
    have hbound := le_trans hterm_le hsum_r
    rw [hrL] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_div_assoc]
    exact hmul

private lemma abs_Z_mod_k_sub {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) (L : ℕ) :
    |Z_gauss false β (k * L) - (k : ℝ) * Z_gauss false ((k : ℝ) ^ 2 * β) L| ≤ 2 * (k : ℝ) + 1 := by
  rw [Z_gauss_false_eq, Z_gauss_false_eq]
  have hbij : ∑ j ∈ Finset.range (k * L), Real.exp (-β * ((j : ℝ) + 1) ^ 2) =
      ∑ m ∈ Finset.range L, ∑ r ∈ Finset.range k,
        Real.exp (-β * ((k : ℝ) * (m : ℝ) + (r : ℝ) + 1) ^ 2) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun j _ => (j / k, j % k)) ?_ ?_ ?_ ?_
    · intro j hj
      have hjk : j < k * L := Finset.mem_range.mp hj
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt j hk)⟩
      by_contra h
      push Not at h
      have h1 : k * L ≤ k * (j / k) := Nat.mul_le_mul_left k h
      have h2 : k * (j / k) + j % k = j := Nat.div_add_mod j k
      omega
    · intro j₁ _ j₂ _ heq
      have hd : j₁ / k = j₂ / k := congrArg Prod.fst heq
      have hm : j₁ % k = j₂ % k := congrArg Prod.snd heq
      rw [← Nat.div_add_mod j₁ k, ← Nat.div_add_mod j₂ k, hd, hm]
    · intro ⟨m, r⟩ hp
      have hm : m < L := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hr : r < k := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      refine ⟨k * m + r, Finset.mem_range.mpr ?_, Prod.ext ?_ ?_⟩
      · calc k * m + r < k * m + k := Nat.add_lt_add_left hr (k * m)
          _ = k * (m + 1) := by ring
          _ ≤ k * L := Nat.mul_le_mul_left k hm
      · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · intro j _
      have hdm : k * (j / k) + j % k = j := Nat.div_add_mod j k
      have hdmR : (k : ℝ) * ((j / k : ℕ) : ℝ) + ((j % k : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast hdm
      rw [hdmR]
  have hlow : (k : ℝ) * ∑ m ∈ Finset.range L, Real.exp (-((k : ℝ) ^ 2 * β) * ((m : ℝ) + 1) ^ 2) ≤
      ∑ j ∈ Finset.range (k * L), Real.exp (-β * ((j : ℝ) + 1) ^ 2) := by
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    calc (k : ℝ) * Real.exp (-((k : ℝ) ^ 2 * β) * ((m : ℝ) + 1) ^ 2)
        = ∑ _r ∈ Finset.range k, Real.exp (-((k : ℝ) ^ 2 * β) * ((m : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range k, Real.exp (-β * ((k : ℝ) * (m : ℝ) + (r : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => Real.exp_le_exp.mpr ?_
          have hrk : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hr)
          have hle : (k : ℝ) * (m : ℝ) + (r : ℝ) + 1 ≤ (k : ℝ) * ((m : ℝ) + 1) := by linarith
          have hsq : ((k : ℝ) * (m : ℝ) + (r : ℝ) + 1) ^ 2 ≤ ((k : ℝ) * ((m : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
          have : -((k : ℝ) ^ 2 * β) * ((m : ℝ) + 1) ^ 2 = -β * ((k : ℝ) * ((m : ℝ) + 1)) ^ 2 := by ring
          rw [this]; nlinarith
  have hup : ∑ j ∈ Finset.range (k * L), Real.exp (-β * ((j : ℝ) + 1) ^ 2) ≤
      (k : ℝ) * (1 + ∑ m ∈ Finset.range L, Real.exp (-((k : ℝ) ^ 2 * β) * ((m : ℝ) + 1) ^ 2)) := by
    rw [hbij]
    have hstep : ∑ m ∈ Finset.range L, ∑ r ∈ Finset.range k,
        Real.exp (-β * ((k : ℝ) * (m : ℝ) + (r : ℝ) + 1) ^ 2) ≤
        (k : ℝ) * ∑ m ∈ Finset.range L, Real.exp (-((k : ℝ) ^ 2 * β) * (m : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      calc ∑ r ∈ Finset.range k, Real.exp (-β * ((k : ℝ) * (m : ℝ) + (r : ℝ) + 1) ^ 2)
          ≤ ∑ _r ∈ Finset.range k, Real.exp (-((k : ℝ) ^ 2 * β) * (m : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun r _ => Real.exp_le_exp.mpr ?_
            have hle : (k : ℝ) * (m : ℝ) ≤ (k : ℝ) * (m : ℝ) + (r : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) r]
            have hsq : ((k : ℝ) * (m : ℝ)) ^ 2 ≤ ((k : ℝ) * (m : ℝ) + (r : ℝ) + 1) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hle 2
            have : -((k : ℝ) ^ 2 * β) * (m : ℝ) ^ 2 = -β * ((k : ℝ) * (m : ℝ)) ^ 2 := by ring
            rw [this]; nlinarith
        _ = (k : ℝ) * Real.exp (-((k : ℝ) ^ 2 * β) * (m : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans hstep (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
    cases L with
    | zero => simp
    | succ L' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have h0 : Real.exp (-((k : ℝ) ^ 2 * β) * ((0 : ℕ) : ℝ) ^ 2) = 1 := by simp
      have hnonneg : 0 ≤ Real.exp (-((k : ℝ) ^ 2 * β) * ((L' : ℝ) + 1) ^ 2) := le_of_lt (Real.exp_pos _)
      have hcast : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := fun j => by push_cast; rfl
      simp_rw [hcast]
      linarith
  rw [abs_le]; constructor <;> linarith

lemma tendsto_Z_div_mod_k {k : ℕ} (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ =>
        Z_gauss false (κ / ((n : ℝ) + 1)) (n + 1) /
          Z_gauss false (((k : ℝ) ^ 2 * κ) / ((n : ℝ) + 1)) (n + 1))
      atTop (𝓝 (k : ℝ)) := by
  have hk2κ : 0 < (k : ℝ) ^ 2 * κ := mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hk)) hκ
  have hZtop := tendsto_Z_gauss_atTop false hk2κ
  have h1mr : 0 < 1 - Real.exp (-κ) := by
    have : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let C : ℝ := 2 * (k : ℝ) + 1 + 2 / (1 - Real.exp (-κ))
  have hlim_err : Tendsto (fun n : ℕ => C / Z_gauss false (((k : ℝ) ^ 2 * κ) / ((n : ℝ) + 1)) (n + 1))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hZtop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim_err)
  filter_upwards with n
  let β : ℝ := κ / ((n : ℝ) + 1)
  have hβ : 0 < β := div_pos hκ (by positivity)
  have hZpos := Z_gauss_pos false (((k : ℝ) ^ 2 * κ) / ((n : ℝ) + 1)) (Nat.succ_pos n)
  have hk2β : (k : ℝ) ^ 2 * β = ((k : ℝ) ^ 2 * κ) / ((n : ℝ) + 1) := by simp only [β]; ring
  have hmod := abs_Z_mod_k_sub (le_of_lt hβ) hk (n + 1)
  rw [hk2β] at hmod
  have htail := Z_gauss_tail_le hβ (Nat.le_mul_of_pos_left (n + 1) hk) (Nat.succ_pos n)
  have hβL : β * ((n + 1 : ℕ) : ℝ) = κ := by
    simp only [β, Nat.cast_add, Nat.cast_one]
    exact div_mul_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)
  have hβL2 : 0 ≤ β * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hexp_le1 : Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htail_le : Z_gauss false β (k * (n + 1)) - Z_gauss false β (n + 1) ≤ 2 / (1 - Real.exp (-κ)) := by
    have h1 := htail.2
    have hneg : -β * ((n + 1 : ℕ) : ℝ) = -κ := by linarith
    rw [hneg] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mr))
  have htot : |Z_gauss false β (n + 1) - (k : ℝ) * Z_gauss false (((k : ℝ) ^ 2 * κ) / ((n : ℝ) + 1)) (n + 1)| ≤ C := by
    rw [abs_le] at hmod ⊢
    simp only [C]
    constructor <;> linarith [htail.1, htail_le]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hrew : Z_gauss false β (n + 1) / Z_gauss false (((k : ℝ) ^ 2 * κ) / ((n : ℝ) + 1)) (n + 1) - (k : ℝ) =
      (Z_gauss false β (n + 1) - (k : ℝ) * Z_gauss false (((k : ℝ) ^ 2 * κ) / ((n : ℝ) + 1)) (n + 1)) /
        Z_gauss false (((k : ℝ) ^ 2 * κ) / ((n : ℝ) + 1)) (n + 1) := by
    field_simp [ne_of_gt hZpos]
  rw [hrew, abs_div, abs_of_pos hZpos]
  exact div_le_div_of_nonneg_right htot (le_of_lt hZpos)

lemma tendsto_Z_div_sqrt3 :
    Tendsto (fun n : ℕ =>
        Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1))
      atTop (𝓝 (Real.sqrt 3)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let m : ℕ := Nat.floor (2 / ε) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hinv_m : 1 / (m : ℝ) < ε / 2 := by
    have hfl : 2 / ε < (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    rw [div_lt_div_iff₀ hmR_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul := (div_lt_iff₀ hε).mp hfl
    linarith
  let p : ℕ := Nat.floor ((m : ℝ) * Real.sqrt 3)
  let r : ℕ := p + 1
  have hsqrt3_ge1 : 1 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hp_pos : 1 ≤ p := Nat.le_floor (by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    push_cast; nlinarith)
  have hr_pos : 1 ≤ r := Nat.succ_pos p
  have hp_le : (p : ℝ) ≤ (m : ℝ) * Real.sqrt 3 := Nat.floor_le (by positivity)
  have hlt_r : (m : ℝ) * Real.sqrt 3 < (r : ℝ) := by
    simp only [r, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hp2 : (p : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 3 := by
    rw [div_le_iff₀ (sq_pos_of_pos hmR_pos)]
    have hsq : (p : ℝ) ^ 2 ≤ ((m : ℝ) * Real.sqrt 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp_le 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
    linarith
  have hr2 : 3 ≤ (r : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hmR_pos)]
    have hsq : ((m : ℝ) * Real.sqrt 3) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (le_of_lt hlt_r) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
    linarith
  let κ0 : ℝ := 1 / (m : ℝ) ^ 2
  have hκ0 : 0 < κ0 := by positivity
  have hlim_m := tendsto_Z_div_mod_k hm_pos hκ0
  have hlim_p := tendsto_Z_div_mod_k hp_pos hκ0
  have hlim_r := tendsto_Z_div_mod_k hr_pos hκ0
  have hrat_p : Tendsto (fun n : ℕ =>
      Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) /
        Z_gauss false (((p : ℝ) ^ 2 * κ0) / ((n : ℝ) + 1)) (n + 1))
      atTop (𝓝 ((p : ℝ) / (m : ℝ))) := by
    have hdiv := hlim_p.div hlim_m (ne_of_gt hmR_pos)
    refine hdiv.congr fun n => ?_
    have hm2κ0 : (m : ℝ) ^ 2 * κ0 = 1 := by simp only [κ0]; field_simp [ne_of_gt hmR_pos]
    have hZ0 : Z_gauss false (κ0 / ((n : ℝ) + 1)) (n + 1) ≠ 0 :=
      ne_of_gt (Z_gauss_pos false _ (Nat.succ_pos n))
    simp only [Pi.div_apply, hm2κ0]
    field_simp [hZ0]
  have hrat_r : Tendsto (fun n : ℕ =>
      Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) /
        Z_gauss false (((r : ℝ) ^ 2 * κ0) / ((n : ℝ) + 1)) (n + 1))
      atTop (𝓝 ((r : ℝ) / (m : ℝ))) := by
    have hdiv := hlim_r.div hlim_m (ne_of_gt hmR_pos)
    refine hdiv.congr fun n => ?_
    have hm2κ0 : (m : ℝ) ^ 2 * κ0 = 1 := by simp only [κ0]; field_simp [ne_of_gt hmR_pos]
    have hZ0 : Z_gauss false (κ0 / ((n : ℝ) + 1)) (n + 1) ≠ 0 :=
      ne_of_gt (Z_gauss_pos false _ (Nat.succ_pos n))
    simp only [Pi.div_apply, hm2κ0]
    field_simp [hZ0]
  have hev_p : ∀ᶠ n : ℕ in atTop,
      (p : ℝ) / (m : ℝ) - ε / 2 <
        Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) /
          Z_gauss false (((p : ℝ) ^ 2 * κ0) / ((n : ℝ) + 1)) (n + 1) :=
    hrat_p.eventually (Ioi_mem_nhds (by linarith))
  have hev_r : ∀ᶠ n : ℕ in atTop,
      Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) /
        Z_gauss false (((r : ℝ) ^ 2 * κ0) / ((n : ℝ) + 1)) (n + 1) <
      (r : ℝ) / (m : ℝ) + ε / 2 :=
    hrat_r.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hev_p.and hev_r)
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨hnp, hnr⟩ := hN0 n hn
  have hZ1 : 0 < Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) := Z_gauss_pos false _ (Nat.succ_pos n)
  have hZ3 : 0 < Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1) := Z_gauss_pos false _ (Nat.succ_pos n)
  have hZr : 0 < Z_gauss false (((r : ℝ) ^ 2 * κ0) / ((n : ℝ) + 1)) (n + 1) :=
    Z_gauss_pos false _ (Nat.succ_pos n)
  have hZp_ge : Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1) ≤
      Z_gauss false (((p : ℝ) ^ 2 * κ0) / ((n : ℝ) + 1)) (n + 1) := by
    refine Z_gauss_antitone_beta false ?_ (n + 1)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa only [κ0, mul_one_div] using hp2
  have hZr_le : Z_gauss false (((r : ℝ) ^ 2 * κ0) / ((n : ℝ) + 1)) (n + 1) ≤
      Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1) := by
    refine Z_gauss_antitone_beta false ?_ (n + 1)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa only [κ0, mul_one_div] using hr2
  have hlow_rat : Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) /
        Z_gauss false (((p : ℝ) ^ 2 * κ0) / ((n : ℝ) + 1)) (n + 1) ≤
      Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1) :=
    div_le_div_of_nonneg_left (le_of_lt hZ1) hZ3 hZp_ge
  have hup_rat : Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) / Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1) ≤
      Z_gauss false (1 / ((n : ℝ) + 1)) (n + 1) /
        Z_gauss false (((r : ℝ) ^ 2 * κ0) / ((n : ℝ) + 1)) (n + 1) :=
    div_le_div_of_nonneg_left (le_of_lt hZ1) hZr hZr_le
  have hpm : (p : ℝ) / (m : ℝ) ≤ Real.sqrt 3 := (div_le_iff₀ hmR_pos).mpr (by linarith)
  have hrm : Real.sqrt 3 < (r : ℝ) / (m : ℝ) := (lt_div_iff₀ hmR_pos).mpr (by linarith)
  have hgap : (r : ℝ) / (m : ℝ) - (p : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
    simp only [r, Nat.cast_add, Nat.cast_one]; ring
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma tendsto_Z_gibbs_div_two :
    Tendsto (fun n : ℕ =>
        Z_gauss false ((3 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) (2 * (n + 1) + 1) /
          Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1))
      atTop (𝓝 (2 : ℝ)) := by
  have hmod2 := tendsto_Z_div_mod_k (k := 2) (by omega) (κ := (3 / 4 : ℝ)) (by norm_num)
  have hZtop := tendsto_Z_gauss_atTop false (κ := (3 : ℝ)) (by norm_num)
  have h1mr : 0 < 1 - Real.exp (-(3 / 4 : ℝ)) := by
    have : Real.exp (-(3 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hdiff_zero : Tendsto (fun n : ℕ =>
      (Z_gauss false ((3 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) (2 * (n + 1) + 1) -
        Z_gauss false ((3 / 4 : ℝ) / ((n : ℝ) + 1)) (n + 1)) /
        Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1)) atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun n : ℕ =>
        (2 / (1 - Real.exp (-(3 / 4 : ℝ)))) / Z_gauss false (3 / ((n : ℝ) + 1)) (n + 1))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hZtop
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards with n
    have hβ_eq : (3 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) = (3 / 4 : ℝ) / ((n : ℝ) + 1) := by ring
    rw [hβ_eq]
    have hZpos := Z_gauss_pos false (3 / ((n : ℝ) + 1)) (Nat.succ_pos n)
    have htail := Z_gauss_tail_le (β := (3 / 4 : ℝ) / ((n : ℝ) + 1)) (by positivity)
      (by omega : n + 1 ≤ 2 * (n + 1) + 1) (Nat.succ_pos n)
    have hβL : (3 / 4 : ℝ) / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 3 / 4 := by
      push_cast; exact div_mul_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)
    have hexp1 : Real.exp (-((3 / 4 : ℝ) / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hneg : -((3 / 4 : ℝ) / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 =
            -((3 / 4 : ℝ) / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
        linarith)
    have htail_le : Z_gauss false ((3 / 4 : ℝ) / ((n : ℝ) + 1)) (2 * (n + 1) + 1) -
        Z_gauss false ((3 / 4 : ℝ) / ((n : ℝ) + 1)) (n + 1) ≤ 2 / (1 - Real.exp (-(3 / 4 : ℝ))) := by
      have h1 := htail.2
      have hneg : -((3 / 4 : ℝ) / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = -(3 / 4 : ℝ) := by linarith
      rw [hneg] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mr))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hZpos, abs_of_nonneg htail.1]
    exact div_le_div_of_nonneg_right htail_le (le_of_lt hZpos)
  have hsum := hmod2.add hdiff_zero
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  have h3 : ((2 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) = 3 := by norm_num
  simp only [h3]
  ring


private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos1 : 0 < 1 + u := by linarith
  have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos1 h1
  refine le_trans hinv ?_
  rw [inv_le_iff_one_le_mul₀ hpos1]
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
  nlinarith

private lemma exp_half_sq_poly_bounds {β x : ℝ} (hβ : 0 < β) (hβ4 : β ≤ 4) (hx : 0 ≤ x) :
    |(x + 1) * Real.exp (-β * (x + 1) ^ 2) - x * Real.exp (-β * x ^ 2) -
      (1 - 2 * β * x ^ 2) * Real.exp (-β * x ^ 2)| ≤
      152 * Real.sqrt β * Real.exp (-(β / 2) * x ^ 2) := by
  let u : ℝ := β * (2 * x + 1)
  have hu : 0 ≤ u := by positivity
  have hfac : Real.exp (-β * (x + 1) ^ 2) = Real.exp (-β * x ^ 2) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; simp only [u]; ring
  have hlow_e : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hup_e : Real.exp (-u) ≤ 1 - u + u ^ 2 := exp_neg_le_quad hu
  have hexp_pos : 0 < Real.exp (-β * x ^ 2) := Real.exp_pos _
  have hdiff_lo : -(3 * β * x + β) * Real.exp (-β * x ^ 2) ≤
      (x + 1) * Real.exp (-β * (x + 1) ^ 2) - x * Real.exp (-β * x ^ 2) -
      (1 - 2 * β * x ^ 2) * Real.exp (-β * x ^ 2) := by
    rw [hfac]
    have h1 : (x + 1) * (1 - u) - x - (1 - 2 * β * x ^ 2) = -(3 * β * x + β) := by simp only [u]; ring
    have h2 : (x + 1) * (1 - u) ≤ (x + 1) * Real.exp (-u) := mul_le_mul_of_nonneg_left hlow_e (by linarith)
    nlinarith
  have hdiff_hi : (x + 1) * Real.exp (-β * (x + 1) ^ 2) - x * Real.exp (-β * x ^ 2) -
      (1 - 2 * β * x ^ 2) * Real.exp (-β * x ^ 2) ≤
      (x + 1) * u ^ 2 * Real.exp (-β * x ^ 2) := by
    rw [hfac]
    have h1 : (x + 1) * (1 - u + u ^ 2) - x - (1 - 2 * β * x ^ 2) =
        -(3 * β * x + β) + (x + 1) * u ^ 2 := by simp only [u]; ring
    have h2 : (x + 1) * Real.exp (-u) ≤ (x + 1) * (1 - u + u ^ 2) :=
      mul_le_mul_of_nonneg_left hup_e (by linarith)
    have h3 : 0 ≤ (3 * β * x + β) * Real.exp (-β * x ^ 2) := by positivity
    nlinarith
  let s : ℝ := Real.sqrt β
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hβ
  have hs2 : s ^ 2 = β := Real.sq_sqrt (le_of_lt hβ)
  have hs_le2 : s ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hhalf : Real.exp (-β * x ^ 2) = Real.exp (-(β / 2) * x ^ 2) * Real.exp (-(β / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  let v : ℝ := (β / 2) * x ^ 2
  have hv : 0 ≤ v := by positivity
  have hexp_v : 1 + v + v ^ 2 / 4 ≤ Real.exp v := by
    have h1 : 1 + v / 2 ≤ Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
    have hsq : (1 + v / 2) ^ 2 ≤ (Real.exp (v / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have hexp2 : (Real.exp (v / 2)) ^ 2 = Real.exp v := by
      rw [sq, ← Real.exp_add, add_halves]
    linarith [show (1 + v / 2) ^ 2 = 1 + v + v ^ 2 / 4 by ring]
  have hmul_cancel : Real.exp v * Real.exp (-(β / 2) * x ^ 2) = 1 := by
    rw [← Real.exp_add]; simp [v]
  let y : ℝ := s * x
  have hy : 0 ≤ y := by positivity
  have hv_eq : v = y ^ 2 / 2 := by simp only [v, y]; rw [mul_pow, hs2]; ring
  have hy1 : y ≤ 2 * Real.exp v := by
    have : y ≤ 1 + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    linarith [sq_nonneg v]
  have hy2 : y ^ 2 ≤ 2 * Real.exp v := by linarith [sq_nonneg v]
  have hy3 : y ^ 3 ≤ 16 * Real.exp v := by
    have h1 : y ^ 3 ≤ 1 + y ^ 4 := by
      rcases le_or_gt y 1 with h | h
      · have h2 : y ^ 2 ≤ 1 := by nlinarith
        have h3 : y ^ 3 ≤ 1 := by nlinarith
        linarith [pow_nonneg hy 4]
      · have h3 : y ^ 3 ≤ y ^ 4 := by
          calc y ^ 3 = y ^ 3 * 1 := by ring
            _ ≤ y ^ 3 * y := mul_le_mul_of_nonneg_left (le_of_lt h) (pow_nonneg hy 3)
            _ = y ^ 4 := by ring
        linarith
    have h2 : v ^ 2 / 4 = y ^ 4 / 16 := by rw [hv_eq]; ring
    linarith
  have hpoly : 3 * β * x + β + (x + 1) * u ^ 2 ≤ 152 * s * Real.exp v := by
    have hexpand : 3 * β * x + β + (x + 1) * u ^ 2 =
        3 * s * y + s ^ 2 + 4 * s * y ^ 3 + 8 * s ^ 2 * y ^ 2 + 5 * s ^ 3 * y + s ^ 4 := by
      simp only [u, y]; rw [show β = s ^ 2 from hs2.symm]; ring
    rw [hexpand]
    have hs0 : 0 ≤ s := le_of_lt hs_pos
    have hs2_le : s ^ 2 ≤ 2 * s := by nlinarith [hs_le2, hs0]
    have hs3_le : s ^ 3 ≤ 4 * s := by nlinarith [hs_le2, hs2_le, hs0]
    have hs4_le : s ^ 4 ≤ 8 * s := by nlinarith [hs_le2, hs3_le, hs0]
    have hexp_ge1 : 1 ≤ Real.exp v := Real.one_le_exp hv
    have ht1 : 3 * s * y ≤ 6 * s * Real.exp v := by
      have := mul_le_mul_of_nonneg_left hy1 (by positivity : 0 ≤ 3 * s); linarith
    have ht2 : s ^ 2 ≤ 2 * s * Real.exp v := by
      have := mul_le_mul_of_nonneg_left hexp_ge1 (by positivity : 0 ≤ 2 * s); linarith
    have ht3 : 4 * s * y ^ 3 ≤ 64 * s * Real.exp v := by
      have := mul_le_mul_of_nonneg_left hy3 (by positivity : 0 ≤ 4 * s); linarith
    have ht4 : 8 * s ^ 2 * y ^ 2 ≤ 32 * s * Real.exp v := by
      have h1 := mul_le_mul_of_nonneg_right hs2_le (sq_nonneg y)
      have h2 := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ 16 * s)
      linarith
    have ht5 : 5 * s ^ 3 * y ≤ 40 * s * Real.exp v := by
      have h1 := mul_le_mul_of_nonneg_right hs3_le hy
      have h2 := mul_le_mul_of_nonneg_left hy1 (by positivity : 0 ≤ 20 * s)
      linarith
    have ht6 : s ^ 4 ≤ 8 * s * Real.exp v := by
      have := mul_le_mul_of_nonneg_left hexp_ge1 (by positivity : 0 ≤ 8 * s); linarith
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6]
  have hbd_both : (3 * β * x + β + (x + 1) * u ^ 2) * Real.exp (-β * x ^ 2) ≤
      152 * s * Real.exp (-(β / 2) * x ^ 2) := by
    rw [hhalf]
    have h1 := mul_le_mul_of_nonneg_right hpoly (le_of_lt (Real.exp_pos (-(β / 2) * x ^ 2)))
    have h2 : 152 * s * Real.exp v * Real.exp (-(β / 2) * x ^ 2) = 152 * s := by
      rw [mul_assoc, hmul_cancel, mul_one]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(β / 2) * x ^ 2)))
    simpa [mul_assoc] using h3
  have hnonneg1 : 0 ≤ (3 * β * x + β) * Real.exp (-β * x ^ 2) := by positivity
  have hnonneg2 : 0 ≤ (x + 1) * u ^ 2 * Real.exp (-β * x ^ 2) := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma tendsto_beta_M2_div_Z_gauss (b : Bool) {κ : ℝ} (hκ : 1 ≤ κ) :
    Tendsto (fun n : ℕ =>
        (κ / ((n : ℝ) + 1)) * M2_gauss b (κ / ((n : ℝ) + 1)) (n + 1) /
          Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hκpos : 0 < κ := by linarith
  have hZtop := tendsto_Z_gauss_atTop b hκpos
  have hZ_half_ratio : Tendsto (fun n : ℕ =>
      Z_gauss false ((κ / 4) / ((n : ℝ) + 1)) (n + 1) / Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1))
      atTop (𝓝 2) := by
    have hmod2 := tendsto_Z_div_mod_k (k := 2) (by omega) (κ := κ / 4) (by positivity)
    have h4 : ((2 : ℕ) : ℝ) ^ 2 * (κ / 4) = κ := by push_cast; ring
    rw [h4] at hmod2
    cases b
    · simpa using hmod2
    · have htf := tendsto_Z_true_div_false hκpos
      have hdiv := hmod2.div htf one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr fun n => ?_
      have hZf : Z_gauss false (κ / ((n : ℝ) + 1)) (n + 1) ≠ 0 :=
        ne_of_gt (Z_gauss_pos false _ (Nat.succ_pos n))
      simp only [Pi.div_apply]
      field_simp [hZf]
  have hsqrt_zero : Tendsto (fun n : ℕ => Real.sqrt (κ / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => κ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1
    rw [Real.sqrt_zero] at h2
    exact h2.congr fun _ => rfl
  have herr_lim : Tendsto (fun n : ℕ =>
      (3 + 2 * ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1))) / Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1) +
      152 * Real.sqrt (κ / ((n : ℝ) + 1)) *
        (Z_gauss false ((κ / 4) / ((n : ℝ) + 1)) (n + 1) / Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1)))
      atTop (𝓝 0) := by
    have htail : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hlin : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have ha : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
        (h1.comp hlin).congr fun n => by simp [Function.comp_apply, pow_one]
      have hb : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
      simpa using (ha.add hb).congr fun n => by ring
    have hnum : Tendsto (fun n : ℕ => 3 + 2 * ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1))) atTop (𝓝 3) := by
      have := (htail.const_mul 2).const_add 3
      rw [mul_zero, add_zero] at this
      exact this.congr fun n => by ring
    have hpart1 : Tendsto (fun n : ℕ =>
        (3 + 2 * ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1))) / Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1))
        atTop (𝓝 0) := hnum.div_atTop hZtop
    have hpart2 : Tendsto (fun n : ℕ =>
        152 * Real.sqrt (κ / ((n : ℝ) + 1)) *
          (Z_gauss false ((κ / 4) / ((n : ℝ) + 1)) (n + 1) / Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1)))
        atTop (𝓝 0) := by
      have := (hsqrt_zero.const_mul 152).mul hZ_half_ratio
      simpa using this
    simpa using hpart1.add hpart2
  have herr_half : Tendsto (fun n : ℕ =>
      ((3 + 2 * ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1))) / Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1) +
      152 * Real.sqrt (κ / ((n : ℝ) + 1)) *
        (Z_gauss false ((κ / 4) / ((n : ℝ) + 1)) (n + 1) / Z_gauss b (κ / ((n : ℝ) + 1)) (n + 1))) / 2)
      atTop (𝓝 0) := by
    simpa using herr_lim.div_const 2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ herr_half)
  filter_upwards [eventually_ge_atTop (Nat.ceil κ)] with n hn
  let L : ℕ := n + 1
  let β : ℝ := κ / ((n : ℝ) + 1)
  have hβ : 0 < β := div_pos hκpos (by positivity)
  have hβ4 : β ≤ 4 := by
    have h1 : κ ≤ (n : ℝ) + 1 := by
      have ha : κ ≤ (Nat.ceil κ : ℝ) := Nat.le_ceil κ
      have hb : (Nat.ceil κ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hdiv : β ≤ 1 := (div_le_one (by positivity)).mpr h1
    linarith
  have hZpos := Z_gauss_pos b β (Nat.succ_pos n)
  let c : ℝ := if b then 1 / 2 else 1
  have hc0 : 0 ≤ c := by cases b <;> norm_num [c]
  have hc1 : c ≤ 1 := by cases b <;> norm_num [c]
  have htele : ∑ j ∈ Finset.range L,
      (((j : ℝ) + c + 1) * Real.exp (-β * ((j : ℝ) + c + 1) ^ 2) -
        ((j : ℝ) + c) * Real.exp (-β * ((j : ℝ) + c) ^ 2)) =
      ((L : ℝ) + c) * Real.exp (-β * ((L : ℝ) + c) ^ 2) - c * Real.exp (-β * c ^ 2) := by
    have h := Finset.sum_range_sub (fun j : ℕ => ((j : ℝ) + c) * Real.exp (-β * ((j : ℝ) + c) ^ 2)) L
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using h
  have hsum_err : |∑ j ∈ Finset.range L,
      ((((j : ℝ) + c + 1) * Real.exp (-β * ((j : ℝ) + c + 1) ^ 2) -
        ((j : ℝ) + c) * Real.exp (-β * ((j : ℝ) + c) ^ 2)) -
        (1 - 2 * β * ((j : ℝ) + c) ^ 2) * Real.exp (-β * ((j : ℝ) + c) ^ 2))| ≤
      152 * Real.sqrt β * ∑ j ∈ Finset.range L, Real.exp (-(β / 2) * ((j : ℝ) + c) ^ 2) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ =>
      exp_half_sq_poly_bounds hβ hβ4 (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [Finset.sum_sub_distrib, htele] at hsum_err
  have hsplit_main : ∑ j ∈ Finset.range L, (1 - 2 * β * ((j : ℝ) + c) ^ 2) * Real.exp (-β * ((j : ℝ) + c) ^ 2) =
      (∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + c) ^ 2)) -
      2 * β * ∑ j ∈ Finset.range L, ((j : ℝ) + c) ^ 2 * Real.exp (-β * ((j : ℝ) + c) ^ 2) := by
    have h1 : ∀ j ∈ Finset.range L,
        (1 - 2 * β * ((j : ℝ) + c) ^ 2) * Real.exp (-β * ((j : ℝ) + c) ^ 2) =
        Real.exp (-β * ((j : ℝ) + c) ^ 2) - 2 * β * (((j : ℝ) + c) ^ 2 * Real.exp (-β * ((j : ℝ) + c) ^ 2)) :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit_main] at hsum_err
  have h2Z_diff : |2 * (∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + c) ^ 2)) - Z_gauss b β L| ≤ 1 := by
    cases b
    · rw [Z_gauss_false_eq]; simp only [c, Bool.false_eq_true, ↓reduceIte]; ring_nf; norm_num
    · rw [Z_gauss_true_eq]; simp only [c, ↓reduceIte]; ring_nf; norm_num
  have h2M2_eq : 2 * ∑ j ∈ Finset.range L, ((j : ℝ) + c) ^ 2 * Real.exp (-β * ((j : ℝ) + c) ^ 2) =
      M2_gauss b β L := by
    cases b
    · have h := sum_even_dIdx_false L (f := fun t => t ^ 2 * Real.exp (-β * t ^ 2)) (fun t => by ring_nf)
      simpa [M2_gauss, c] using h.symm
    · have h := sum_even_dIdx_true L (f := fun t => t ^ 2 * Real.exp (-β * t ^ 2)) (fun t => by ring_nf)
      simpa [M2_gauss, c] using h.symm
  have h2half_le : 2 * ∑ j ∈ Finset.range L, Real.exp (-(β / 2) * ((j : ℝ) + c) ^ 2) ≤
      Z_gauss false ((κ / 4) / ((n : ℝ) + 1)) L := by
    cases b
    · have hβ_le : (κ / 4) / ((n : ℝ) + 1) ≤ β / 2 := by
        have h1 : (κ / 4) / ((n : ℝ) + 1) = β / 4 := by simp only [β]; ring
        rw [h1]; linarith
      have h1 := Z_gauss_antitone_beta false hβ_le L
      rw [Z_gauss_false_eq] at h1
      simp only [c, Bool.false_eq_true, ↓reduceIte]; linarith
    · have hterm_cmp : ∑ j ∈ Finset.range L, Real.exp (-(β / 2) * ((j : ℝ) + 1 / 2) ^ 2) ≤
          ∑ j ∈ Finset.range L, Real.exp (-((κ / 4) / ((n : ℝ) + 1)) * ((j : ℝ) + 1) ^ 2) + 1 / 2 := by
        have hsplit0 : ∑ j ∈ Finset.range L, Real.exp (-(β / 2) * ((j : ℝ) + 1 / 2) ^ 2) =
            Real.exp (-(β / 2) * (1 / 2 : ℝ) ^ 2) +
            ∑ j ∈ Finset.Ico 1 L, Real.exp (-(β / 2) * ((j : ℝ) + 1 / 2) ^ 2) := by
          have : Finset.range L = insert 0 (Finset.Ico 1 L) := by
            ext j; simp only [L, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [this, Finset.sum_insert (by simp)]
          simp only [Nat.cast_zero, zero_add]
        have hsplitR : ∑ j ∈ Finset.range L, Real.exp (-((κ / 4) / ((n : ℝ) + 1)) * ((j : ℝ) + 1) ^ 2) =
            Real.exp (-((κ / 4) / ((n : ℝ) + 1)) * (1 : ℝ) ^ 2) +
            ∑ j ∈ Finset.Ico 1 L, Real.exp (-((κ / 4) / ((n : ℝ) + 1)) * ((j : ℝ) + 1) ^ 2) := by
          have : Finset.range L = insert 0 (Finset.Ico 1 L) := by
            ext j; simp only [L, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [this, Finset.sum_insert (by simp)]
          simp only [Nat.cast_zero, zero_add]
        rw [hsplit0, hsplitR]
        have htail_cmp : ∑ j ∈ Finset.Ico 1 L, Real.exp (-(β / 2) * ((j : ℝ) + 1 / 2) ^ 2) ≤
            ∑ j ∈ Finset.Ico 1 L, Real.exp (-((κ / 4) / ((n : ℝ) + 1)) * ((j : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
          have hsq : ((j : ℝ) + 1) ^ 2 ≤ 2 * ((j : ℝ) + 1 / 2) ^ 2 := by nlinarith
          have hγ : (κ / 4) / ((n : ℝ) + 1) = β / 4 := by simp only [β]; ring
          rw [hγ]; nlinarith
        have hj0 : Real.exp (-(β / 2) * (1 / 2 : ℝ) ^ 2) ≤
            Real.exp (-((κ / 4) / ((n : ℝ) + 1)) * (1 : ℝ) ^ 2) + 1 / 2 := by
          have hu1 : -(β / 2) * (1 / 2 : ℝ) ^ 2 = -β / 8 := by ring
          have hu2 : -((κ / 4) / ((n : ℝ) + 1)) * (1 : ℝ) ^ 2 = -β / 8 + (-β / 8) := by simp only [β]; ring
          rw [hu1, hu2, Real.exp_add]
          nlinarith [sq_nonneg (Real.exp (-β / 8) - 1 / 2)]
        linarith
      rw [Z_gauss_false_eq]; simp only [c, ↓reduceIte]; linarith
  have htail_bd : ((L : ℝ) + c) * Real.exp (-β * ((L : ℝ) + c) ^ 2) ≤
      ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1)) := by
    have hLc_le : (L : ℝ) + c ≤ (n : ℝ) + 2 := by simp only [L]; push_cast; linarith
    have hβLc2 : (n : ℝ) + 1 ≤ β * ((L : ℝ) + c) ^ 2 := by
      have h1 : (n : ℝ) + 1 ≤ (L : ℝ) + c := by simp only [L]; push_cast; linarith
      have h2 : ((n : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + c) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : β * ((n : ℝ) + 1) ^ 2 = κ * ((n : ℝ) + 1) := by
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        simp only [β]; field_simp [hne]
      nlinarith
    exact mul_le_mul hLc_le (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (by positivity)
  have hc_term : c * Real.exp (-β * c ^ 2) ≤ 1 := by
    have hexp1 : Real.exp (-β * c ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg c])
    nlinarith [Real.exp_pos (-β * c ^ 2)]
  have hcomb : |2 * (β * M2_gauss b β L) - Z_gauss b β L| ≤
      3 + 2 * ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1)) +
      152 * Real.sqrt β * Z_gauss false ((κ / 4) / ((n : ℝ) + 1)) L := by
    have hmul2 := mul_le_mul_of_nonneg_left hsum_err (by norm_num : (0 : ℝ) ≤ 2)
    have h2rhs : 2 * (152 * Real.sqrt β * ∑ j ∈ Finset.range L, Real.exp (-(β / 2) * ((j : ℝ) + c) ^ 2)) ≤
        152 * Real.sqrt β * Z_gauss false ((κ / 4) / ((n : ℝ) + 1)) L := by
      have := mul_le_mul_of_nonneg_left h2half_le (by positivity : 0 ≤ 152 * Real.sqrt β)
      linarith
    have h2abs : |2 * (((L : ℝ) + c) * Real.exp (-β * ((L : ℝ) + c) ^ 2) - c * Real.exp (-β * c ^ 2) -
        ((∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + c) ^ 2)) -
          2 * β * ∑ j ∈ Finset.range L, ((j : ℝ) + c) ^ 2 * Real.exp (-β * ((j : ℝ) + c) ^ 2)))| ≤
        152 * Real.sqrt β * Z_gauss false ((κ / 4) / ((n : ℝ) + 1)) L := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact le_trans hmul2 h2rhs
    have hlin : 2 * (((L : ℝ) + c) * Real.exp (-β * ((L : ℝ) + c) ^ 2) - c * Real.exp (-β * c ^ 2) -
        ((∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + c) ^ 2)) -
          2 * β * ∑ j ∈ Finset.range L, ((j : ℝ) + c) ^ 2 * Real.exp (-β * ((j : ℝ) + c) ^ 2))) =
        2 * (((L : ℝ) + c) * Real.exp (-β * ((L : ℝ) + c) ^ 2)) -
        2 * (c * Real.exp (-β * c ^ 2)) -
        2 * (∑ j ∈ Finset.range L, Real.exp (-β * ((j : ℝ) + c) ^ 2)) +
        2 * (β * M2_gauss b β L) := by
      rw [← h2M2_eq]; ring
    rw [hlin] at h2abs
    have hpos_t1 : 0 ≤ ((L : ℝ) + c) * Real.exp (-β * ((L : ℝ) + c) ^ 2) := by positivity
    have hpos_t2 : 0 ≤ c * Real.exp (-β * c ^ 2) := by positivity
    rw [abs_le] at h2abs h2Z_diff ⊢
    constructor <;> linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hZne : Z_gauss b β L ≠ 0 := ne_of_gt hZpos
  have hrew : β * M2_gauss b β L / Z_gauss b β L - 1 / 2 =
      (2 * (β * M2_gauss b β L) - Z_gauss b β L) / (2 * Z_gauss b β L) := by
    field_simp [hZne]
  change |β * M2_gauss b β L / Z_gauss b β L - 1 / 2| ≤
      ((3 + 2 * ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1))) / Z_gauss b β L +
        152 * Real.sqrt β * (Z_gauss false ((κ / 4) / ((n : ℝ) + 1)) L / Z_gauss b β L)) / 2
  rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 2 * Z_gauss b β L)]
  have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * Z_gauss b β L)
  refine le_trans hdiv (le_of_eq ?_)
  field_simp [hZne]

end C3bLower
