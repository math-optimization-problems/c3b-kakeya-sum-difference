module

public import C3bKakeya.CopyTowerChecker
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod


@[expose] public section

open scoped BigOperators Pointwise Classical

namespace C3bKakeya

open FinProb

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


lemma evalVec_take_of_zero_tail {G : Type*} [AddCommGroup G] (v : Vec) (z1 z2 : List G)
    (hzero : ∀ (i : Nat), z1.length ≤ i → ∀ (hi : i < v.length), v[i]'hi = 0) :
    evalVec v (z1 ++ z2) = evalVec v z1 := by
  induction z1 generalizing v with
  | nil =>
    have htail : ∀ (ws : Vec) (zs : List G),
        (∀ (i : Nat) (hi : i < ws.length), ws[i]'hi = 0) → evalVec ws zs = 0 := by
      intro ws
      induction ws with
      | nil => intro zs _; simp [evalVec]
      | cons d ds ihw =>
        intro zs hzs
        cases zs with
        | nil => simp [evalVec]
        | cons g gs =>
          have hd0 : d = 0 := hzs 0 (by simp)
          simp only [evalVec, hd0, zero_zsmul, zero_add]
          exact ihw gs (fun i hi => hzs (i + 1) (by simp; omega))
    have hnil : evalVec v ([] : List G) = 0 := by cases v <;> simp [evalVec]
    rw [List.nil_append, hnil]
    exact htail v z2 (fun i hi => hzero i (by simp) hi)
  | cons g gs ih =>
    cases v with
    | nil => simp [evalVec]
    | cons c cs =>
      simp only [List.cons_append, evalVec]
      congr 1
      exact ih cs (fun i hi1 hi2 => hzero (i + 1) (by simp; omega) (by simp; omega))

lemma evalSub_take_of_zero_tail {G : Type*} [AddCommGroup G] (rows : List Vec) (z1 z2 : List G)
    (hzero : ∀ v ∈ rows, ∀ (i : Nat), z1.length ≤ i → ∀ (hi : i < v.length), v[i]'hi = 0) :
    evalSub rows (z1 ++ z2) = evalSub rows z1 := by
  unfold evalSub
  refine List.map_congr_left fun v hv => evalVec_take_of_zero_tail v z1 z2 (hzero v hv)

lemma evalVec_eq_evalVec_take {G : Type*} [AddCommGroup G] (v : Vec) (z : List G) (k : Nat)
    (hzero : ∀ (i : Nat), k ≤ i → ∀ (hi : i < v.length), v[i]'hi = 0) :
    evalVec v z = evalVec v (z.take k) := by
  by_cases hkz : k ≤ z.length
  · conv_lhs => rw [← List.take_append_drop k z]
    exact evalVec_take_of_zero_tail v (z.take k) (z.drop k) (fun i hi1 hi2 =>
      hzero i (by rw [List.length_take, min_eq_left hkz] at hi1; exact hi1) hi2)
  · rw [List.take_of_length_le (by omega)]

lemma evalSub_eq_evalSub_take {G : Type*} [AddCommGroup G] (rows : List Vec) (z : List G) (k : Nat)
    (hzero : ∀ v ∈ rows, ∀ (i : Nat), k ≤ i → ∀ (hi : i < v.length), v[i]'hi = 0) :
    evalSub rows z = evalSub rows (z.take k) := by
  unfold evalSub
  refine List.map_congr_left fun v hv => evalVec_eq_evalVec_take v z k (hzero v hv)

lemma unitVec_zero_tail {len idx k : Nat} (hidx : idx < k) :
    ∀ (i : Nat), k ≤ i → ∀ (hi : i < (unitVec len idx).length), (unitVec len idx)[i]'hi = 0 := by
  intro i hi1 hi2
  simp only [unitVec, List.getElem_map, List.getElem_range]
  have hne : (i == idx) = false := by simp; omega
  simp [hne]

lemma slopeVec_zero_tail {len vtx k : Nat} {a b : Int} (hv : 2 * vtx + 1 < k) :
    ∀ (i : Nat), k ≤ i → ∀ (hi : i < (slopeVec len vtx a b).length), (slopeVec len vtx a b)[i]'hi = 0 := by
  intro i hi1 hi2
  simp only [slopeVec, List.getElem_map, List.getElem_range]
  have h1 : (i == 2 * vtx) = false := by simp; omega
  have h2 : (i == 2 * vtx + 1) = false := by simp; omega
  simp [h1, h2]

lemma stepRelVec_zero_tail {len v nv k : Nat} {a b : Int}
    (hv : 2 * v + 1 < k) (hnv : 2 * nv + 1 < k) :
    ∀ (i : Nat), k ≤ i → ∀ (hi : i < (stepRelVec len v nv a b).length), (stepRelVec len v nv a b)[i]'hi = 0 := by
  intro i hi1 hi2
  simp only [stepRelVec, List.getElem_map, List.getElem_range]
  have h1 : (i == 2 * v) = false := by simp; omega
  have h2 : (i == 2 * v + 1) = false := by simp; omega
  have h3 : (i == 2 * nv) = false := by simp; omega
  have h4 : (i == 2 * nv + 1) = false := by simp; omega
  simp [h1, h2, h3, h4]

lemma remapVecOnU_zero_tail {len oldN k : Nat} {U : List Nat} (hle : 2 * (oldN + U.length) ≤ k) (v : Vec) :
    ∀ (i : Nat), k ≤ i → ∀ (hi : i < (remapVecOnU len oldN U v).length), (remapVecOnU len oldN U v)[i]'hi = 0 := by
  intro i hi1 hi2
  simp only [remapVecOnU, List.getElem_map, List.getElem_range]
  have hbf : (2 * oldN ≤ i && i < 2 * (oldN + U.length)) = false := by simp; omega
  simp [hbf]

lemma vecSupportedOnU_zero_tail {U : List Nat} {k : Nat} (hU : ∀ u ∈ U, 2 * u + 1 < k)
    {v : Vec} (hv : vecSupportedOnU U v = true) :
    ∀ (i : Nat), k ≤ i → ∀ (hi : i < v.length), v[i]'hi = 0 := by
  intro i hi1 hi2
  have hall := List.all_eq_true.mp hv i (List.mem_range.mpr hi2)
  have hget : v.getD i 0 = v[i]'hi2 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  by_contra hne
  have hbf : (v.getD i 0 == 0) = false := by rw [hget]; simp [hne]
  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hall
  have hmem : i / 2 ∈ U := List.contains_iff_mem.mp hall
  have := hU (i / 2) hmem
  omega

lemma flattenPairs_range {G : Type} [AddCommGroup G] (z : List G) (n : Nat) (hz : z.length = 2 * n) :
    flattenPairs ((List.range n).map (fun u => (z.getD (2 * u) 0, z.getD (2 * u + 1) 0))) = z := by
  have hlen : (flattenPairs ((List.range n).map (fun u => (z.getD (2 * u) 0, z.getD (2 * u + 1) 0)))).length = z.length := by
    rw [length_flattenPairs, List.length_map, List.length_range, hz]
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have hk : i / 2 < ((List.range n).map (fun u => (z.getD (2 * u) 0, z.getD (2 * u + 1) 0))).length := by
    simp; omega
  by_cases hpar : i % 2 = 0
  · have hi_eq : i = 2 * (i / 2) := by omega
    have hfe := getElem_flattenPairs_even _ (i / 2) hk
    have hidx : 2 * (i / 2) < z.length := by omega
    have hstep : (flattenPairs ((List.range n).map (fun u => (z.getD (2 * u) 0, z.getD (2 * u + 1) 0))))[i]'hi1 =
        (flattenPairs ((List.range n).map (fun u => (z.getD (2 * u) 0, z.getD (2 * u + 1) 0))))[2 * (i / 2)]'(by rw [← hi_eq]; exact hi1) := by
      congr 1
    rw [hstep, hfe]
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx, Option.getD_some]
    congr 1; exact hi_eq.symm
  · have hi_eq : i = 2 * (i / 2) + 1 := by omega
    have hfo := getElem_flattenPairs_odd _ (i / 2) hk
    have hidx : 2 * (i / 2) + 1 < z.length := by omega
    have hstep : (flattenPairs ((List.range n).map (fun u => (z.getD (2 * u) 0, z.getD (2 * u + 1) 0))))[i]'hi1 =
        (flattenPairs ((List.range n).map (fun u => (z.getD (2 * u) 0, z.getD (2 * u + 1) 0))))[2 * (i / 2) + 1]'(by rw [← hi_eq]; exact hi1) := by
      congr 1
    rw [hstep, hfo]
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx, Option.getD_some]
    congr 1; exact hi_eq.symm

lemma length_vertsSub (len : Nat) (l : List Nat) : (vertsSub len l).length = 2 * l.length := by
  induction l with
  | nil => simp [vertsSub]
  | cons x xs ih => simp [vertsSub] at ih ⊢; omega

lemma getElem_vertsSub_range (len n i : Nat) (hi : i < (vertsSub len (List.range n)).length) :
    (vertsSub len (List.range n))[i]'hi = unitVec len i := by
  induction n generalizing i with
  | zero => simp [vertsSub] at hi
  | succ m ih =>
    have hlen_m : (vertsSub len (List.range m)).length = 2 * m := by rw [length_vertsSub, List.length_range]
    have hsplit : vertsSub len (List.range (m + 1)) =
        vertsSub len (List.range m) ++ [unitVec len (2 * m), unitVec len (2 * m + 1)] := by
      simp [vertsSub, List.range_succ]
    have hget : (vertsSub len (List.range (m + 1)))[i]'hi =
        (vertsSub len (List.range m) ++ [unitVec len (2 * m), unitVec len (2 * m + 1)])[i]'(hsplit ▸ hi) := by
      congr 1
    rw [hget]
    by_cases him : i < 2 * m
    · rw [List.getElem_append_left (by omega)]
      exact ih i (by omega)
    · rw [List.getElem_append_right (by omega)]
      have hi_lt : i < 2 * (m + 1) := by rw [length_vertsSub, List.length_range] at hi; exact hi
      have hsub : i - (vertsSub len (List.range m)).length = 0 ∨ i - (vertsSub len (List.range m)).length = 1 := by
        rw [hlen_m]; omega
      rcases hsub with h0 | h1
      · simp only [h0, List.getElem_cons_zero]; congr 1; rw [hlen_m] at h0; omega
      · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; rw [hlen_m] at h1; omega

lemma getElem_vertsSub_range_shift (len oldN k i : Nat)
    (hi : i < (vertsSub len ((List.range k).map (oldN + ·))).length) :
    (vertsSub len ((List.range k).map (oldN + ·)))[i]'hi = unitVec len (2 * oldN + i) := by
  induction k generalizing i with
  | zero => simp [vertsSub] at hi
  | succ m ih =>
    have hlen_m : (vertsSub len ((List.range m).map (oldN + ·))).length = 2 * m := by
      rw [length_vertsSub, List.length_map, List.length_range]
    have hsplit : vertsSub len ((List.range (m + 1)).map (oldN + ·)) =
        vertsSub len ((List.range m).map (oldN + ·)) ++
          [unitVec len (2 * (oldN + m)), unitVec len (2 * (oldN + m) + 1)] := by
      simp [vertsSub, List.range_succ]
    have hget : (vertsSub len ((List.range (m + 1)).map (oldN + ·)))[i]'hi =
        (vertsSub len ((List.range m).map (oldN + ·)) ++
          [unitVec len (2 * (oldN + m)), unitVec len (2 * (oldN + m) + 1)])[i]'(hsplit ▸ hi) := by
      congr 1
    rw [hget]
    by_cases him : i < 2 * m
    · rw [List.getElem_append_left (by omega)]
      exact ih i (by omega)
    · rw [List.getElem_append_right (by omega)]
      have hi_lt : i < 2 * (m + 1) := by
        rw [length_vertsSub, List.length_map, List.length_range] at hi; exact hi
      have hsub : i - (vertsSub len ((List.range m).map (oldN + ·))).length = 0 ∨
                  i - (vertsSub len ((List.range m).map (oldN + ·))).length = 1 := by
        rw [hlen_m]; omega
      rcases hsub with h0 | h1
      · simp only [h0, List.getElem_cons_zero]; congr 1; rw [hlen_m] at h0; omega
      · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; rw [hlen_m] at h1; omega

lemma evalSub_vertsSub_eq_partition {G : Type*} [AddCommGroup G] (len n : Nat) (hn : 2 * n ≤ len)
    (z z' : List G) (hz : z.length = len) (hz' : z'.length = len) :
    evalSub (vertsSub len (List.range n)) z = evalSub (vertsSub len (List.range n)) z' ↔
      z.take (2 * n) = z'.take (2 * n) := by
  have hlen_sub : (vertsSub len (List.range n)).length = 2 * n := by
    rw [length_vertsSub, List.length_range]
  have hget : ∀ (w : List G) (hw : w.length = len) (i : Nat) (hi : i < 2 * n),
      (evalSub (vertsSub len (List.range n)) w)[i]'(by simp [evalSub, hlen_sub, hi]) = w[i]'(by omega) := by
    intro w hw i hi
    simp only [evalSub, List.getElem_map]
    rw [getElem_vertsSub_range]
    simpa [hw] using evalVec_unitVec w i (by omega)
  constructor
  · intro heq
    refine List.ext_getElem (by simp [hz, hz']) fun i hi1 hi2 => ?_
    have hi : i < 2 * n := by simp [hz] at hi1; omega
    have h1 := congrArg (fun l => l.getD i 0) heq
    have hl1 : i < (evalSub (vertsSub len (List.range n)) z).length := by simp [evalSub, hlen_sub, hi]
    have hl2 : i < (evalSub (vertsSub len (List.range n)) z').length := by simp [evalSub, hlen_sub, hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
      Option.getD_some] at h1
    rw [hget z hz i hi, hget z' hz' i hi] at h1
    simpa using h1
  · intro htake
    refine List.ext_getElem (by simp [evalSub]) fun i hi1 hi2 => ?_
    have hi : i < 2 * n := by simp [evalSub, hlen_sub] at hi1; exact hi1
    rw [hget z hz i hi, hget z' hz' i hi]
    have ht := congrArg (fun l => l.getD i 0) htake
    have ht1 : i < (z.take (2 * n)).length := by simp [hz]; omega
    have ht2 : i < (z'.take (2 * n)).length := by simp [hz']; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2,
      Option.getD_some, List.getElem_take] at ht
    exact ht

lemma evalSub_vertsSub_shift_eq_partition {G : Type*} [AddCommGroup G] (len oldN k : Nat)
    (hk : 2 * (oldN + k) ≤ len) (z z' : List G) (hz : z.length = len) (hz' : z'.length = len) :
    evalSub (vertsSub len ((List.range k).map (oldN + ·))) z =
      evalSub (vertsSub len ((List.range k).map (oldN + ·))) z' ↔
    (z.take (2 * (oldN + k))).drop (2 * oldN) = (z'.take (2 * (oldN + k))).drop (2 * oldN) := by
  have hlen_sub : (vertsSub len ((List.range k).map (oldN + ·))).length = 2 * k := by
    rw [length_vertsSub, List.length_map, List.length_range]
  have hget : ∀ (w : List G) (hw : w.length = len) (i : Nat) (hi : i < 2 * k),
      (evalSub (vertsSub len ((List.range k).map (oldN + ·))) w)[i]'(by simp [evalSub, hlen_sub, hi]) =
        w[2 * oldN + i]'(by omega) := by
    intro w hw i hi
    simp only [evalSub, List.getElem_map]
    rw [getElem_vertsSub_range_shift]
    simpa [hw] using evalVec_unitVec w (2 * oldN + i) (by omega)
  constructor
  · intro heq
    refine List.ext_getElem (by simp [hz, hz']) fun i hi1 hi2 => ?_
    have hi : i < 2 * k := by simp [hz] at hi1; omega
    have h1 := congrArg (fun l => l.getD i 0) heq
    have hl1 : i < (evalSub (vertsSub len ((List.range k).map (oldN + ·))) z).length := by
      simp [evalSub, hlen_sub, hi]
    have hl2 : i < (evalSub (vertsSub len ((List.range k).map (oldN + ·))) z').length := by
      simp [evalSub, hlen_sub, hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
      Option.getD_some] at h1
    rw [hget z hz i hi, hget z' hz' i hi] at h1
    simpa using h1
  · intro hdrop
    refine List.ext_getElem (by simp [evalSub]) fun i hi1 hi2 => ?_
    have hi : i < 2 * k := by simp [evalSub, hlen_sub] at hi1; exact hi1
    rw [hget z hz i hi, hget z' hz' i hi]
    have ht := congrArg (fun l => l.getD i 0) hdrop
    have ht1 : i < ((z.take (2 * (oldN + k))).drop (2 * oldN)).length := by simp [hz]; omega
    have ht2 : i < ((z'.take (2 * (oldN + k))).drop (2 * oldN)).length := by simp [hz']; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2,
      Option.getD_some, List.getElem_drop, List.getElem_take] at ht
    exact ht


lemma countRootVerts_append_singleton (steps : List CopyStep) (st : CopyStep) :
    countRootVerts (steps ++ [st]) = countRootVerts steps + st.U.length := by
  simp [countRootVerts, List.foldl_append]

lemma foldl_U_length_add (l : List CopyStep) (a b : Nat) :
    l.foldl (fun acc x => acc + x.U.length) (a + b) = a + l.foldl (fun acc x => acc + x.U.length) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ihx =>
    simp only [List.foldl_cons, Nat.add_assoc]
    exact ihx (b + x.U.length)

lemma buildTowerRelsAux_append_singleton (curN totalVerts : Nat) (rels : List Vec)
    (steps : List CopyStep) (st : CopyStep) :
    buildTowerRelsAux curN totalVerts rels (steps ++ [st]) =
      extendRelsStep (curN + (steps.foldl (fun acc s => acc + s.U.length) 0)) totalVerts st
        (buildTowerRelsAux curN totalVerts rels steps) := by
  induction steps generalizing curN rels with
  | nil => simp [buildTowerRelsAux]
  | cons s ss ih =>
    simp only [List.cons_append, buildTowerRelsAux, List.foldl_cons]
    rw [ih (curN + s.U.length) (extendRelsStep curN totalVerts s rels)]
    have h1 : ss.foldl (fun acc x => acc + x.U.length) (0 + s.U.length) =
        s.U.length + ss.foldl (fun acc x => acc + x.U.length) 0 := by
      rw [Nat.zero_add]; simpa using foldl_U_length_add ss s.U.length 0
    rw [h1, Nat.add_assoc]

lemma checkStepsValid_append_singleton (curN : Nat) (steps : List CopyStep) (st : CopyStep) :
    checkStepsValid curN (steps ++ [st]) = true ↔
      checkStepsValid curN steps = true ∧
      st.U.Nodup ∧
      (∀ u ∈ st.U, u < curN + steps.foldl (fun acc s => acc + s.U.length) 0) ∧
      (∀ p ∈ st.V, p.1 < curN + steps.foldl (fun acc s => acc + s.U.length) 0 ∧ p.1 ∈ st.U) := by
  induction steps generalizing curN with
  | nil =>
    simp only [List.nil_append, checkStepsValid, Bool.and_eq_true, listNodup_eq_true_iff,
      List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.foldl_nil, Nat.add_zero, true_and]
    tauto
  | cons s ss ih =>
    simp only [List.cons_append, checkStepsValid, Bool.and_eq_true, List.foldl_cons]
    rw [ih (curN + s.U.length)]
    have h1 : ss.foldl (fun acc x => acc + x.U.length) (0 + s.U.length) =
        s.U.length + ss.foldl (fun acc x => acc + x.U.length) 0 := by
      rw [Nat.zero_add]; simpa using foldl_U_length_add ss s.U.length 0
    rw [h1, Nat.add_assoc]; tauto

lemma countRootVerts_eq_one_add (steps : List CopyStep) :
    countRootVerts steps = 1 + steps.foldl (fun acc s => acc + s.U.length) 0 := by
  unfold countRootVerts
  simpa using foldl_U_length_add steps 1 0

structure RootTowerBundle (G : Type) [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    (μ₀ : FinProb Ω₀) (X₀ Y₀ : Ω₀ → G) (steps : List CopyStep) (totalVerts : Nat) where
  T : DiffInjTower G μ₀ X₀ Y₀ (countRootVerts steps)
  hrels_len : ∀ r ∈ buildTowerRelsAux 1 totalVerts [] steps,
    r.length = 2 * totalVerts ∧
    (∀ (i : Nat), 2 * countRootVerts steps ≤ i → ∀ (hi : i < r.length), r[i]'hi = 0) ∧
    (∀ ω, 0 < T.μ.p ω → evalVec r (T.Z ω) = 0)
  hstep_ci : ∀ (idx : Nat) (hidx : idx < steps.length),
    let st := steps[idx]
    let oldN := stepStartVert steps idx
    let newN := oldN + st.U.length
    H T.μ (fun ω => evalSub (vertsSub (2 * totalVerts) (List.range newN)) (T.Z ω)) +
    H T.μ (fun ω => evalSub (condSub (2 * totalVerts) st.V) (T.Z ω)) =
    H T.μ (fun ω => evalSub (vertsSub (2 * totalVerts) (List.range oldN)) (T.Z ω)) +
    H T.μ (fun ω => evalSub (vertsSub (2 * totalVerts) ((List.range st.U.length).map (oldN + ·)) ++
                              condSub (2 * totalVerts) st.V) (T.Z ω))
  hstep_copy : ∀ (idx : Nat) (hidx : idx < steps.length) (srcVecs : List Vec),
    let st := steps[idx]
    let oldN := stepStartVert steps idx
    (∀ v ∈ srcVecs, v.length = 2 * totalVerts ∧ vecSupportedOnU st.U v = true) →
    H T.μ (fun ω => evalSub srcVecs (T.Z ω)) =
    H T.μ (fun ω => evalSub (remapSubOnU totalVerts oldN st.U srcVecs) (T.Z ω))

lemma stepStartVert_append_lt (steps : List CopyStep) (st : CopyStep) {idx : Nat} (hidx : idx < steps.length) :
    stepStartVert (steps ++ [st]) idx = stepStartVert steps idx := by
  unfold stepStartVert
  rw [List.take_append_of_le_length (by omega)]

lemma stepStartVert_append_last (steps : List CopyStep) (st : CopyStep) :
    stepStartVert (steps ++ [st]) steps.length = countRootVerts steps := by
  unfold stepStartVert countRootVerts
  rw [List.take_append_of_le_length (le_refl _), List.take_length]

lemma cast_tower_prop {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G} {m₁ m₂ : Nat} (h : m₁ = m₂)
    (T : DiffInjTower G μ₀ X₀ Y₀ m₁)
    (P : ∀ m, DiffInjTower G μ₀ X₀ Y₀ m → Prop) (hP : P m₁ T) :
    P m₂ (h ▸ T) := by
  subst h; exact hP

noncomputable def buildRootTowerBundle {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    (μ₀ : FinProb Ω₀) (X₀ Y₀ : Ω₀ → G) (totalVerts : Nat) :
    ∀ (steps : List CopyStep),
      checkStepsValid 1 steps = true →
      countRootVerts steps ≤ totalVerts →
      RootTowerBundle G μ₀ X₀ Y₀ steps totalVerts := by
  intro steps
  induction steps using List.reverseRecOn with
  | nil =>
    intro _ _
    exact
      { T := baseTower μ₀ X₀ Y₀
        hrels_len := fun _ h => by simp [buildTowerRelsAux] at h
        hstep_ci := fun _ h => by simp at h
        hstep_copy := fun _ h => by simp at h }
  | append_singleton steps st ih =>
    intro hvalid hle
    have hvalid' := (checkStepsValid_append_singleton 1 steps st).mp hvalid
    obtain ⟨hsteps_val, hU_nd, hU_lt0, hV_lt0⟩ := hvalid'
    have hcr := countRootVerts_eq_one_add steps
    have hU_lt : ∀ u ∈ st.U, u < countRootVerts steps := fun u hu => by rw [hcr]; exact hU_lt0 u hu
    have hV_lt : ∀ p ∈ st.V, p.1 < countRootVerts steps := fun p hp => by rw [hcr]; exact (hV_lt0 p hp).1
    have hV_inU : ∀ p ∈ st.V, p.1 ∈ st.U := fun p hp => (hV_lt0 p hp).2
    have hle_prev : countRootVerts steps ≤ totalVerts := by
      rw [countRootVerts_append_singleton] at hle; omega
    let prev := ih hsteps_val hle_prev
    let ext := extendTower prev.T st hU_lt hV_lt
    let nOld := countRootVerts steps
    let nNew := countRootVerts (steps ++ [st])
    have hnNew : nNew = nOld + st.U.length := countRootVerts_append_singleton steps st
    let hcast_T : DiffInjTower G μ₀ X₀ Y₀ nNew := hnNew.symm ▸ ext.T'
    have hlift_H : ∀ (rows : List Vec),
        (∀ v ∈ rows, ∀ (i : Nat), 2 * nOld ≤ i → ∀ (hi : i < v.length), v[i]'hi = 0) →
        H ext.T'.μ (fun ω => evalSub rows (ext.T'.Z ω)) =
        H prev.T.μ (fun ω => evalSub rows (prev.T.Z ω)) := by
      intro rows hzt
      have heq_f : (fun ω => evalSub rows (ext.T'.Z ω)) =
          (fun l => evalSub rows l) ∘ (fun ω => (ext.T'.Z ω).take (2 * nOld)) := by
        funext ω
        exact evalSub_eq_evalSub_take rows (ext.T'.Z ω) (2 * nOld) hzt
      rw [heq_f]
      exact H_eq_of_same_law (sameLaw_comp ext.sameLaw_old (fun l => evalSub rows l))
    have hrels_ext : ∀ r ∈ buildTowerRelsAux 1 totalVerts [] (steps ++ [st]),
        r.length = 2 * totalVerts ∧
        (∀ (i : Nat), 2 * (nOld + st.U.length) ≤ i → ∀ (hi : i < r.length), r[i]'hi = 0) ∧
        (∀ ω, 0 < ext.T'.μ.p ω → evalVec r (ext.T'.Z ω) = 0) := by
      rw [buildTowerRelsAux_append_singleton, ← hcr]
      intro r hr
      unfold extendRelsStep at hr
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_filterMap] at hr
      rcases hr with (hr_old | ⟨r0, ⟨hr0_mem, hr0_supp⟩, rfl⟩) | ⟨⟨v, a, b⟩, hv_mem, hfm⟩
      ·
        obtain ⟨hr_len, hr_zt, hr_van⟩ := prev.hrels_len r hr_old
        refine ⟨hr_len, fun i hi1 hi2 => hr_zt i (by omega) hi2, fun ω hpos => ?_⟩
        obtain ⟨ω₁, hω₁_pos, htake⟩ := ext.supp_old ω hpos
        rw [evalVec_eq_evalVec_take r (ext.T'.Z ω) (2 * nOld) hr_zt, htake]
        exact hr_van ω₁ hω₁_pos
      ·
        obtain ⟨hr0_len, hr0_zt, hr0_van⟩ := prev.hrels_len r0 hr0_mem
        refine ⟨by simp [remapVecOnU], remapVecOnU_zero_tail (le_refl _) r0, fun ω hpos => ?_⟩
        obtain ⟨ω₂, hω₂_pos, hdrop, _⟩ := ext.supp_new ω hpos
        have hlen_ext : (ext.T'.Z ω).length = 2 * (nOld + st.U.length) := ext.T'.hlen ω
        have hzt_rem := remapVecOnU_zero_tail (len := 2 * totalVerts) (oldN := nOld) (U := st.U)
          (k := 2 * (nOld + st.U.length)) (le_refl _) r0
        have hpad_tail : (List.replicate (2 * (totalVerts - (nOld + st.U.length))) (0 : G)).length =
            2 * (totalVerts - (nOld + st.U.length)) := by simp
        have hpad_src : (List.replicate (2 * (totalVerts - nOld)) (0 : G)).length =
            2 * (totalVerts - nOld) := by simp
        have htake_len : ((ext.T'.Z ω).take (2 * nOld)).length = 2 * nOld := by simp [hlen_ext]
        have hdrop_len : ((ext.T'.Z ω).drop (2 * nOld)).length = 2 * st.U.length := by simp [hlen_ext]; omega
        have hsplit_Z : (ext.T'.Z ω).take (2 * nOld) ++ (ext.T'.Z ω).drop (2 * nOld) = ext.T'.Z ω :=
          List.take_append_drop _ _
        have h1 : evalVec (remapVecOnU (2 * totalVerts) nOld st.U r0) (ext.T'.Z ω) =
            evalVec (remapVecOnU (2 * totalVerts) nOld st.U r0)
              ((ext.T'.Z ω).take (2 * nOld) ++ (ext.T'.Z ω).drop (2 * nOld) ++
                List.replicate (2 * (totalVerts - (nOld + st.U.length))) 0) := by
          rw [hsplit_Z]
          exact (evalVec_take_of_zero_tail _ (ext.T'.Z ω) _ (fun i hi1 hi2 => hzt_rem i (by omega) hi2)).symm
        rw [h1]
        have hmatch : ∀ (k : Nat) (hk : k < st.U.length),
            ((ext.T'.Z ω).drop (2 * nOld))[2 * k]'(by omega) =
              (prev.T.Z ω₂ ++ List.replicate (2 * (totalVerts - nOld)) 0)[2 * st.U[k]]'(by
                have := hU_lt st.U[k] (List.getElem_mem hk); simp [prev.T.hlen]; omega) ∧
            ((ext.T'.Z ω).drop (2 * nOld))[2 * k + 1]'(by omega) =
              (prev.T.Z ω₂ ++ List.replicate (2 * (totalVerts - nOld)) 0)[2 * st.U[k] + 1]'(by
                have := hU_lt st.U[k] (List.getElem_mem hk); simp [prev.T.hlen]; omega) := by
          intro k hk
          have hu_lt := hU_lt st.U[k] (List.getElem_mem hk)
          have hfk : k < (st.U.map (fun u => ((prev.T.Z ω₂).getD (2 * u) 0, (prev.T.Z ω₂).getD (2 * u + 1) 0))).length := by
            simp [hk]
          have hget_eq : ∀ {l₁ l₂ : List G} (heq : l₁ = l₂) (idx : Nat) (h1 : idx < l₁.length),
              l₁[idx]'h1 = l₂[idx]'(heq ▸ h1) := by intro l₁ l₂ heq idx h1; subst heq; rfl
          have he : ((ext.T'.Z ω).drop (2 * nOld))[2 * k]'(by omega) = (prev.T.Z ω₂)[2 * st.U[k]]'(by rw [prev.T.hlen]; omega) := by
            rw [hget_eq hdrop, getElem_flattenPairs_even _ k hfk]
            simp only [List.getElem_map, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show 2 * st.U[k] < (prev.T.Z ω₂).length by rw [prev.T.hlen]; omega), Option.getD_some]
          have ho : ((ext.T'.Z ω).drop (2 * nOld))[2 * k + 1]'(by omega) = (prev.T.Z ω₂)[2 * st.U[k] + 1]'(by rw [prev.T.hlen]; omega) := by
            rw [hget_eq hdrop, getElem_flattenPairs_odd _ k hfk]
            simp only [List.getElem_map, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show 2 * st.U[k] + 1 < (prev.T.Z ω₂).length by rw [prev.T.hlen]; omega), Option.getD_some]
          refine ⟨?_, ?_⟩
          · rw [he, List.getElem_append_left (by rw [prev.T.hlen]; omega)]
          · rw [ho, List.getElem_append_left (by rw [prev.T.hlen]; omega)]
        rw [evalVec_remapVecOnU totalVerts nOld st.U hU_lt hU_nd (by omega) r0 hr0_len hr0_supp
          _ htake_len _ hdrop_len _ hpad_tail (prev.T.Z ω₂ ++ List.replicate (2 * (totalVerts - nOld)) 0)
          (by simp [prev.T.hlen]; omega) hmatch]
        rw [evalVec_take_of_zero_tail r0 (prev.T.Z ω₂) _ (fun i hi1 hi2 => hr0_zt i (by rw [prev.T.hlen] at hi1; exact hi1) hi2)]
        exact hr0_van ω₂ hω₂_pos
      ·
        cases hfi : findIdxIn st.U v with
        | none => simp [hfi] at hfm
        | some k =>
          simp only [hfi, Option.some.injEq] at hfm
          subst hfm
          have hk_lt : k < st.U.length := by
            unfold findIdxIn at hfi
            exact List.findIdx?_eq_some_iff_getElem.mp hfi |>.1
          have hUk : st.U[k] = v := by
            unfold findIdxIn at hfi
            simpa using (List.findIdx?_eq_some_iff_getElem.mp hfi).2.1
          have hv_lt : v < nOld := hV_lt (v, a, b) hv_mem
          refine ⟨by simp [stepRelVec],
            stepRelVec_zero_tail (by omega) (by omega), fun ω hpos => ?_⟩
          obtain ⟨ω₂, _, hdrop, hcond⟩ := ext.supp_new ω hpos
          have hlen_ext : (ext.T'.Z ω).length = 2 * (nOld + st.U.length) := ext.T'.hlen ω
          have hzt_sr := stepRelVec_zero_tail (len := 2 * totalVerts) (v := v) (nv := nOld + k) (a := a) (b := b)
            (k := 2 * (nOld + st.U.length)) (by omega) (by omega)
          let zP := ext.T'.Z ω ++ List.replicate (2 * (totalVerts - (nOld + st.U.length))) (0 : G)
          have hzP_len : zP.length = 2 * totalVerts := by simp [zP, hlen_ext]; omega
          rw [← evalVec_take_of_zero_tail _ (ext.T'.Z ω) _ (fun i hi1 hi2 => hzt_sr i (by omega) hi2)]
          have hsr := evalVec_stepRelVec zP v (nOld + k) a b (by omega) (by omega) (by omega) (by omega) (by omega)
          have hsr' : evalVec (stepRelVec (2 * totalVerts) v (nOld + k) a b) zP =
              (a • zP[2 * (nOld + k)]'(by omega) + b • zP[2 * (nOld + k) + 1]'(by omega)) -
              (a • zP[2 * v]'(by omega) + b • zP[2 * v + 1]'(by omega)) := by
            simpa [hzP_len] using hsr
          rw [hsr']
          have hfk : k < (st.U.map (fun u => ((prev.T.Z ω₂).getD (2 * u) 0, (prev.T.Z ω₂).getD (2 * u + 1) 0))).length := by
            simp [hk_lt]
          have hget_eq : ∀ {l₁ l₂ : List G} (heq : l₁ = l₂) (idx : Nat) (h1 : idx < l₁.length),
              l₁[idx]'h1 = l₂[idx]'(heq ▸ h1) := by intro l₁ l₂ heq idx h1; subst heq; rfl
          have hnv0 : zP[2 * (nOld + k)]'(by omega) = (prev.T.Z ω₂)[2 * v]'(by rw [prev.T.hlen]; omega) := by
            rw [show zP[2 * (nOld + k)]'(by omega) = (ext.T'.Z ω)[2 * (nOld + k)]'(by omega) from
              List.getElem_append_left (by omega)]
            have hget_drop : (ext.T'.Z ω)[2 * (nOld + k)]'(by omega) = ((ext.T'.Z ω).drop (2 * nOld))[2 * k]'(by simp [hlen_ext]; omega) := by
              simp [List.getElem_drop]; congr 1; omega
            rw [hget_drop, hget_eq hdrop, getElem_flattenPairs_even _ k hfk]
            simp only [List.getElem_map, hUk, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show 2 * v < (prev.T.Z ω₂).length by rw [prev.T.hlen]; omega), Option.getD_some]
          have hnv1 : zP[2 * (nOld + k) + 1]'(by omega) = (prev.T.Z ω₂)[2 * v + 1]'(by rw [prev.T.hlen]; omega) := by
            rw [show zP[2 * (nOld + k) + 1]'(by omega) = (ext.T'.Z ω)[2 * (nOld + k) + 1]'(by omega) from
              List.getElem_append_left (by omega)]
            have hget_drop : (ext.T'.Z ω)[2 * (nOld + k) + 1]'(by omega) = ((ext.T'.Z ω).drop (2 * nOld))[2 * k + 1]'(by simp [hlen_ext]; omega) := by
              simp [List.getElem_drop]; congr 1; omega
            rw [hget_drop, hget_eq hdrop, getElem_flattenPairs_odd _ k hfk]
            simp only [List.getElem_map, hUk, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show 2 * v + 1 < (prev.T.Z ω₂).length by rw [prev.T.hlen]; omega), Option.getD_some]
          have hv0 : zP[2 * v]'(by omega) = ((ext.T'.Z ω).take (2 * nOld))[2 * v]'(by simp [hlen_ext]; omega) := by
            rw [List.getElem_append_left (by omega)]; simp
          have hv1 : zP[2 * v + 1]'(by omega) = ((ext.T'.Z ω).take (2 * nOld))[2 * v + 1]'(by simp [hlen_ext]; omega) := by
            rw [List.getElem_append_left (by omega)]; simp
          obtain ⟨j, hj, hVj⟩ := List.getElem_of_mem hv_mem
          have hc_j := congrArg (fun l => l[j]?) hcond
          simp only [evalSub, condSub, List.getElem?_map, List.getElem?_eq_getElem hj,
            Option.map_some, hVj, Option.some.injEq] at hc_j
          have htl : ((ext.T'.Z ω).take (2 * nOld)).length = 2 * nOld := by simp [hlen_ext]
          have he1 := evalVec_slopeVec ((ext.T'.Z ω).take (2 * nOld)) v a b (by omega) (by omega)
          have he2 := evalVec_slopeVec (prev.T.Z ω₂) v a b (by rw [prev.T.hlen]; omega) (by rw [prev.T.hlen]; omega)
          rw [htl] at he1; rw [prev.T.hlen ω₂] at he2
          have heq_ab : a • ((ext.T'.Z ω).take (2 * nOld))[2 * v]'(by omega) +
              b • ((ext.T'.Z ω).take (2 * nOld))[2 * v + 1]'(by omega) =
              a • (prev.T.Z ω₂)[2 * v]'(by rw [prev.T.hlen]; omega) +
              b • (prev.T.Z ω₂)[2 * v + 1]'(by rw [prev.T.hlen]; omega) := by
            rw [← he1, ← he2]; exact hc_j
          rw [hnv0, hnv1, hv0, hv1, heq_ab, sub_self]
    have hci_ext : ∀ (idx : Nat) (hidx : idx < (steps ++ [st]).length),
        let s := (steps ++ [st])[idx]
        let oldN := stepStartVert (steps ++ [st]) idx
        let newN := oldN + s.U.length
        H ext.T'.μ (fun ω => evalSub (vertsSub (2 * totalVerts) (List.range newN)) (ext.T'.Z ω)) +
        H ext.T'.μ (fun ω => evalSub (condSub (2 * totalVerts) s.V) (ext.T'.Z ω)) =
        H ext.T'.μ (fun ω => evalSub (vertsSub (2 * totalVerts) (List.range oldN)) (ext.T'.Z ω)) +
        H ext.T'.μ (fun ω => evalSub (vertsSub (2 * totalVerts) ((List.range s.U.length).map (oldN + ·)) ++
                                      condSub (2 * totalVerts) s.V) (ext.T'.Z ω)) := by
      intro idx hidx
      simp only [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < steps.length
      ·
        have hst_eq : (steps ++ [st])[idx]'(by simp; omega) = steps[idx] := List.getElem_append_left hlt
        have hold_eq : stepStartVert (steps ++ [st]) idx = stepStartVert steps idx := stepStartVert_append_lt steps st hlt
        dsimp only; rw [hst_eq, hold_eq]
        have hbound : stepStartVert steps idx + steps[idx].U.length ≤ nOld := by
          unfold stepStartVert nOld countRootVerts
          have htake_eq : steps.take (idx + 1) = steps.take idx ++ [steps[idx]] := List.take_succ_eq_append_getElem hlt
          have hsplit_s : steps = steps.take (idx + 1) ++ steps.drop (idx + 1) := (List.take_append_drop _ _).symm
          have hmono : ∀ (l : List CopyStep) (a : Nat), a ≤ l.foldl (fun acc x => acc + x.U.length) a := by
            intro l; induction l with
            | nil => intro a; exact le_refl _
            | cons x xs ihx => intro a; simp only [List.foldl_cons]; exact le_trans (by omega) (ihx _)
          conv_rhs => rw [hsplit_s, List.foldl_append, htake_eq, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          exact hmono _ _
        have hV_prev : ∀ p ∈ steps[idx].V, p.1 < nOld := by
          have hsub_val : checkStepsValid 1 (steps.take (idx + 1)) = true := by
            have hsp : steps = steps.take (idx + 1) ++ steps.drop (idx + 1) := (List.take_append_drop _ _).symm
            have hchk_app : ∀ (c : Nat) (l₁ l₂ : List CopyStep),
                checkStepsValid c (l₁ ++ l₂) = true → checkStepsValid c l₁ = true := by
              intro c l₁; induction l₁ generalizing c with
              | nil => intros; rfl
              | cons x xs ihx =>
                intro l₂ h; simp only [List.cons_append, checkStepsValid, Bool.and_eq_true] at h ⊢
                exact ⟨h.1, ihx _ l₂ h.2⟩
            exact hchk_app 1 (steps.take (idx + 1)) (steps.drop (idx + 1)) (hsp ▸ hsteps_val)
          rw [List.take_succ_eq_append_getElem hlt, checkStepsValid_append_singleton] at hsub_val
          intro p hp
          have h1 := (hsub_val.2.2.2 p hp).1
          have h2 : 1 + (steps.take idx).foldl (fun acc x => acc + x.U.length) 0 = stepStartVert steps idx :=
            (countRootVerts_eq_one_add (steps.take idx)).symm
          omega
        have hzt_v : ∀ (l : List Nat), (∀ v ∈ l, v < nOld) →
            ∀ row ∈ vertsSub (2 * totalVerts) l, ∀ (i : Nat), 2 * nOld ≤ i → ∀ (hi : i < row.length), row[i]'hi = 0 := by
          intro l hl row hrow
          simp only [vertsSub, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hrow
          rcases hrow with ⟨v, hv, rfl | rfl⟩
          · exact unitVec_zero_tail (by have := hl v hv; omega)
          · exact unitVec_zero_tail (by have := hl v hv; omega)
        have hzt_c : ∀ row ∈ condSub (2 * totalVerts) steps[idx].V, ∀ (i : Nat), 2 * nOld ≤ i → ∀ (hi : i < row.length), row[i]'hi = 0 := by
          intro row hrow
          simp only [condSub, List.mem_map] at hrow
          rcases hrow with ⟨p, hp, rfl⟩
          exact slopeVec_zero_tail (by have := hV_prev p hp; omega)
        rw [hlift_H _ (hzt_v _ (fun v hv => by rw [List.mem_range] at hv; omega)),
            hlift_H _ hzt_c,
            hlift_H _ (hzt_v _ (fun v hv => by rw [List.mem_range] at hv; omega)),
            hlift_H _ (fun row hrow => by
              rw [List.mem_append] at hrow
              rcases hrow with h1 | h2
              · exact hzt_v _ (fun v hv => by
                  simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨k, hk, rfl⟩; omega) row h1
              · exact hzt_c row h2)]
        exact prev.hstep_ci idx hlt
      ·
        have hidx_eq : idx = steps.length := by omega
        subst hidx_eq
        have hst_eq : (steps ++ [st])[steps.length]'(by simp) = st := by simp
        have hold_eq : stepStartVert (steps ++ [st]) steps.length = nOld := stepStartVert_append_last steps st
        dsimp only; rw [hst_eq, hold_eq]
        let padZ : ext.T'.Ω → List G := fun ω => ext.T'.Z ω ++ List.replicate (2 * (totalVerts - (nOld + st.U.length))) 0
        have hpad_len : ∀ ω, (padZ ω).length = 2 * totalVerts := fun ω => by simp [padZ, ext.T'.hlen]; omega
        have htake_pad : ∀ ω, (padZ ω).take (2 * (nOld + st.U.length)) = ext.T'.Z ω := fun ω => by
          dsimp only [padZ]
          rw [List.take_append_of_le_length (by rw [ext.T'.hlen]), List.take_of_length_le (by rw [ext.T'.hlen])]
        have htake_old : ∀ ω, (padZ ω).take (2 * nOld) = (ext.T'.Z ω).take (2 * nOld) := fun ω => by
          have h1 : (padZ ω).take (2 * nOld) = ((padZ ω).take (2 * (nOld + st.U.length))).take (2 * nOld) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [h1, htake_pad]
        have hdrop_new : ∀ ω, ((padZ ω).take (2 * (nOld + st.U.length))).drop (2 * nOld) = (ext.T'.Z ω).drop (2 * nOld) := fun ω => by
          rw [htake_pad]
        have hzt_all : ∀ row ∈ vertsSub (2 * totalVerts) (List.range (nOld + st.U.length)),
            ∀ (i : Nat), 2 * (nOld + st.U.length) ≤ i → ∀ (hi : i < row.length), row[i]'hi = 0 := by
          intro row hrow; simp only [vertsSub, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hrow
          rcases hrow with ⟨v, hv, rfl | rfl⟩ <;> exact unitVec_zero_tail (by rw [List.mem_range] at hv; omega)
        have hzt_old : ∀ row ∈ vertsSub (2 * totalVerts) (List.range nOld),
            ∀ (i : Nat), 2 * (nOld + st.U.length) ≤ i → ∀ (hi : i < row.length), row[i]'hi = 0 := by
          intro row hrow; simp only [vertsSub, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hrow
          rcases hrow with ⟨v, hv, rfl | rfl⟩ <;> exact unitVec_zero_tail (by rw [List.mem_range] at hv; omega)
        have hzt_new : ∀ row ∈ vertsSub (2 * totalVerts) ((List.range st.U.length).map (nOld + ·)),
            ∀ (i : Nat), 2 * (nOld + st.U.length) ≤ i → ∀ (hi : i < row.length), row[i]'hi = 0 := by
          intro row hrow; simp only [vertsSub, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hrow
          rcases hrow with ⟨v, hv, rfl | rfl⟩
          · exact unitVec_zero_tail (by simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨k, hk, rfl⟩; omega)
          · exact unitVec_zero_tail (by simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨k, hk, rfl⟩; omega)
        have hzt_V : ∀ row ∈ condSub (2 * totalVerts) st.V,
            ∀ (i : Nat), 2 * (nOld + st.U.length) ≤ i → ∀ (hi : i < row.length), row[i]'hi = 0 := by
          intro row hrow; simp only [condSub, List.mem_map] at hrow
          rcases hrow with ⟨p, hp, rfl⟩
          exact slopeVec_zero_tail (by have := hV_lt p hp; omega)
        have hcond_same : ∀ ω, evalSub (condSub (2 * totalVerts) st.V) (ext.T'.Z ω) =
            evalSub (condSub (2 * (nOld + st.U.length)) st.V) (ext.T'.Z ω) := by
          intro ω; simp only [evalSub, condSub, List.map_map]
          refine List.map_congr_left fun p hp => ?_
          have h1 : slopeVec (2 * totalVerts) p.1 p.2.1 p.2.2 =
              slopeVec (2 * (nOld + st.U.length)) p.1 p.2.1 p.2.2 ++
                List.replicate (2 * (totalVerts - (nOld + st.U.length))) 0 := by
            have := slopeVec_split (n := nOld + st.U.length) (m := totalVerts - (nOld + st.U.length))
              (vtx := p.1) (by have := hV_lt p hp; omega) p.2.1 p.2.2
            simpa [Nat.add_sub_of_le (show nOld + st.U.length ≤ totalVerts by omega)] using this
          simp only [Function.comp_apply, h1]
          have hlen_l : (slopeVec (2 * (nOld + st.U.length)) p.1 p.2.1 p.2.2).length = (ext.T'.Z ω).length := by
            simp [slopeVec, ext.T'.hlen, nOld]
          clear h1
          have hev_app : ∀ (v t : Vec) (z : List G), v.length = z.length → evalVec (v ++ t) z = evalVec v z := by
            intro v t z hvz
            induction v generalizing z with
            | nil => cases z with | nil => cases t <;> simp [evalVec] | cons _ _ => simp at hvz
            | cons c cs ihv =>
              cases z with | nil => simp at hvz | cons g gs =>
                simp only [List.length_cons, Nat.succ.injEq] at hvz
                simp only [List.cons_append, evalVec, ihv gs hvz]
          exact hev_app _ _ _ hlen_l
        have hT1 : H ext.T'.μ (fun ω => evalSub (vertsSub (2 * totalVerts) (List.range (nOld + st.U.length))) (ext.T'.Z ω)) =
            H ext.T'.μ ext.T'.Z := by
          apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
          rw [← evalSub_take_of_zero_tail _ (ext.T'.Z ω₁) _ (fun v hv i hi1 hi2 => hzt_all v hv i (by rw [ext.T'.hlen] at hi1; exact hi1) hi2),
              ← evalSub_take_of_zero_tail _ (ext.T'.Z ω₂) _ (fun v hv i hi1 hi2 => hzt_all v hv i (by rw [ext.T'.hlen] at hi1; exact hi1) hi2)]
          simpa [htake_pad] using evalSub_vertsSub_eq_partition (2 * totalVerts) (nOld + st.U.length) (by omega)
            (padZ ω₁) (padZ ω₂) (hpad_len ω₁) (hpad_len ω₂)
        have hT2 : H ext.T'.μ (fun ω => evalSub (condSub (2 * totalVerts) st.V) (ext.T'.Z ω)) =
            H ext.T'.μ (fun ω => evalSub (condSub (2 * (nOld + st.U.length)) st.V) (ext.T'.Z ω)) := by
          congr 1; funext ω; exact hcond_same ω
        have hT3 : H ext.T'.μ (fun ω => evalSub (vertsSub (2 * totalVerts) (List.range nOld)) (ext.T'.Z ω)) =
            H ext.T'.μ (fun ω => (ext.T'.Z ω).take (2 * nOld)) := by
          apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
          rw [← evalSub_take_of_zero_tail _ (ext.T'.Z ω₁) _ (fun v hv i hi1 hi2 => hzt_old v hv i (by rw [ext.T'.hlen] at hi1; exact hi1) hi2),
              ← evalSub_take_of_zero_tail _ (ext.T'.Z ω₂) _ (fun v hv i hi1 hi2 => hzt_old v hv i (by rw [ext.T'.hlen] at hi1; exact hi1) hi2)]
          simpa [htake_old] using evalSub_vertsSub_eq_partition (2 * totalVerts) nOld (by omega)
            (padZ ω₁) (padZ ω₂) (hpad_len ω₁) (hpad_len ω₂)
        have hT4 : H ext.T'.μ (fun ω => evalSub (vertsSub (2 * totalVerts) ((List.range st.U.length).map (nOld + ·)) ++
              condSub (2 * totalVerts) st.V) (ext.T'.Z ω)) =
            H ext.T'.μ (fun ω => ((ext.T'.Z ω).drop (2 * nOld), evalSub (condSub (2 * (nOld + st.U.length)) st.V) (ext.T'.Z ω))) := by
          apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
          have happ : ∀ ω, evalSub (vertsSub (2 * totalVerts) ((List.range st.U.length).map (nOld + ·)) ++
              condSub (2 * totalVerts) st.V) (ext.T'.Z ω) =
              evalSub (vertsSub (2 * totalVerts) ((List.range st.U.length).map (nOld + ·))) (ext.T'.Z ω) ++
              evalSub (condSub (2 * totalVerts) st.V) (ext.T'.Z ω) := fun ω => List.map_append
          have happ_inj : ∀ {a b c d : List G}, a.length = c.length → (a ++ b = c ++ d ↔ a = c ∧ b = d) :=
            fun h => ⟨fun he => List.append_inj he h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
          rw [happ, happ, happ_inj (by simp [evalSub]), hcond_same ω₁, hcond_same ω₂]
          rw [← evalSub_take_of_zero_tail _ (ext.T'.Z ω₁) _ (fun v hv i hi1 hi2 => hzt_new v hv i (by rw [ext.T'.hlen] at hi1; exact hi1) hi2),
              ← evalSub_take_of_zero_tail _ (ext.T'.Z ω₂) _ (fun v hv i hi1 hi2 => hzt_new v hv i (by rw [ext.T'.hlen] at hi1; exact hi1) hi2)]
          rw [evalSub_vertsSub_shift_eq_partition (2 * totalVerts) nOld st.U.length (by omega)
            (padZ ω₁) (padZ ω₂) (hpad_len ω₁) (hpad_len ω₂), hdrop_new, hdrop_new, Prod.mk.injEq]
        rw [hT1, hT2, hT3, hT4]
        exact ext.ci_eq
    have hcopy_ext : ∀ (idx : Nat) (hidx : idx < (steps ++ [st]).length) (srcVecs : List Vec),
        let s := (steps ++ [st])[idx]
        let oldN := stepStartVert (steps ++ [st]) idx
        (∀ v ∈ srcVecs, v.length = 2 * totalVerts ∧ vecSupportedOnU s.U v = true) →
        H ext.T'.μ (fun ω => evalSub srcVecs (ext.T'.Z ω)) =
        H ext.T'.μ (fun ω => evalSub (remapSubOnU totalVerts oldN s.U srcVecs) (ext.T'.Z ω)) := by
      intro idx hidx srcVecs
      dsimp only
      intro hsrc
      simp only [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < steps.length
      · have hst_eq : (steps ++ [st])[idx]'(by simp; omega) = steps[idx] := List.getElem_append_left hlt
        have hold_eq : stepStartVert (steps ++ [st]) idx = stepStartVert steps idx := stepStartVert_append_lt steps st hlt
        rw [hst_eq] at hsrc ⊢; rw [hold_eq]
        have hbound : stepStartVert steps idx + steps[idx].U.length ≤ nOld := by
          unfold stepStartVert nOld countRootVerts
          have htake_eq : steps.take (idx + 1) = steps.take idx ++ [steps[idx]] := List.take_succ_eq_append_getElem hlt
          have hsplit_s : steps = steps.take (idx + 1) ++ steps.drop (idx + 1) := (List.take_append_drop _ _).symm
          have hmono : ∀ (l : List CopyStep) (a : Nat), a ≤ l.foldl (fun acc x => acc + x.U.length) a := by
            intro l; induction l with
            | nil => intro a; exact le_refl _
            | cons x xs ihx => intro a; simp only [List.foldl_cons]; exact le_trans (by omega) (ihx _)
          conv_rhs => rw [hsplit_s, List.foldl_append, htake_eq, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]; exact hmono _ _
        have hU_prev : ∀ u ∈ steps[idx].U, u < nOld := by
          have hsub_val : checkStepsValid 1 (steps.take (idx + 1)) = true := by
            have hsp : steps = steps.take (idx + 1) ++ steps.drop (idx + 1) := (List.take_append_drop _ _).symm
            have hchk_app : ∀ (c : Nat) (l₁ l₂ : List CopyStep),
                checkStepsValid c (l₁ ++ l₂) = true → checkStepsValid c l₁ = true := by
              intro c l₁; induction l₁ generalizing c with
              | nil => intros; rfl
              | cons x xs ihx =>
                intro l₂ h; simp only [List.cons_append, checkStepsValid, Bool.and_eq_true] at h ⊢
                exact ⟨h.1, ihx _ l₂ h.2⟩
            exact hchk_app 1 (steps.take (idx + 1)) (steps.drop (idx + 1)) (hsp ▸ hsteps_val)
          rw [List.take_succ_eq_append_getElem hlt, checkStepsValid_append_singleton] at hsub_val
          intro u hu
          have h1 := hsub_val.2.2.1 u hu
          have h2 : 1 + (steps.take idx).foldl (fun acc x => acc + x.U.length) 0 = stepStartVert steps idx :=
            (countRootVerts_eq_one_add (steps.take idx)).symm
          omega
        rw [hlift_H srcVecs (fun v hv => vecSupportedOnU_zero_tail (fun u hu => by have := hU_prev u hu; omega) (hsrc v hv).2),
            hlift_H (remapSubOnU totalVerts (stepStartVert steps idx) steps[idx].U srcVecs) (fun v hv => by
              simp only [remapSubOnU, List.mem_map] at hv
              rcases hv with ⟨v0, _, rfl⟩
              exact remapVecOnU_zero_tail (by omega) v0)]
        exact prev.hstep_copy idx hlt srcVecs hsrc
      · have hidx_eq : idx = steps.length := by omega
        subst hidx_eq
        have hst_eq : (steps ++ [st])[steps.length]'(by simp) = st := by simp
        have hold_eq : stepStartVert (steps ++ [st]) steps.length = nOld := stepStartVert_append_last steps st
        rw [hst_eq] at hsrc ⊢; rw [hold_eq]
        rw [hlift_H srcVecs (fun v hv => vecSupportedOnU_zero_tail (fun u hu => by have := hU_lt u hu; omega) (hsrc v hv).2)]
        let fDrop : List G → List G := fun d =>
          evalSub (remapSubOnU totalVerts nOld st.U srcVecs)
            (List.replicate (2 * nOld) 0 ++ d ++ List.replicate (2 * (totalVerts - (nOld + st.U.length))) 0)
        have hR_eq : ∀ ω, evalSub (remapSubOnU totalVerts nOld st.U srcVecs) (ext.T'.Z ω) =
            fDrop ((ext.T'.Z ω).drop (2 * nOld)) := by
          intro ω
          unfold fDrop evalSub remapSubOnU
          simp only [List.map_map]
          refine List.map_congr_left fun v hv => ?_
          simp only [Function.comp_apply]
          have hzt := remapVecOnU_zero_tail (len := 2 * totalVerts) (oldN := nOld) (U := st.U)
            (k := 2 * (nOld + st.U.length)) (le_refl _) v
          have h1 : evalVec (remapVecOnU (2 * totalVerts) nOld st.U v) (ext.T'.Z ω) =
              evalVec (remapVecOnU (2 * totalVerts) nOld st.U v)
                ((ext.T'.Z ω).take (2 * nOld) ++ (ext.T'.Z ω).drop (2 * nOld) ++
                  List.replicate (2 * (totalVerts - (nOld + st.U.length))) 0) := by
            rw [List.take_append_drop]
            exact (evalVec_take_of_zero_tail _ (ext.T'.Z ω) _ (fun i hi1 hi2 => hzt i (by rw [ext.T'.hlen] at hi1; exact hi1) hi2)).symm
          rw [h1]
          have hl1 : ((ext.T'.Z ω).take (2 * nOld) ++ (ext.T'.Z ω).drop (2 * nOld) ++
              List.replicate (2 * (totalVerts - (nOld + st.U.length))) 0).length = 2 * totalVerts := by
            simp [ext.T'.hlen]; omega
          have hl2 : (List.replicate (2 * nOld) (0 : G) ++ (ext.T'.Z ω).drop (2 * nOld) ++
              List.replicate (2 * (totalVerts - (nOld + st.U.length))) 0).length = 2 * totalVerts := by
            simp [ext.T'.hlen]; omega
          rw [evalVec_eq_sum_getElem _ _ (by rw [hl1]; simp [remapVecOnU]),
              evalVec_eq_sum_getElem _ _ (by rw [hl2]; simp [remapVecOnU])]
          let e : Fin ((ext.T'.Z ω).take (2 * nOld) ++ (ext.T'.Z ω).drop (2 * nOld) ++
              List.replicate (2 * (totalVerts - (nOld + st.U.length))) 0).length ≃
              Fin (List.replicate (2 * nOld) (0 : G) ++ (ext.T'.Z ω).drop (2 * nOld) ++
              List.replicate (2 * (totalVerts - (nOld + st.U.length))) 0).length :=
            finCongr (hl1.trans hl2.symm)
          refine Finset.sum_equiv e (by simp) fun i _ => ?_
          simp only [e, finCongr_apply, Fin.val_cast]
          by_cases hrange : 2 * nOld ≤ i.1 ∧ i.1 < 2 * (nOld + st.U.length)
          · congr 1
            have hlt_a1 : i.1 < ((ext.T'.Z ω).take (2 * nOld) ++ (ext.T'.Z ω).drop (2 * nOld)).length := by
              simp [ext.T'.hlen]; omega
            have hlt_a2 : i.1 < (List.replicate (2 * nOld) (0 : G) ++ (ext.T'.Z ω).drop (2 * nOld)).length := by
              simp [ext.T'.hlen]; omega
            rw [List.getElem_append_left hlt_a1, List.getElem_append_left hlt_a2,
                List.getElem_append_right (by simp [ext.T'.hlen]; omega),
                List.getElem_append_right (by simp; omega)]
            congr 1; simp [ext.T'.hlen]
            omega
          · have h0 : (remapVecOnU (2 * totalVerts) nOld st.U v)[i.1]'(by simp [remapVecOnU]; omega) = 0 := by
              simp only [remapVecOnU, List.getElem_map, List.getElem_range]
              have hbf : (2 * nOld ≤ i.1 && i.1 < 2 * (nOld + st.U.length)) = false := by simp; omega
              simp [hbf]
            simp [h0]
        have hlaw_drop := sameLaw_comp ext.sameLaw_new fDrop
        have hR_H : H ext.T'.μ (fun ω => evalSub (remapSubOnU totalVerts nOld st.U srcVecs) (ext.T'.Z ω)) =
            H prev.T.μ (fun ω => fDrop (flattenPairs (st.U.map (fun u => ((prev.T.Z ω).getD (2 * u) 0, (prev.T.Z ω).getD (2 * u + 1) 0))))) := by
          have heq1 : (fun ω => evalSub (remapSubOnU totalVerts nOld st.U srcVecs) (ext.T'.Z ω)) =
              fDrop ∘ (fun ω => (ext.T'.Z ω).drop (2 * nOld)) := funext hR_eq
          rw [heq1]
          exact H_eq_of_same_law hlaw_drop
        rw [hR_H]
        congr 1; funext ω
        unfold fDrop evalSub remapSubOnU
        simp only [List.map_map]
        refine List.map_congr_left fun v hv => ?_
        simp only [Function.comp_apply]
        have hzt_v := vecSupportedOnU_zero_tail (k := 2 * nOld) (fun u hu => by have := hU_lt u hu; omega) (hsrc v hv).2
        have hmatch : ∀ (k : Nat) (hk : k < st.U.length),
            (flattenPairs (st.U.map (fun u => ((prev.T.Z ω).getD (2 * u) 0, (prev.T.Z ω).getD (2 * u + 1) 0))))[2 * k]'(by rw [length_flattenPairs, List.length_map]; omega) =
              (prev.T.Z ω ++ List.replicate (2 * (totalVerts - nOld)) 0)[2 * st.U[k]]'(by
                have := hU_lt st.U[k] (List.getElem_mem hk); simp [prev.T.hlen]; omega) ∧
            (flattenPairs (st.U.map (fun u => ((prev.T.Z ω).getD (2 * u) 0, (prev.T.Z ω).getD (2 * u + 1) 0))))[2 * k + 1]'(by rw [length_flattenPairs, List.length_map]; omega) =
              (prev.T.Z ω ++ List.replicate (2 * (totalVerts - nOld)) 0)[2 * st.U[k] + 1]'(by
                have := hU_lt st.U[k] (List.getElem_mem hk); simp [prev.T.hlen]; omega) := by
          intro k hk
          have hu_lt := hU_lt st.U[k] (List.getElem_mem hk)
          have hfk : k < (st.U.map (fun u => ((prev.T.Z ω).getD (2 * u) 0, (prev.T.Z ω).getD (2 * u + 1) 0))).length := by simp [hk]
          rw [getElem_flattenPairs_even _ k hfk, getElem_flattenPairs_odd _ k hfk]
          simp only [List.getElem_map, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show 2 * st.U[k] < (prev.T.Z ω).length by rw [prev.T.hlen]; omega),
            List.getElem?_eq_getElem (show 2 * st.U[k] + 1 < (prev.T.Z ω).length by rw [prev.T.hlen]; omega),
            Option.getD_some, List.getElem_append_left (show 2 * st.U[k] < (prev.T.Z ω).length by rw [prev.T.hlen]; omega),
            List.getElem_append_left (show 2 * st.U[k] + 1 < (prev.T.Z ω).length by rw [prev.T.hlen]; omega),
            and_self]
        rw [evalVec_remapVecOnU totalVerts nOld st.U hU_lt hU_nd (by omega) v (hsrc v hv).1 (hsrc v hv).2
          _ (by simp) _ (by rw [length_flattenPairs, List.length_map]) _ (by simp)
          (prev.T.Z ω ++ List.replicate (2 * (totalVerts - nOld)) 0) (by simp [prev.T.hlen]; omega) hmatch]
        exact (evalVec_take_of_zero_tail v (prev.T.Z ω) _ (fun i hi1 hi2 => hzt_v i (by rw [prev.T.hlen] at hi1; exact hi1) hi2)).symm
    have htrans : ∀ (P : ∀ m, DiffInjTower G μ₀ X₀ Y₀ m → Prop),
        P (nOld + st.U.length) ext.T' → P nNew hcast_T :=
      fun P hP => cast_tower_prop hnNew.symm ext.T' P hP
    exact
      { T := hcast_T
        hrels_len := htrans (fun m T => ∀ r ∈ buildTowerRelsAux 1 totalVerts [] (steps ++ [st]),
            r.length = 2 * totalVerts ∧
            (∀ (i : Nat), 2 * m ≤ i → ∀ (hi : i < r.length), r[i]'hi = 0) ∧
            (∀ ω, 0 < T.μ.p ω → evalVec r (T.Z ω) = 0)) hrels_ext
        hstep_ci := htrans (fun _ T => ∀ (idx : Nat) (hidx : idx < (steps ++ [st]).length),
            let s := (steps ++ [st])[idx]
            let oldN := stepStartVert (steps ++ [st]) idx
            let newN := oldN + s.U.length
            H T.μ (fun ω => evalSub (vertsSub (2 * totalVerts) (List.range newN)) (T.Z ω)) +
            H T.μ (fun ω => evalSub (condSub (2 * totalVerts) s.V) (T.Z ω)) =
            H T.μ (fun ω => evalSub (vertsSub (2 * totalVerts) (List.range oldN)) (T.Z ω)) +
            H T.μ (fun ω => evalSub (vertsSub (2 * totalVerts) ((List.range s.U.length).map (oldN + ·)) ++
                                      condSub (2 * totalVerts) s.V) (T.Z ω))) hci_ext
        hstep_copy := htrans (fun _ T => ∀ (idx : Nat) (hidx : idx < (steps ++ [st]).length) (srcVecs : List Vec),
            let s := (steps ++ [st])[idx]
            let oldN := stepStartVert (steps ++ [st]) idx
            (∀ v ∈ srcVecs, v.length = 2 * totalVerts ∧ vecSupportedOnU s.U v = true) →
            H T.μ (fun ω => evalSub srcVecs (T.Z ω)) =
            H T.μ (fun ω => evalSub (remapSubOnU totalVerts oldN s.U srcVecs) (T.Z ω))) hcopy_ext }


structure PageTowerBundle (G : Type) [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    (μ₀ : FinProb Ω₀) (X₀ Y₀ : Ω₀ → G) (rootSteps : List CopyStep)
    (Troot : DiffInjTower G μ₀ X₀ Y₀ (countRootVerts rootSteps))
    (pV : List (Nat × Int × Int)) where
  T : DiffInjTower G μ₀ X₀ Y₀ (2 * countRootVerts rootSteps)
  hrels : ∀ r ∈ buildPageRels rootSteps (countRootVerts rootSteps) pV,
    ∀ ω, 0 < T.μ.p ω → evalVec r (T.Z ω) = 0
  hlift0 : ∀ rows : List Vec, (∀ v ∈ rows, v.length = 2 * countRootVerts rootSteps) →
    HT T (rows.map (padRight (4 * countRootVerts rootSteps))) = HT Troot rows
  hlift1 : ∀ rows : List Vec, (∀ v ∈ rows, v.length = 2 * countRootVerts rootSteps) →
    HT T (rows.map (padLeft (2 * countRootVerts rootSteps))) = HT Troot rows
  hci :
    let nRoot := countRootVerts rootSteps
    HT T (vertsSub (4 * nRoot) (List.range (2 * nRoot))) +
    HT T (condSub (4 * nRoot) pV) =
    HT T (vertsSub (4 * nRoot) (List.range nRoot)) +
    HT T (vertsSub (4 * nRoot) ((List.range nRoot).map (nRoot + ·)) ++ condSub (4 * nRoot) pV)

noncomputable def buildPageTowerBundle {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G} {rootSteps : List CopyStep}
    (rootB : RootTowerBundle G μ₀ X₀ Y₀ rootSteps (countRootVerts rootSteps))
    (pV : List (Nat × Int × Int)) (hpV : ∀ p ∈ pV, p.1 < countRootVerts rootSteps) :
    PageTowerBundle G μ₀ X₀ Y₀ rootSteps rootB.T pV := by
  let nRoot := countRootVerts rootSteps
  let stPage : CopyStep := ⟨List.range nRoot, pV⟩
  have hU_lt : ∀ u ∈ stPage.U, u < nRoot := fun u hu => List.mem_range.mp hu
  let ext := extendTower rootB.T stPage hU_lt hpV
  have hn2 : 2 * nRoot = nRoot + stPage.U.length := by simp [stPage]; omega
  let Tpage : DiffInjTower G μ₀ X₀ Y₀ (2 * nRoot) := hn2.symm ▸ ext.T'
  have hTpage_eq : ∀ (P : ∀ m, DiffInjTower G μ₀ X₀ Y₀ m → Prop),
      P (nRoot + stPage.U.length) ext.T' → P (2 * nRoot) Tpage :=
    fun P h => cast_tower_prop hn2.symm ext.T' P h
  have hflat_id : ∀ ω, flattenPairs (stPage.U.map (fun u => ((rootB.T.Z ω).getD (2 * u) 0, (rootB.T.Z ω).getD (2 * u + 1) 0))) =
      rootB.T.Z ω := fun ω => flattenPairs_range (rootB.T.Z ω) nRoot (rootB.T.hlen ω)
  have hsame_new_id : SameLaw ext.T'.μ (fun ω => (ext.T'.Z ω).drop (2 * nRoot)) rootB.T.μ rootB.T.Z := by
    have h := ext.sameLaw_new
    have heq : (fun ω => flattenPairs (stPage.U.map (fun u => ((rootB.T.Z ω).getD (2 * u) 0, (rootB.T.Z ω).getD (2 * u + 1) 0)))) =
        rootB.T.Z := funext hflat_id
    rwa [heq] at h
  have hrels_ext : ∀ r ∈ buildPageRels rootSteps nRoot pV,
      ∀ ω, 0 < ext.T'.μ.p ω → evalVec r (ext.T'.Z ω) = 0 := by
    intro r hr ω hpos
    unfold buildPageRels at hr
    simp only [List.mem_append, List.mem_map] at hr
    have hlen_ext : (ext.T'.Z ω).length = 2 * (nRoot + stPage.U.length) := ext.T'.hlen ω
    have hlen_4 : (ext.T'.Z ω).length = 4 * nRoot := by simp [stPage] at hlen_ext; omega
    have htake_len : ((ext.T'.Z ω).take (2 * nRoot)).length = 2 * nRoot := by simp [hlen_4]
    have hdrop_len : ((ext.T'.Z ω).drop (2 * nRoot)).length = 2 * nRoot := by simp [hlen_4]; omega
    rcases hr with (⟨r0, hr0, rfl⟩ | ⟨r0, hr0, rfl⟩) | ⟨⟨v, a, b⟩, hv_mem, rfl⟩
    ·
      obtain ⟨hr0_len, _, hr0_van⟩ := rootB.hrels_len r0 hr0
      obtain ⟨ω₁, hω₁_pos, htake⟩ := ext.supp_old ω hpos
      rw [← List.take_append_drop (2 * nRoot) (ext.T'.Z ω)]
      unfold padRight
      have hsub_len : 2 * (2 * nRoot) - r0.length = ((ext.T'.Z ω).drop (2 * nRoot)).length := by omega
      rw [hsub_len, evalVec_padRight r0 _ _ (by omega), htake]
      exact hr0_van ω₁ hω₁_pos
    ·
      obtain ⟨_, _, hr0_van⟩ := rootB.hrels_len r0 hr0
      obtain ⟨ω₂, hω₂_pos, hdrop, _⟩ := ext.supp_new ω hpos
      rw [← List.take_append_drop (2 * nRoot) (ext.T'.Z ω)]
      unfold padLeft
      have hpl := evalVec_padLeft r0 ((ext.T'.Z ω).take (2 * nRoot)) ((ext.T'.Z ω).drop (2 * nRoot))
      rw [htake_len] at hpl
      rw [hpl, hdrop, hflat_id ω₂]
      exact hr0_van ω₂ hω₂_pos
    ·
      obtain ⟨ω₂, _, hdrop, hcond⟩ := ext.supp_new ω hpos
      have hv_lt : v < nRoot := hpV (v, a, b) hv_mem
      have hsr := evalVec_stepRelVec (ext.T'.Z ω) v (nRoot + v) a b (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have hsr' : evalVec (stepRelVec (2 * (2 * nRoot)) v (nRoot + v) a b) (ext.T'.Z ω) =
          (a • (ext.T'.Z ω)[2 * (nRoot + v)]'(by omega) + b • (ext.T'.Z ω)[2 * (nRoot + v) + 1]'(by omega)) -
          (a • (ext.T'.Z ω)[2 * v]'(by omega) + b • (ext.T'.Z ω)[2 * v + 1]'(by omega)) := by
        simpa [hlen_4, show 2 * (2 * nRoot) = 4 * nRoot by omega] using hsr
      rw [hsr']
      have hget_eq : ∀ {l₁ l₂ : List G} (heq : l₁ = l₂) (idx : Nat) (h1 : idx < l₁.length),
          l₁[idx]'h1 = l₂[idx]'(heq ▸ h1) := by intro l₁ l₂ heq idx h1; subst heq; rfl
      have hdrop_eq : (ext.T'.Z ω).drop (2 * nRoot) = rootB.T.Z ω₂ := hdrop.trans (hflat_id ω₂)
      have hnv0 : (ext.T'.Z ω)[2 * (nRoot + v)]'(by omega) = (rootB.T.Z ω₂)[2 * v]'(by rw [rootB.T.hlen]; omega) := by
        have h1 : (ext.T'.Z ω)[2 * (nRoot + v)]'(by omega) = ((ext.T'.Z ω).drop (2 * nRoot))[2 * v]'(by omega) := by
          simp [List.getElem_drop]; congr 1; omega
        rw [h1, hget_eq hdrop_eq]
      have hnv1 : (ext.T'.Z ω)[2 * (nRoot + v) + 1]'(by omega) = (rootB.T.Z ω₂)[2 * v + 1]'(by rw [rootB.T.hlen]; omega) := by
        have h1 : (ext.T'.Z ω)[2 * (nRoot + v) + 1]'(by omega) = ((ext.T'.Z ω).drop (2 * nRoot))[2 * v + 1]'(by omega) := by
          simp [List.getElem_drop]; congr 1; omega
        rw [h1, hget_eq hdrop_eq]
      have hv0 : (ext.T'.Z ω)[2 * v]'(by omega) = ((ext.T'.Z ω).take (2 * nRoot))[2 * v]'(by omega) := by simp
      have hv1 : (ext.T'.Z ω)[2 * v + 1]'(by omega) = ((ext.T'.Z ω).take (2 * nRoot))[2 * v + 1]'(by omega) := by simp
      obtain ⟨j, hj, hVj⟩ := List.getElem_of_mem hv_mem
      have hc_j := congrArg (fun l => l[j]?) hcond
      simp only [stPage, evalSub, condSub, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, hVj, Option.some.injEq] at hc_j
      have he1 := evalVec_slopeVec ((ext.T'.Z ω).take (2 * nRoot)) v a b (by omega) (by omega)
      have he2 := evalVec_slopeVec (rootB.T.Z ω₂) v a b (by rw [rootB.T.hlen]; omega) (by rw [rootB.T.hlen]; omega)
      rw [htake_len] at he1; rw [rootB.T.hlen ω₂] at he2
      have heq_ab : a • ((ext.T'.Z ω).take (2 * nRoot))[2 * v]'(by omega) +
          b • ((ext.T'.Z ω).take (2 * nRoot))[2 * v + 1]'(by omega) =
          a • (rootB.T.Z ω₂)[2 * v]'(by rw [rootB.T.hlen]; omega) +
          b • (rootB.T.Z ω₂)[2 * v + 1]'(by rw [rootB.T.hlen]; omega) := by
        rw [← he1, ← he2]; exact hc_j
      rw [hnv0, hnv1, hv0, hv1, heq_ab, sub_self]
  have hlift0_ext : ∀ rows : List Vec, (∀ v ∈ rows, v.length = 2 * nRoot) →
      HT ext.T' (rows.map (padRight (4 * nRoot))) = HT rootB.T rows := by
    intro rows hlen_r
    unfold HT
    have heq_f : (fun ω => evalSub (rows.map (padRight (4 * nRoot))) (ext.T'.Z ω)) =
        (fun l => evalSub rows l) ∘ (fun ω => (ext.T'.Z ω).take (2 * nRoot)) := by
      funext ω
      simp only [Function.comp_apply, evalSub, List.map_map]
      refine List.map_congr_left fun v hv => ?_
      simp only [Function.comp_apply, padRight]
      have hlen_ext : (ext.T'.Z ω).length = 4 * nRoot := by
        have := ext.T'.hlen ω; simp [stPage] at this; omega
      have hdrop_l : ((ext.T'.Z ω).drop (2 * nRoot)).length = 2 * nRoot := by simp [hlen_ext]; omega
      have htake_l : ((ext.T'.Z ω).take (2 * nRoot)).length = 2 * nRoot := by simp [hlen_ext]
      have hpr := evalVec_padRight v ((ext.T'.Z ω).take (2 * nRoot)) ((ext.T'.Z ω).drop (2 * nRoot))
        (by rw [hlen_r v hv, htake_l])
      rw [List.take_append_drop, hdrop_l] at hpr
      rw [show 4 * nRoot - v.length = 2 * nRoot by rw [hlen_r v hv]; omega]
      exact hpr
    rw [heq_f]
    exact H_eq_of_same_law (sameLaw_comp ext.sameLaw_old (fun l => evalSub rows l))
  have hlift1_ext : ∀ rows : List Vec, (∀ v ∈ rows, v.length = 2 * nRoot) →
      HT ext.T' (rows.map (padLeft (2 * nRoot))) = HT rootB.T rows := by
    intro rows hlen_r
    unfold HT
    have heq_f : (fun ω => evalSub (rows.map (padLeft (2 * nRoot))) (ext.T'.Z ω)) =
        (fun l => evalSub rows l) ∘ (fun ω => (ext.T'.Z ω).drop (2 * nRoot)) := by
      funext ω
      simp only [Function.comp_apply, evalSub, List.map_map]
      refine List.map_congr_left fun v hv => ?_
      simp only [Function.comp_apply, padLeft]
      have hlen_ext : (ext.T'.Z ω).length = 4 * nRoot := by
        have := ext.T'.hlen ω; simp [stPage] at this; omega
      have htake_l : ((ext.T'.Z ω).take (2 * nRoot)).length = 2 * nRoot := by simp [hlen_ext]
      have hpl := evalVec_padLeft v ((ext.T'.Z ω).take (2 * nRoot)) ((ext.T'.Z ω).drop (2 * nRoot))
      rw [List.take_append_drop, htake_l] at hpl
      exact hpl
    rw [heq_f]
    exact H_eq_of_same_law (sameLaw_comp hsame_new_id (fun l => evalSub rows l))
  have hci_ext :
      HT ext.T' (vertsSub (4 * nRoot) (List.range (2 * nRoot))) +
      HT ext.T' (condSub (4 * nRoot) pV) =
      HT ext.T' (vertsSub (4 * nRoot) (List.range nRoot)) +
      HT ext.T' (vertsSub (4 * nRoot) ((List.range nRoot).map (nRoot + ·)) ++ condSub (4 * nRoot) pV) := by
    have h4eq : 2 * (nRoot + stPage.U.length) = 4 * nRoot := by simp [stPage]; omega
    have hlen4 : ∀ ω, (ext.T'.Z ω).length = 4 * nRoot := fun ω => by rw [ext.T'.hlen ω, h4eq]
    have hT1 : HT ext.T' (vertsSub (4 * nRoot) (List.range (2 * nRoot))) = H ext.T'.μ ext.T'.Z := by
      apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
      have hpart := evalSub_vertsSub_eq_partition (4 * nRoot) (2 * nRoot) (by omega)
        (ext.T'.Z ω₁) (ext.T'.Z ω₂) (hlen4 ω₁) (hlen4 ω₂)
      have ht1 : (ext.T'.Z ω₁).take (2 * (2 * nRoot)) = ext.T'.Z ω₁ :=
        List.take_of_length_le (by rw [hlen4]; omega)
      have ht2 : (ext.T'.Z ω₂).take (2 * (2 * nRoot)) = ext.T'.Z ω₂ :=
        List.take_of_length_le (by rw [hlen4]; omega)
      rw [ht1, ht2] at hpart
      exact hpart
    have hT2 : HT ext.T' (condSub (4 * nRoot) pV) =
        H ext.T'.μ (fun ω => evalSub (condSub (2 * (nRoot + stPage.U.length)) pV) (ext.T'.Z ω)) := by
      unfold HT; rw [h4eq]
    have hT3 : HT ext.T' (vertsSub (4 * nRoot) (List.range nRoot)) =
        H ext.T'.μ (fun ω => (ext.T'.Z ω).take (2 * nRoot)) := by
      apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
      exact evalSub_vertsSub_eq_partition (4 * nRoot) nRoot (by omega)
        (ext.T'.Z ω₁) (ext.T'.Z ω₂) (hlen4 ω₁) (hlen4 ω₂)
    have hT4 : HT ext.T' (vertsSub (4 * nRoot) ((List.range nRoot).map (nRoot + ·)) ++ condSub (4 * nRoot) pV) =
        H ext.T'.μ (fun ω => ((ext.T'.Z ω).drop (2 * nRoot),
          evalSub (condSub (2 * (nRoot + stPage.U.length)) pV) (ext.T'.Z ω))) := by
      apply H_eq_of_same_partition; intro ω₁ ω₂ _ _
      have happ : ∀ ω, evalSub (vertsSub (4 * nRoot) ((List.range nRoot).map (nRoot + ·)) ++ condSub (4 * nRoot) pV) (ext.T'.Z ω) =
          evalSub (vertsSub (4 * nRoot) ((List.range nRoot).map (nRoot + ·))) (ext.T'.Z ω) ++
          evalSub (condSub (4 * nRoot) pV) (ext.T'.Z ω) := fun ω => List.map_append
      have happ_inj : ∀ {a b c d : List G}, a.length = c.length → (a ++ b = c ++ d ↔ a = c ∧ b = d) :=
        fun h => ⟨fun he => List.append_inj he h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
      rw [happ, happ, happ_inj (by simp [evalSub]), h4eq, Prod.mk.injEq]
      have hsh := evalSub_vertsSub_shift_eq_partition (4 * nRoot) nRoot nRoot (by omega)
        (ext.T'.Z ω₁) (ext.T'.Z ω₂) (hlen4 ω₁) (hlen4 ω₂)
      have ht1 : (ext.T'.Z ω₁).take (2 * (nRoot + nRoot)) = ext.T'.Z ω₁ :=
        List.take_of_length_le (by rw [hlen4]; omega)
      have ht2 : (ext.T'.Z ω₂).take (2 * (nRoot + nRoot)) = ext.T'.Z ω₂ :=
        List.take_of_length_le (by rw [hlen4]; omega)
      rw [ht1, ht2] at hsh
      exact Iff.and hsh Iff.rfl
    rw [hT1, hT2, hT3, hT4]
    exact ext.ci_eq
  refine
    { T := Tpage
      hrels := ?_
      hlift0 := ?_
      hlift1 := ?_
      hci := ?_ }
  · exact hTpage_eq (fun _ T => ∀ r ∈ buildPageRels rootSteps nRoot pV, ∀ ω, 0 < T.μ.p ω → evalVec r (T.Z ω) = 0) hrels_ext
  · exact hTpage_eq (fun _ T => ∀ rows : List Vec, (∀ v ∈ rows, v.length = 2 * nRoot) →
      HT T (rows.map (padRight (4 * nRoot))) = HT rootB.T rows) hlift0_ext
  · exact hTpage_eq (fun _ T => ∀ rows : List Vec, (∀ v ∈ rows, v.length = 2 * nRoot) →
      HT T (rows.map (padLeft (2 * nRoot))) = HT rootB.T rows) hlift1_ext
  · exact hTpage_eq (fun _ T =>
      HT T (vertsSub (4 * nRoot) (List.range (2 * nRoot))) + HT T (condSub (4 * nRoot) pV) =
      HT T (vertsSub (4 * nRoot) (List.range nRoot)) +
      HT T (vertsSub (4 * nRoot) ((List.range nRoot).map (nRoot + ·)) ++ condSub (4 * nRoot) pV)) hci_ext


lemma termCoeff_foldl_shift (v : Nat) (terms : List (Nat × Int)) (init : Int) :
    terms.foldl (fun acc (idx, c) => if idx == v then forceInt (acc + c) else acc) init =
      init + termCoeff v terms := by
  unfold termCoeff
  induction terms generalizing init with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨idx, c⟩
    simp only [List.foldl_cons]
    cases h : (idx == v) with
    | true =>
      simp only [↓reduceIte, zero_add]
      rw [forceInt_eq, forceInt_eq, ih (init + c), ih c]; ring
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih init

lemma sum_termCoeff_mul (n : Nat) (terms : List (Nat × Int)) (h : Nat → ℝ)
    (hb : ∀ p ∈ terms, p.1 < n) :
    ∑ v : Fin n, (termCoeff v.1 terms : ℝ) * h v.1 =
      (terms.map (fun p => (p.2 : ℝ) * h p.1)).sum := by
  induction terms with
  | nil => simp [termCoeff]
  | cons p ps ih =>
    rcases p with ⟨idx, c⟩
    have hidx : idx < n := hb (idx, c) (by simp)
    have hterm : ∀ v : Fin n, (termCoeff v.1 ((idx, c) :: ps) : ℝ) * h v.1 =
        (if idx == v.1 then (c : ℝ) * h v.1 else 0) + (termCoeff v.1 ps : ℝ) * h v.1 := by
      intro v
      have hf : termCoeff v.1 ((idx, c) :: ps) = (if idx == v.1 then c else 0) + termCoeff v.1 ps := by
        unfold termCoeff
        simp only [List.foldl_cons]
        cases he : (idx == v.1) with
        | true =>
          simp only [↓reduceIte, zero_add]
          rw [forceInt_eq]
          exact termCoeff_foldl_shift v.1 ps c
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [hf]; cases he : (idx == v.1) with
      | true => simp only [↓reduceIte, Int.cast_add]; ring
      | false => simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib, ih (fun q hq => hb q (by simp [hq]))]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.sum_eq_single ⟨idx, hidx⟩]
    · simp
    · intro b _ hne
      have hbf : (idx == b.1) = false := by simp; intro heq; exact hne (Fin.ext heq.symm)
      simp [hbf]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

lemma foldl_add_shift {α : Type*} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x)]; ring

theorem checkC3bCert_sound {G Ω₀ : Type} [AddCommGroup G] [Fintype Ω₀]
    (μ₀ : FinProb Ω₀) (X₀ Y₀ : Ω₀ → G)
    (hdi₀ : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X₀ ω₁ - Y₀ ω₁ = X₀ ω₂ - Y₀ ω₂ →
      X₀ ω₁ = X₀ ω₂ ∧ Y₀ ω₁ = Y₀ ω₂)
    (cert : C3bCert) (hok : checkC3bCert cert = true) :
    (cert.denom : ℝ) * H μ₀ (fun ω => (X₀ ω, Y₀ ω)) ≤
      (cert.wX : ℝ) * H μ₀ X₀ +
      (cert.wY : ℝ) * H μ₀ Y₀ +
      (cert.wXY : ℝ) * H μ₀ (fun ω => X₀ ω + Y₀ ω) := by
  unfold checkC3bCert checkC3bMeta at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hsteps_val, hpages_val⟩, hobj_ok⟩, hrc_ok⟩, ⟨⟨hwX_b, hwY_b⟩, hwXY_b⟩⟩, heqs_ok⟩, hubs_ok⟩ := hok
  have hwX := beq_iff_eq.mp hwX_b
  have hwY := beq_iff_eq.mp hwY_b
  have hwXY := beq_iff_eq.mp hwXY_b
  set nRoot := countRootVerts cert.rootSteps
  set rels0 := buildTowerRels cert.rootSteps nRoot
  set pageRels := cert.pages.map (buildPageRels cert.rootSteps nRoot)
  have hroot_pos : 0 < nRoot := by rw [show nRoot = countRootVerts cert.rootSteps from rfl, countRootVerts_eq_one_add]; omega
  let rootB := buildRootTowerBundle μ₀ X₀ Y₀ nRoot cert.rootSteps hsteps_val (le_refl nRoot)
  have hrels0 : ∀ r ∈ rels0, ∀ ω, 0 < rootB.T.μ.p ω → evalVec r (rootB.T.Z ω) = 0 :=
    fun r hr => (rootB.hrels_len r hr).2.2
  have hpage_valid : ∀ (pIdx : Nat) (hp : pIdx < cert.pages.length), ∀ p ∈ cert.pages[pIdx], p.1 < nRoot := by
    intro pIdx hp p hp_mem
    have h1 := List.all_eq_true.mp hpages_val cert.pages[pIdx] (List.getElem_mem hp)
    simpa using List.all_eq_true.mp h1 p hp_mem
  let pageB : ∀ (pIdx : Nat) (hp : pIdx < cert.pages.length),
      PageTowerBundle G μ₀ X₀ Y₀ cert.rootSteps rootB.T (cert.pages[pIdx]'hp) :=
    fun pIdx hp => buildPageTowerBundle rootB cert.pages[pIdx] (hpage_valid pIdx hp)
  let hVal : Nat → ℝ := fun idx =>
    match cert.vars[idx]? with
    | none => 0
    | some vs =>
      match vs.page with
      | none => HT rootB.T vs.vecs
      | some pIdx =>
        if hp : pIdx < cert.pages.length then HT (pageB pIdx hp).T vs.vecs else 0
  have hhVal_nonneg : ∀ idx, 0 ≤ hVal idx := by
    intro idx
    cases h1 : cert.vars[idx]? with
    | none => simp only [hVal, h1]; exact le_refl 0
    | some vs =>
      cases h2 : vs.page with
      | none => simp only [hVal, h1, h2]; exact HT_nonneg rootB.T vs.vecs
      | some pIdx =>
        simp only [hVal, h1, h2]
        by_cases hp : pIdx < cert.pages.length
        · simp only [hp, ↓reduceDIte]; exact HT_nonneg (pageB pIdx hp).T vs.vecs
        · simp only [hp, ↓reduceDIte]; exact le_refl 0
  have hslope_eq : ∀ (vtx : Nat) (hv : vtx < nRoot) (a b : Int),
      HT rootB.T [slopeVec (2 * nRoot) vtx a b] = H μ₀ (fun ω => a • X₀ ω + b • Y₀ ω) := by
    intro vtx hv a b
    unfold HT
    have h1 : 2 * vtx < 2 * nRoot := by omega
    have h2 : 2 * vtx + 1 < 2 * nRoot := by omega
    have hcomp := sameLaw_comp (rootB.T.hmarg vtx h1 h2) (fun p : G × G => [a • p.1 + b • p.2])
    have heq1 : (fun ω => evalSub [slopeVec (2 * nRoot) vtx a b] (rootB.T.Z ω)) =
        (fun p : G × G => [a • p.1 + b • p.2]) ∘
          (fun ω => ((rootB.T.Z ω)[2 * vtx]'(rootB.T.hlen ω ▸ h1), (rootB.T.Z ω)[2 * vtx + 1]'(rootB.T.hlen ω ▸ h2))) := by
      funext ω
      simp only [evalSub, List.map_cons, List.map_nil, Function.comp_apply, List.cons.injEq, and_true]
      have hs := evalVec_slopeVec (rootB.T.Z ω) vtx a b (rootB.T.hlen ω ▸ h1) (rootB.T.hlen ω ▸ h2)
      simpa [rootB.T.hlen ω] using hs
    rw [heq1, H_eq_of_same_law hcomp]
    apply H_eq_of_same_partition; intro ω₁ ω₂ _ _; simp
  have hlift_val : ∀ (pIdx : Nat) (hp : pIdx < cert.pages.length) (v : Nat) (vs : VarSpec)
      (useCopy1 : Bool) (b : List Vec),
      cert.vars[v]? = some vs →
      liftVarToPage nRoot vs pIdx useCopy1 = some b →
      HT (pageB pIdx hp).T b = hVal v := by
    intro pIdx hp v vs useCopy1 b hv_eq hl_eq
    dsimp only [hVal]; rw [hv_eq]
    unfold liftVarToPage at hl_eq
    cases hpg : vs.page with
    | some p =>
      simp only [hpg] at hl_eq ⊢
      cases heq : (p == pIdx) with
      | true =>
        simp only [heq, ↓reduceIte, Option.some.injEq] at hl_eq
        have hp_eq : p = pIdx := beq_iff_eq.mp heq
        subst hp_eq hl_eq
        simp [hp]
      | false =>
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at hl_eq; cases hl_eq
    | none =>
      simp only [hpg] at hl_eq ⊢
      cases hall : vs.vecs.all (fun v => v.length == 2 * nRoot) with
      | true =>
        simp only [hall, ↓reduceIte] at hl_eq
        cases useCopy1 with
        | true =>
          simp only [↓reduceIte, Option.some.injEq] at hl_eq; subst hl_eq
          exact (pageB pIdx hp).hlift1 vs.vecs (fun w hw => by simpa using List.all_eq_true.mp hall w hw)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hl_eq; subst hl_eq
          exact (pageB pIdx hp).hlift0 vs.vecs (fun w hw => by simpa using List.all_eq_true.mp hall w hw)
      | false =>
        simp only [hall, Bool.false_eq_true, ↓reduceIte] at hl_eq; cases hl_eq
  have hobj_val : cert.objVar < cert.vars.length ∧ hVal cert.objVar = H μ₀ (fun ω => (X₀ ω, Y₀ ω)) := by
    cases hvo : cert.vars[cert.objVar]? with
    | none => simp [hvo] at hobj_ok
    | some vs =>
      simp only [hvo, Bool.and_eq_true] at hobj_ok
      have hlt : cert.objVar < cert.vars.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hvo; cases hvo
      have hpg : vs.page = none := Option.isNone_iff_eq_none.mp hobj_ok.1
      refine ⟨hlt, ?_⟩
      simp only [hVal, hvo, hpg]
      rw [HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 vs.vecs [unitVec (2 * nRoot) 0, unitVec (2 * nRoot) 1] cert.objEquiv hobj_ok.2]
      unfold HT
      have hcomp := sameLaw_comp (rootB.T.hmarg 0 (by omega) (by omega)) (fun p : G × G => [p.1, p.2])
      have heq1 : (fun ω => evalSub [unitVec (2 * nRoot) 0, unitVec (2 * nRoot) 1] (rootB.T.Z ω)) =
          (fun p : G × G => [p.1, p.2]) ∘
            (fun ω => ((rootB.T.Z ω)[0]'(by rw [rootB.T.hlen]; omega), (rootB.T.Z ω)[1]'(by rw [rootB.T.hlen]; omega))) := by
        funext ω
        simp only [evalSub, List.map_cons, List.map_nil, Function.comp_apply, List.cons.injEq, and_true]
        have hu0 := evalVec_unitVec (rootB.T.Z ω) 0 (by rw [rootB.T.hlen]; omega)
        have hu1 := evalVec_unitVec (rootB.T.Z ω) 1 (by rw [rootB.T.hlen]; omega)
        exact ⟨by simpa [rootB.T.hlen ω] using hu0, by simpa [rootB.T.hlen ω] using hu1⟩
      rw [heq1, H_eq_of_same_law hcomp]
      apply H_eq_of_same_partition; intro ω₁ ω₂ _ _; simp
  have heq_sound : ∀ r : EqRule, checkEqRule cert nRoot rels0 pageRels r = true →
      (∀ p ∈ eqTerms r, p.1 < cert.vars.length) ∧
      ((eqTerms r).map (fun p => (p.2 : ℝ) * hVal p.1)).sum = 0 := by
    intro r hr
    have hlt_of_some : ∀ {idx : Nat} {vs : VarSpec}, cert.vars[idx]? = some vs → idx < cert.vars.length := by
      intro idx vs h; by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; cases h
    cases r with
    | emptyZero v =>
      simp only [checkEqRule] at hr
      cases hv : cert.vars[v]? with
      | none => simp [hv] at hr
      | some vs =>
        simp only [hv, Bool.and_eq_true] at hr
        have hpg : vs.page = none := Option.isNone_iff_eq_none.mp hr.1
        have hemp : vs.vecs = [] := List.isEmpty_iff.mp hr.2
        refine ⟨fun p hp => by simp [eqTerms] at hp; rcases hp with ⟨rfl, _⟩; exact hlt_of_some hv, ?_⟩
        simp [eqTerms, hVal, hv, hpg, hemp, HT_nil]
    | marginal1v vC vO vtx a b ewC ewO =>
      simp only [checkEqRule, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨hvtx, hr⟩ := hr
      cases hvC : cert.vars[vC]? with
      | none => simp [hvC] at hr
      | some vsC =>
        cases hvO : cert.vars[vO]? with
        | none => simp [hvC, hvO] at hr
        | some vsO =>
          simp only [hvC, hvO, Bool.and_eq_true] at hr
          have hpC : vsC.page = none := Option.isNone_iff_eq_none.mp hr.1.1.1
          have hpO : vsO.page = none := Option.isNone_iff_eq_none.mp hr.1.1.2
          refine ⟨fun p hp => by
            simp only [eqTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl; exact hlt_of_some hvO; exact hlt_of_some hvC, ?_⟩
          have hC : hVal vC = H μ₀ (fun ω => a • X₀ ω + b • Y₀ ω) := by
            simp only [hVal, hvC, hpC]; rw [HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ewC hr.1.2]
            exact hslope_eq 0 hroot_pos a b
          have hO : hVal vO = H μ₀ (fun ω => a • X₀ ω + b • Y₀ ω) := by
            simp only [hVal, hvO, hpO]; rw [HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ewO hr.2]
            exact hslope_eq vtx hvtx a b
          simp only [eqTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
            one_mul, neg_mul, add_zero, hC, hO]; ring
    | rootCI stepIdx vAll vV vOld vNewV ewAll ewV ewOld ewNewV =>
      simp only [checkEqRule] at hr
      cases hst : cert.rootSteps[stepIdx]? with
      | none => simp [hst] at hr
      | some st =>
        have hidx_lt : stepIdx < cert.rootSteps.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hst; cases hst
        have hst_eq : cert.rootSteps[stepIdx] = st := by
          rw [List.getElem?_eq_getElem hidx_lt] at hst; exact Option.some.inj hst
        cases hvA : cert.vars[vAll]? with
        | none => simp [hst, hvA] at hr
        | some vsA =>
          cases hvV : cert.vars[vV]? with
          | none => simp [hst, hvA, hvV] at hr
          | some vsV =>
            cases hvO : cert.vars[vOld]? with
            | none => simp [hst, hvA, hvV, hvO] at hr
            | some vsO =>
              cases hvN : cert.vars[vNewV]? with
              | none => simp [hst, hvA, hvV, hvO, hvN] at hr
              | some vsN =>
                simp only [hst, hvA, hvV, hvO, hvN, Bool.and_eq_true] at hr
                obtain ⟨⟨⟨⟨⟨⟨⟨hpA, hpV⟩, hpO⟩, hpN⟩, heA⟩, heV⟩, heO⟩, heN⟩ := hr
                have hpA' := Option.isNone_iff_eq_none.mp hpA
                have hpV' := Option.isNone_iff_eq_none.mp hpV
                have hpO' := Option.isNone_iff_eq_none.mp hpO
                have hpN' := Option.isNone_iff_eq_none.mp hpN
                refine ⟨fun p hp => by
                  simp only [eqTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl | rfl
                  · exact hlt_of_some hvA
                  · exact hlt_of_some hvV
                  · exact hlt_of_some hvO
                  · exact hlt_of_some hvN, ?_⟩
                have hA : hVal vAll = HT rootB.T (vertsSub (2 * nRoot) (List.range (stepStartVert cert.rootSteps stepIdx + st.U.length))) := by
                  simp only [hVal, hvA, hpA']; exact HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ewAll heA
                have hV : hVal vV = HT rootB.T (condSub (2 * nRoot) st.V) := by
                  simp only [hVal, hvV, hpV']; exact HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ewV heV
                have hO : hVal vOld = HT rootB.T (vertsSub (2 * nRoot) (List.range (stepStartVert cert.rootSteps stepIdx))) := by
                  simp only [hVal, hvO, hpO']; exact HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ewOld heO
                have hN : hVal vNewV = HT rootB.T (vertsSub (2 * nRoot) ((List.range st.U.length).map (stepStartVert cert.rootSteps stepIdx + ·)) ++ condSub (2 * nRoot) st.V) := by
                  simp only [hVal, hvN, hpN']; exact HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ewNewV heN
                have hci := rootB.hstep_ci stepIdx hidx_lt
                dsimp only at hci; rw [hst_eq] at hci
                simp only [eqTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
                  one_mul, neg_mul, add_zero, hA, hV, hO, hN]
                unfold HT at *; linarith
    | rootCopyEq stepIdx v1 v2 srcVecs ew1 ew2 =>
      simp only [checkEqRule] at hr
      cases hst : cert.rootSteps[stepIdx]? with
      | none => simp [hst] at hr
      | some st =>
        have hidx_lt : stepIdx < cert.rootSteps.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hst; cases hst
        have hst_eq : cert.rootSteps[stepIdx] = st := by
          rw [List.getElem?_eq_getElem hidx_lt] at hst; exact Option.some.inj hst
        cases hv1 : cert.vars[v1]? with
        | none => simp [hst, hv1] at hr
        | some vs1 =>
          cases hv2 : cert.vars[v2]? with
          | none => simp [hst, hv1, hv2] at hr
          | some vs2 =>
            simp only [hst, hv1, hv2, Bool.and_eq_true] at hr
            obtain ⟨⟨⟨⟨⟨hp1, hp2⟩, _⟩, hsrc_b⟩, he1⟩, he2⟩ := hr
            have hp1' := Option.isNone_iff_eq_none.mp hp1
            have hp2' := Option.isNone_iff_eq_none.mp hp2
            refine ⟨fun p hp => by
              simp only [eqTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl; exact hlt_of_some hv1; exact hlt_of_some hv2, ?_⟩
            have hsrc : ∀ v ∈ srcVecs, v.length = 2 * nRoot ∧ vecSupportedOnU st.U v = true := fun v hv => by
              have := List.all_eq_true.mp hsrc_b v hv
              simpa [Bool.and_eq_true, beq_iff_eq] using this
            have h1 : hVal v1 = HT rootB.T srcVecs := by
              simp only [hVal, hv1, hp1']; exact HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ew1 he1
            have h2 : hVal v2 = HT rootB.T (remapSubOnU nRoot (stepStartVert cert.rootSteps stepIdx) st.U srcVecs) := by
              simp only [hVal, hv2, hp2']; exact HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ew2 he2
            have hcp := rootB.hstep_copy stepIdx hidx_lt srcVecs
            dsimp only at hcp; rw [hst_eq] at hcp
            have hcp' := hcp hsrc
            simp only [eqTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
              one_mul, neg_mul, add_zero, h1, h2]
            unfold HT at *; linarith
    | pageCI pageIdx vAll vV vOld vNewV eAll eV eOld eNewV ewAll ewV ewOld ewNewV =>
      simp only [checkEqRule] at hr
      cases hpV : cert.pages[pageIdx]? with
      | none => simp [hpV] at hr
      | some pV =>
        have hp_lt : pageIdx < cert.pages.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hpV; cases hpV
        have hpV_eq : cert.pages[pageIdx] = pV := by
          rw [List.getElem?_eq_getElem hp_lt] at hpV; exact Option.some.inj hpV
        have hpr_eq : pageRels[pageIdx]? = some (buildPageRels cert.rootSteps nRoot pV) := by
          simp [pageRels, List.getElem?_map, hpV]
        cases hvA : cert.vars[vAll]? with
        | none => simp [hpV, hpr_eq, hvA] at hr
        | some vsA =>
          cases hvV : cert.vars[vV]? with
          | none => simp [hpV, hpr_eq, hvA, hvV] at hr
          | some vsV =>
            cases hvO : cert.vars[vOld]? with
            | none => simp [hpV, hpr_eq, hvA, hvV, hvO] at hr
            | some vsO =>
              cases hvN : cert.vars[vNewV]? with
              | none => simp [hpV, hpr_eq, hvA, hvV, hvO, hvN] at hr
              | some vsN =>
                simp only [hpV, hpr_eq, hvA, hvV, hvO, hvN] at hr
                cases hbA : liftVarToPage nRoot vsA pageIdx eAll with
                | none => simp [hbA] at hr
                | some bA =>
                  cases hbV : liftVarToPage nRoot vsV pageIdx eV with
                  | none => simp [hbA, hbV] at hr
                  | some bV =>
                    cases hbO : liftVarToPage nRoot vsO pageIdx eOld with
                    | none => simp [hbA, hbV, hbO] at hr
                    | some bO =>
                      cases hbN : liftVarToPage nRoot vsN pageIdx eNewV with
                      | none => simp [hbA, hbV, hbO, hbN] at hr
                      | some bN =>
                        simp only [hbA, hbV, hbO, hbN, Bool.and_eq_true] at hr
                        obtain ⟨⟨⟨heA, heV⟩, heO⟩, heN⟩ := hr
                        refine ⟨fun p hp => by
                          simp only [eqTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
                          rcases hp with rfl | rfl | rfl | rfl
                          · exact hlt_of_some hvA
                          · exact hlt_of_some hvV
                          · exact hlt_of_some hvO
                          · exact hlt_of_some hvN, ?_⟩
                        have hrelsP : ∀ r ∈ buildPageRels cert.rootSteps nRoot pV,
                            ∀ ω, 0 < (pageB pageIdx hp_lt).T.μ.p ω → evalVec r ((pageB pageIdx hp_lt).T.Z ω) = 0 := by
                          rw [← hpV_eq]; exact (pageB pageIdx hp_lt).hrels
                        have hA : hVal vAll = HT (pageB pageIdx hp_lt).T (vertsSub (4 * nRoot) (List.range (2 * nRoot))) := by
                          rw [← hlift_val pageIdx hp_lt vAll vsA eAll bA hvA hbA]
                          exact HT_eq_of_equiv hdi₀ (pageB pageIdx hp_lt).T _ hrelsP _ _ ewAll heA
                        have hV : hVal vV = HT (pageB pageIdx hp_lt).T (condSub (4 * nRoot) pV) := by
                          rw [← hlift_val pageIdx hp_lt vV vsV eV bV hvV hbV]
                          exact HT_eq_of_equiv hdi₀ (pageB pageIdx hp_lt).T _ hrelsP _ _ ewV heV
                        have hO : hVal vOld = HT (pageB pageIdx hp_lt).T (vertsSub (4 * nRoot) (List.range nRoot)) := by
                          rw [← hlift_val pageIdx hp_lt vOld vsO eOld bO hvO hbO]
                          exact HT_eq_of_equiv hdi₀ (pageB pageIdx hp_lt).T _ hrelsP _ _ ewOld heO
                        have hN : hVal vNewV = HT (pageB pageIdx hp_lt).T (vertsSub (4 * nRoot) ((List.range nRoot).map (nRoot + ·)) ++ condSub (4 * nRoot) pV) := by
                          rw [← hlift_val pageIdx hp_lt vNewV vsN eNewV bN hvN hbN]
                          exact HT_eq_of_equiv hdi₀ (pageB pageIdx hp_lt).T _ hrelsP _ _ ewNewV heN
                        have hci :
                            HT (pageB pageIdx hp_lt).T (vertsSub (4 * nRoot) (List.range (2 * nRoot))) +
                            HT (pageB pageIdx hp_lt).T (condSub (4 * nRoot) pV) =
                            HT (pageB pageIdx hp_lt).T (vertsSub (4 * nRoot) (List.range nRoot)) +
                            HT (pageB pageIdx hp_lt).T (vertsSub (4 * nRoot) ((List.range nRoot).map (nRoot + ·)) ++ condSub (4 * nRoot) pV) := by
                          rw [← hpV_eq]; exact (pageB pageIdx hp_lt).hci
                        simp only [eqTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
                          one_mul, neg_mul, add_zero, hA, hV, hO, hN]
                        linarith
  let slopeContrib : UbRule → ℝ
    | .slopeUb idx _ _ =>
      if idx == 0 then H μ₀ X₀ else if idx == 1 then H μ₀ Y₀ else H μ₀ (fun ω => X₀ ω + Y₀ ω)
    | _ => 0
  have hub_sound : ∀ r : UbRule, checkUbRule cert nRoot rels0 pageRels r = true →
      (∀ p ∈ ubTerms r, p.1 < cert.vars.length) ∧
      ((ubTerms r).map (fun p => (p.2 : ℝ) * hVal p.1)).sum ≤ slopeContrib r := by
    intro r hr
    have hlt_of_some : ∀ {idx : Nat} {vs : VarSpec}, cert.vars[idx]? = some vs → idx < cert.vars.length := by
      intro idx vs h; by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; cases h
    cases r with
    | slopeUb sIdx v ew =>
      simp only [checkUbRule] at hr
      cases hv : cert.vars[v]? with
      | none => simp [hv] at hr
      | some vs =>
        simp only [hv, Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨⟨hs_lt, hp_none⟩, hew⟩ := hr
        have hp' := Option.isNone_iff_eq_none.mp hp_none
        refine ⟨fun p hp => by simp [ubTerms] at hp; rcases hp with ⟨rfl, _⟩; exact hlt_of_some hv, ?_⟩
        simp only [ubTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul, add_zero]
        simp only [hVal, hv, hp', slopeContrib]
        have hs_cases : sIdx = 0 ∨ sIdx = 1 ∨ sIdx = 2 := by omega
        rcases hs_cases with rfl | rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte] at hew ⊢
          rw [HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ew hew, hslope_eq 0 hroot_pos 1 0]
          have : (fun ω => (1 : Int) • X₀ ω + (0 : Int) • Y₀ ω) = X₀ := by funext ω; simp
          rw [this]
        · simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hew ⊢
          rw [HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ew hew, hslope_eq 0 hroot_pos 0 1]
          have : (fun ω => (0 : Int) • X₀ ω + (1 : Int) • Y₀ ω) = Y₀ := by funext ω; simp
          rw [this]
        · simp only [show (2 == 0) = false by rfl, show (2 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte] at hew ⊢
          rw [HT_eq_of_equiv hdi₀ rootB.T rels0 hrels0 _ _ ew hew, hslope_eq 0 hroot_pos 1 1]
          have : (fun ω => (1 : Int) • X₀ ω + (1 : Int) • Y₀ ω) = (fun ω => X₀ ω + Y₀ ω) := by funext ω; simp
          rw [this]
    | monoRoot vS vB w =>
      simp only [checkUbRule] at hr
      cases hvS : cert.vars[vS]? with
      | none => simp [hvS] at hr
      | some vsS =>
        cases hvB : cert.vars[vB]? with
        | none => simp [hvS, hvB] at hr
        | some vsB =>
          simp only [hvS, hvB, Bool.and_eq_true] at hr
          have hpS := Option.isNone_iff_eq_none.mp hr.1.1
          have hpB := Option.isNone_iff_eq_none.mp hr.1.2
          refine ⟨fun p hp => by
            simp only [ubTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl; exact hlt_of_some hvS; exact hlt_of_some hvB, ?_⟩
          have hle := HT_le_of_witness hdi₀ rootB.T rels0 hrels0 vsS.vecs vsB.vecs w hr.2
          simp only [ubTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
            one_mul, neg_mul, add_zero, slopeContrib]
          simp only [hVal, hvS, hpS, hvB, hpB]; linarith
    | submodRoot vS vI v1 v2 ws wi1 wi2 =>
      simp only [checkUbRule] at hr
      cases hvS : cert.vars[vS]? with
      | none => simp [hvS] at hr
      | some vsS =>
        cases hvI : cert.vars[vI]? with
        | none => simp [hvS, hvI] at hr
        | some vsI =>
          cases hv1 : cert.vars[v1]? with
          | none => simp [hvS, hvI, hv1] at hr
          | some vs1 =>
            cases hv2 : cert.vars[v2]? with
            | none => simp [hvS, hvI, hv1, hv2] at hr
            | some vs2 =>
              simp only [hvS, hvI, hv1, hv2, Bool.and_eq_true] at hr
              obtain ⟨⟨⟨⟨⟨⟨hpS, hpI⟩, hp1⟩, hp2⟩, hws⟩, hwi1⟩, hwi2⟩ := hr
              have hpS' := Option.isNone_iff_eq_none.mp hpS
              have hpI' := Option.isNone_iff_eq_none.mp hpI
              have hp1' := Option.isNone_iff_eq_none.mp hp1
              have hp2' := Option.isNone_iff_eq_none.mp hp2
              refine ⟨fun p hp => by
                simp only [ubTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl
                · exact hlt_of_some hvS
                · exact hlt_of_some hvI
                · exact hlt_of_some hv1
                · exact hlt_of_some hv2, ?_⟩
              have hsm := HT_submod_of_witnesses hdi₀ rootB.T rels0 hrels0 vsS.vecs vsI.vecs vs1.vecs vs2.vecs ws wi1 wi2 hws hwi1 hwi2
              simp only [ubTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
                one_mul, neg_mul, add_zero, slopeContrib]
              simp only [hVal, hvS, hpS', hvI, hpI', hv1, hp1', hv2, hp2']; linarith
    | submodPage pageIdx vS vI v1 v2 eS eI e1 e2 ws wi1 wi2 =>
      simp only [checkUbRule] at hr
      cases hpr : pageRels[pageIdx]? with
      | none => simp [hpr] at hr
      | some relsP =>
        have hp_lt : pageIdx < cert.pages.length := by
          have : pageIdx < pageRels.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hpr; cases hpr
          simpa [pageRels] using this
        have hpr_eq : relsP = buildPageRels cert.rootSteps nRoot cert.pages[pageIdx] := by
          simp only [pageRels, List.getElem?_map, List.getElem?_eq_getElem hp_lt, Option.map_some, Option.some.injEq] at hpr
          exact hpr.symm
        cases hvS : cert.vars[vS]? with
        | none => simp [hpr, hvS] at hr
        | some vsS =>
          cases hvI : cert.vars[vI]? with
          | none => simp [hpr, hvS, hvI] at hr
          | some vsI =>
            cases hv1 : cert.vars[v1]? with
            | none => simp [hpr, hvS, hvI, hv1] at hr
            | some vs1 =>
              cases hv2 : cert.vars[v2]? with
              | none => simp [hpr, hvS, hvI, hv1, hv2] at hr
              | some vs2 =>
                simp only [hpr, hvS, hvI, hv1, hv2] at hr
                cases hbS : liftVarToPage nRoot vsS pageIdx eS with
                | none => simp [hbS] at hr
                | some bS =>
                  cases hbI : liftVarToPage nRoot vsI pageIdx eI with
                  | none => simp [hbS, hbI] at hr
                  | some bI =>
                    cases hb1 : liftVarToPage nRoot vs1 pageIdx e1 with
                    | none => simp [hbS, hbI, hb1] at hr
                    | some b1 =>
                      cases hb2 : liftVarToPage nRoot vs2 pageIdx e2 with
                      | none => simp [hbS, hbI, hb1, hb2] at hr
                      | some b2 =>
                        simp only [hbS, hbI, hb1, hb2, Bool.and_eq_true] at hr
                        obtain ⟨⟨hws, hwi1⟩, hwi2⟩ := hr
                        refine ⟨fun p hp => by
                          simp only [ubTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
                          rcases hp with rfl | rfl | rfl | rfl
                          · exact hlt_of_some hvS
                          · exact hlt_of_some hvI
                          · exact hlt_of_some hv1
                          · exact hlt_of_some hv2, ?_⟩
                        have hrelsP := (pageB pageIdx hp_lt).hrels
                        rw [← hpr_eq] at hrelsP
                        have hsm := HT_submod_of_witnesses hdi₀ (pageB pageIdx hp_lt).T relsP hrelsP bS bI b1 b2 ws wi1 wi2 hws hwi1 hwi2
                        rw [hlift_val pageIdx hp_lt vS vsS eS bS hvS hbS,
                            hlift_val pageIdx hp_lt vI vsI eI bI hvI hbI,
                            hlift_val pageIdx hp_lt v1 vs1 e1 b1 hv1 hb1,
                            hlift_val pageIdx hp_lt v2 vs2 e2 b2 hv2 hb2] at hsm
                        simp only [ubTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
                          one_mul, neg_mul, add_zero, slopeContrib]; linarith
  have hsum_eqs : ∀ (l : List (Int × EqRule)),
      (∀ p ∈ l, checkEqRule cert nRoot rels0 pageRels p.2 = true) →
      ∑ v : Fin cert.vars.length,
        ((l.foldl (fun acc (y, r) => acc + y * termCoeff v.1 (eqTerms r)) 0 : Int) : ℝ) * hVal v.1 = 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons pr ps ih =>
      intro hall
      rcases pr with ⟨y, r⟩
      obtain ⟨hb, hsum0⟩ := heq_sound r (hall (y, r) (by simp))
      have hterm : ∀ v : Fin cert.vars.length,
          (((((y, r) :: ps).foldl (fun acc (y', r') => acc + y' * termCoeff v.1 (eqTerms r')) 0) : Int) : ℝ) * hVal v.1 =
            (y : ℝ) * ((termCoeff v.1 (eqTerms r) : ℝ) * hVal v.1) +
            ((ps.foldl (fun acc (y', r') => acc + y' * termCoeff v.1 (eqTerms r')) 0 : Int) : ℝ) * hVal v.1 := by
        intro v
        simp only [List.foldl_cons, zero_add]
        have hsh := foldl_add_shift (fun p : Int × EqRule => p.1 * termCoeff v.1 (eqTerms p.2)) ps (y * termCoeff v.1 (eqTerms r))
        rw [hsh]; push_cast; ring
      rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_termCoeff_mul cert.vars.length (eqTerms r) hVal hb, hsum0, mul_zero, zero_add]
      exact ih (fun q hq => hall q (by simp [hq]))
  have hsum_ubs : ∀ (l : List (Nat × UbRule)),
      (∀ p ∈ l, checkUbRule cert nRoot rels0 pageRels p.2 = true) →
      ∑ v : Fin cert.vars.length,
        ((l.foldl (fun acc (y, r) => acc + Int.ofNat y * termCoeff v.1 (ubTerms r)) 0 : Int) : ℝ) * hVal v.1 ≤
      (((l.foldl (fun acc (y, r) => match r with | .slopeUb idx _ _ => if idx == 0 then acc + y else acc | _ => acc) 0 : Nat) : ℝ) * H μ₀ X₀ +
       ((l.foldl (fun acc (y, r) => match r with | .slopeUb idx _ _ => if idx == 1 then acc + y else acc | _ => acc) 0 : Nat) : ℝ) * H μ₀ Y₀ +
       ((l.foldl (fun acc (y, r) => match r with | .slopeUb idx _ _ => if idx == 2 then acc + y else acc | _ => acc) 0 : Nat) : ℝ) * H μ₀ (fun ω => X₀ ω + Y₀ ω)) := by
    have hnat_shift : ∀ {α : Type} (f : α → Nat) (l : List α) (init : Nat),
        l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
      intro α f l; induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + f x), ih (f x), Nat.add_assoc]
    intro l
    induction l with
    | nil => intro _; simp
    | cons pr ps ih =>
      intro hall
      rcases pr with ⟨y, r⟩
      have hr_ok := hall (y, r) (by simp)
      obtain ⟨hb, hle_r⟩ := hub_sound r hr_ok
      have hterm : ∀ v : Fin cert.vars.length,
          (((((y, r) :: ps).foldl (fun acc (y', r') => acc + Int.ofNat y' * termCoeff v.1 (ubTerms r')) 0) : Int) : ℝ) * hVal v.1 =
            (y : ℝ) * ((termCoeff v.1 (ubTerms r) : ℝ) * hVal v.1) +
            ((ps.foldl (fun acc (y', r') => acc + Int.ofNat y' * termCoeff v.1 (ubTerms r')) 0 : Int) : ℝ) * hVal v.1 := by
        intro v
        simp only [List.foldl_cons, zero_add]
        have hsh := foldl_add_shift (fun p : Nat × UbRule => Int.ofNat p.1 * termCoeff v.1 (ubTerms p.2)) ps (Int.ofNat y * termCoeff v.1 (ubTerms r))
        rw [hsh, Int.ofNat_eq_natCast]; push_cast; ring
      rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_termCoeff_mul cert.vars.length (ubTerms r) hVal hb]
      have hmul : (y : ℝ) * ((ubTerms r).map (fun p => (p.2 : ℝ) * hVal p.1)).sum ≤ (y : ℝ) * slopeContrib r :=
        mul_le_mul_of_nonneg_left hle_r (Nat.cast_nonneg y)
      have hih := ih (fun q hq => hall q (by simp [hq]))
      have hf_eq : ∀ (k : Nat),
          ((y, r) :: ps).foldl (fun acc (y', r') => match r' with | .slopeUb idx _ _ => if idx == k then acc + y' else acc | _ => acc) 0 =
            (match r with | .slopeUb idx _ _ => if idx == k then y else 0 | _ => 0) +
            ps.foldl (fun acc (y', r') => match r' with | .slopeUb idx _ _ => if idx == k then acc + y' else acc | _ => acc) 0 := by
        intro k
        let g : Nat × UbRule → Nat := fun (y', r') => match r' with | .slopeUb idx _ _ => if idx == k then y' else 0 | _ => 0
        have hstep_g : ∀ (ll : List (Nat × UbRule)) (init : Nat),
            ll.foldl (fun acc (y', r') => match r' with | .slopeUb idx _ _ => if idx == k then acc + y' else acc | _ => acc) init =
              ll.foldl (fun acc x => acc + g x) init := by
          intro ll; induction ll with
          | nil => intro _; rfl
          | cons q qs ihq =>
            intro init; rcases q with ⟨yq, rq⟩
            simp only [List.foldl_cons]
            have hstep_q : (match rq with | .slopeUb idx _ _ => if idx == k then init + yq else init | _ => init) =
                init + g (yq, rq) := by
              cases rq with
              | slopeUb idx v ew =>
                dsimp only [g]
                cases (idx == k) <;> simp
              | monoRoot _ _ _ => simp [g]
              | submodRoot _ _ _ _ _ _ _ => simp [g]
              | submodPage _ _ _ _ _ _ _ _ _ _ _ _ => simp [g]
            rw [hstep_q]; exact ihq _
        rw [hstep_g ((y, r) :: ps) 0, hstep_g ps 0]
        simp only [List.foldl_cons, Nat.zero_add]
        exact hnat_shift g ps (g (y, r))
      rw [hf_eq 0, hf_eq 1, hf_eq 2]
      push_cast
      have hcontrib :
          ((match r with | .slopeUb idx _ _ => if idx == 0 then (y : ℝ) else 0 | _ => 0) * H μ₀ X₀ +
           (match r with | .slopeUb idx _ _ => if idx == 1 then (y : ℝ) else 0 | _ => 0) * H μ₀ Y₀ +
           (match r with | .slopeUb idx _ _ => if idx == 2 then (y : ℝ) else 0 | _ => 0) * H μ₀ (fun ω => X₀ ω + Y₀ ω)) =
          (y : ℝ) * slopeContrib r := by
        cases r with
        | slopeUb idx v ew =>
          simp only [checkUbRule] at hr_ok
          cases hv : cert.vars[v]? with
          | none => simp [hv] at hr_ok
          | some vs =>
            simp only [hv, Bool.and_eq_true, decide_eq_true_eq] at hr_ok
            have hlt3 : idx < 3 := hr_ok.1.1
            have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
            rcases hc with rfl | rfl | rfl <;>
              (simp only [slopeContrib, beq_self_eq_true,
                show (0 == 1) = false by rfl, show (0 == 2) = false by rfl,
                show (1 == 0) = false by rfl, show (1 == 2) = false by rfl,
                show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
                Bool.false_eq_true, ↓reduceIte]; ring)
        | monoRoot _ _ _ => simp [slopeContrib]
        | submodRoot _ _ _ _ _ _ _ => simp [slopeContrib]
        | submodPage _ _ _ _ _ _ _ _ _ _ _ _ => simp [slopeContrib]
      have hcast_m : ∀ (k : Nat),
          (((match r with | .slopeUb idx _ _ => if idx == k then y else 0 | _ => 0 : Nat) : ℝ)) =
            (match r with | .slopeUb idx _ _ => if idx == k then (y : ℝ) else 0 | _ => 0) := by
        intro k; cases r <;> simp only [Nat.cast_zero]
        rename_i idx _ _; cases (idx == k) <;> simp
      rw [hcast_m 0, hcast_m 1, hcast_m 2]
      linarith
  have hrc_nonneg : 0 ≤ ∑ v : Fin cert.vars.length, (rcAt cert v.1 : ℝ) * hVal v.1 := by
    refine Finset.sum_nonneg fun v _ => ?_
    have hv : 0 ≤ rcAt cert v.1 := by
      have hall := List.all_eq_true.mp hrc_ok v.1 (List.mem_range.mpr v.2)
      simpa using hall
    exact mul_nonneg (by exact_mod_cast hv) (hhVal_nonneg v.1)
  have hrc_expand : ∑ v : Fin cert.vars.length, (rcAt cert v.1 : ℝ) * hVal v.1 =
      (∑ v : Fin cert.vars.length, ((cert.eqs.foldl (fun acc (y, r) => acc + y * termCoeff v.1 (eqTerms r)) 0 : Int) : ℝ) * hVal v.1) +
      (∑ v : Fin cert.vars.length, ((cert.ubs.foldl (fun acc (y, r) => acc + Int.ofNat y * termCoeff v.1 (ubTerms r)) 0 : Int) : ℝ) * hVal v.1) -
      (cert.denom : ℝ) * H μ₀ (fun ω => (X₀ ω, Y₀ ω)) := by
    have hsplit : ∀ v : Fin cert.vars.length, (rcAt cert v.1 : ℝ) * hVal v.1 =
        (((cert.eqs.foldl (fun acc (y, r) => acc + y * termCoeff v.1 (eqTerms r)) 0 : Int) : ℝ) * hVal v.1 +
         ((cert.ubs.foldl (fun acc (y, r) => acc + Int.ofNat y * termCoeff v.1 (ubTerms r)) 0 : Int) : ℝ) * hVal v.1) -
        (if v.1 == cert.objVar then (cert.denom : ℝ) * hVal v.1 else 0) := by
      intro v
      rw [rcAt_eq_plain]
      dsimp only
      have hsh := foldl_add_shift (fun p : Nat × UbRule => Int.ofNat p.1 * termCoeff v.1 (ubTerms p.2))
        cert.ubs (cert.eqs.foldl (fun acc (y, r) => acc + y * termCoeff v.1 (eqTerms r)) 0)
      rw [hsh]
      cases ho : (v.1 == cert.objVar) with
      | true => simp only [↓reduceIte, Int.cast_sub, Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add]; ring
    rw [Finset.sum_congr rfl (fun v _ => hsplit v), Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨cert.objVar, hobj_val.1⟩]
    · simp [hobj_val.2]
    · intro b _ hne
      have hbf : (b.1 == cert.objVar) = false := by simp; intro heq; exact hne (Fin.ext heq)
      simp [hbf]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have h1 := hsum_eqs cert.eqs (fun p hp => List.all_eq_true.mp heqs_ok p hp)
  have h2 := hsum_ubs cert.ubs (fun p hp => List.all_eq_true.mp hubs_ok p hp)
  have hsX : cert.ubs.foldl (fun acc (y, r) => match r with | .slopeUb idx _ _ => if idx == 0 then acc + y else acc | _ => acc) 0 = cert.wX := hwX
  have hsY : cert.ubs.foldl (fun acc (y, r) => match r with | .slopeUb idx _ _ => if idx == 1 then acc + y else acc | _ => acc) 0 = cert.wY := hwY
  have hsXY : cert.ubs.foldl (fun acc (y, r) => match r with | .slopeUb idx _ _ => if idx == 2 then acc + y else acc | _ => acc) 0 = cert.wXY := hwXY
  rw [hsX, hsY, hsXY] at h2
  linarith


lemma graph_coupling_exists {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) :
    ∃ Γ : Finset (G × G),
      Γ ⊆ E ∧
      Γ.card = (graphDiff E).card ∧
      ∀ p₁ ∈ Γ, ∀ p₂ ∈ Γ, p₁.1 - p₁.2 = p₂.1 - p₂.2 → p₁ = p₂ := by
  have hrep : ∀ z ∈ graphDiff E, ∃ p ∈ E, p.1 - p.2 = z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  let pick : G → G × G := fun z =>
    if h : ∃ p ∈ E, p.1 - p.2 = z then Classical.choose h else (0, 0)
  have hpick : ∀ z ∈ graphDiff E, pick z ∈ E ∧ (pick z).1 - (pick z).2 = z := by
    intro z hz; dsimp only [pick]; split_ifs with h
    · exact Classical.choose_spec h
    · exact (h (hrep z hz)).elim
  refine ⟨(graphDiff E).image pick, ?_, ?_, ?_⟩
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hpick z hz).1
  · refine Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ heq => ?_
    rw [← (hpick z₁ hz₁).2, ← (hpick z₂ hz₂).2, heq]
  · intro p₁ hp₁ p₂ hp₂ hd
    rcases Finset.mem_image.mp hp₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨z₂, hz₂, rfl⟩
    rw [show z₁ = z₂ by rw [← (hpick z₁ hz₁).2, ← (hpick z₂ hz₂).2, hd]]

theorem card_graphDiff_le_of_cert {G : Type} [AddCommGroup G] [DecidableEq G]
    (cert : C3bCert) (hok : checkC3bCert cert = true) (hD : 0 < cert.denom)
    (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((graphDiff E).card : ℝ) ≤
      (A.card : ℝ) ^ ((cert.wX : ℝ) / (cert.denom : ℝ)) *
      (B.card : ℝ) ^ ((cert.wY : ℝ) / (cert.denom : ℝ)) *
      ((graphSum E).card : ℝ) ^ ((cert.wXY : ℝ) / (cert.denom : ℝ)) := by
  by_cases hE0 : E = ∅
  · subst hE0
    simp only [graphDiff, graphSum, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
    obtain ⟨p₀, hp₀⟩ := hEne
    have hA_ne : A.Nonempty := ⟨p₀.1, (Finset.mem_product.mp (hE hp₀)).1⟩
    have hB_ne : B.Nonempty := ⟨p₀.2, (Finset.mem_product.mp (hE hp₀)).2⟩
    have hS_ne : (graphSum E).Nonempty := ⟨p₀.1 + p₀.2, Finset.mem_image_of_mem (fun p : G × G => p.1 + p.2) hp₀⟩
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
    have hS_pos : (0 : ℝ) < ((graphSum E).card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hD_pos : (0 : ℝ) < (cert.denom : ℝ) := Nat.cast_pos.mpr hD
    obtain ⟨Γ, hΓ_sub, hΓ_card, hΓ_di⟩ := graph_coupling_exists E
    have hΓ_ne : Γ.Nonempty := by
      rw [← Finset.card_pos, hΓ_card]
      exact Finset.card_pos.mpr ⟨p₀.1 - p₀.2, Finset.mem_image_of_mem (fun p : G × G => p.1 - p.2) hp₀⟩
    have hΓ_pos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr hΓ_ne.card_pos
    let μ₀ : FinProb Γ := unif Γ hΓ_ne
    let X₀ : Γ → G := fun ω => ω.1.1
    let Y₀ : Γ → G := fun ω => ω.1.2
    have hdi₀ : ∀ ω₁ ω₂ : Γ, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X₀ ω₁ - Y₀ ω₁ = X₀ ω₂ - Y₀ ω₂ →
        X₀ ω₁ = X₀ ω₂ ∧ Y₀ ω₁ = Y₀ ω₂ := fun ω₁ ω₂ _ _ hd => by
      have h := hΓ_di ω₁.1 ω₁.2 ω₂.1 ω₂.2 hd
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hent := checkC3bCert_sound μ₀ X₀ Y₀ hdi₀ cert hok
    have hHXY : H μ₀ (fun ω => (X₀ ω, Y₀ ω)) = Real.log (Γ.card : ℝ) := by
      have hsame : (fun ω : Γ => (X₀ ω, Y₀ ω)) = (Subtype.val : Γ → G × G) := by
        funext ω; exact Prod.eta ω.1
      rw [hsame]
      exact H_unif Γ hΓ_ne
    have hHX : H μ₀ X₀ ≤ Real.log (A.card : ℝ) :=
      H_le_log_card μ₀ X₀ A hA_ne fun ω _ => (Finset.mem_product.mp (hE (hΓ_sub ω.2))).1
    have hHY : H μ₀ Y₀ ≤ Real.log (B.card : ℝ) :=
      H_le_log_card μ₀ Y₀ B hB_ne fun ω _ => (Finset.mem_product.mp (hE (hΓ_sub ω.2))).2
    have hHS : H μ₀ (fun ω => X₀ ω + Y₀ ω) ≤ Real.log ((graphSum E).card : ℝ) :=
      H_le_log_card μ₀ (fun ω => X₀ ω + Y₀ ω) (graphSum E) hS_ne fun ω _ =>
        Finset.mem_image_of_mem (fun p : G × G => p.1 + p.2) (hΓ_sub ω.2)
    have hlog_ineq : Real.log ((graphDiff E).card : ℝ) ≤
        ((cert.wX : ℝ) / (cert.denom : ℝ)) * Real.log (A.card : ℝ) +
        ((cert.wY : ℝ) / (cert.denom : ℝ)) * Real.log (B.card : ℝ) +
        ((cert.wXY : ℝ) / (cert.denom : ℝ)) * Real.log ((graphSum E).card : ℝ) := by
      rw [← hΓ_card]
      have h1 : (cert.denom : ℝ) * Real.log (Γ.card : ℝ) ≤
          (cert.wX : ℝ) * Real.log (A.card : ℝ) +
          (cert.wY : ℝ) * Real.log (B.card : ℝ) +
          (cert.wXY : ℝ) * Real.log ((graphSum E).card : ℝ) := by
        rw [← hHXY]
        have hx := mul_le_mul_of_nonneg_left hHX (Nat.cast_nonneg cert.wX)
        have hy := mul_le_mul_of_nonneg_left hHY (Nat.cast_nonneg cert.wY)
        have hs := mul_le_mul_of_nonneg_left hHS (Nat.cast_nonneg cert.wXY)
        linarith
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hD_pos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hD_pos)] at hdiv
      calc Real.log (Γ.card : ℝ)
          ≤ ((cert.wX : ℝ) * Real.log (A.card : ℝ) + (cert.wY : ℝ) * Real.log (B.card : ℝ) +
              (cert.wXY : ℝ) * Real.log ((graphSum E).card : ℝ)) / (cert.denom : ℝ) := hdiv
        _ = ((cert.wX : ℝ) / (cert.denom : ℝ)) * Real.log (A.card : ℝ) +
            ((cert.wY : ℝ) / (cert.denom : ℝ)) * Real.log (B.card : ℝ) +
            ((cert.wXY : ℝ) / (cert.denom : ℝ)) * Real.log ((graphSum E).card : ℝ) := by ring
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    have hD_pos_card : (0 : ℝ) < ((graphDiff E).card : ℝ) := by rw [← hΓ_card]; exact hΓ_pos
    rw [Real.exp_log hD_pos_card, Real.exp_add, Real.exp_add] at hexp
    rw [Real.rpow_def_of_pos hA_pos, Real.rpow_def_of_pos hB_pos, Real.rpow_def_of_pos hS_pos]
    simpa [mul_comm] using hexp

end C3bKakeya
