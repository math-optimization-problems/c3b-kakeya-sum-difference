module

public import C3bKakeya.Entropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


@[expose] public section

open scoped BigOperators Pointwise

namespace C3bKakeya

open FinProb


abbrev Vec := List Int

def evalVec {G : Type*} [AddCommGroup G] : Vec → List G → G
  | [], _ => 0
  | _, [] => 0
  | c :: cs, g :: gs => c • g + evalVec cs gs

def evalSub {G : Type*} [AddCommGroup G] (rows : List Vec) (z : List G) : List G :=
  rows.map (fun v => evalVec v z)

def scaleVec (s : Int) (v : Vec) : Vec :=
  v.map (s * ·)

def addVec : Vec → Vec → Vec
  | [], [] => []
  | a :: as, b :: bs => (a + b) :: addVec as bs
  | a :: as, [] => a :: as
  | [], b :: bs => b :: bs

def zeroVec (len : Nat) : Vec :=
  List.replicate len 0

def unitVec (len idx : Nat) : Vec :=
  (List.range len).map (fun i => if i == idx then 1 else 0)

def diffVec (len vtx : Nat) : Vec :=
  (List.range len).map (fun i => if i == 2 * vtx then 1 else if i == 2 * vtx + 1 then -1 else 0)

def slopeVec (len vtx : Nat) (a b : Int) : Vec :=
  (List.range len).map (fun i => if i == 2 * vtx then a else if i == 2 * vtx + 1 then b else 0)

def condSub (len : Nat) (V : List (Nat × Int × Int)) : List Vec :=
  V.map (fun p => slopeVec len p.1 p.2.1 p.2.2)

def vertsSub (len : Nat) (verts : List Nat) : List Vec :=
  verts.flatMap (fun v => [unitVec len (2 * v), unitVec len (2 * v + 1)])

def linCombVec (len : Nat) : List Int → List Vec → Vec
  | [], _ => zeroVec len
  | _, [] => zeroVec len
  | c :: cs, v :: vs => addVec (scaleVec c v) (linCombVec len cs vs)

def padRight (len : Nat) (v : Vec) : Vec :=
  v ++ List.replicate (len - v.length) 0

def padLeft (shift : Nat) (v : Vec) : Vec :=
  List.replicate shift 0 ++ v

def listNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodup xs

lemma listNodup_eq_true_iff (l : List Nat) : listNodup l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [listNodup]
  | cons x xs ih =>
    simp [listNodup, List.nodup_cons, ih]

def vecSupportedOnU (U : List Nat) (v : Vec) : Bool :=
  (List.range v.length).all fun i =>
    if v.getD i 0 == 0 then true else U.contains (i / 2)

def remapVecOnU (len oldN : Nat) (U : List Nat) (v : Vec) : Vec :=
  (List.range len).map fun i =>
    if 2 * oldN ≤ i && i < 2 * (oldN + U.length) then
      let k := (i - 2 * oldN) / 2
      let par := (i - 2 * oldN) % 2
      match U[k]? with
      | some u => v.getD (2 * u + par) 0
      | none => 0
    else 0

def remapSubOnU (nRoot oldN : Nat) (U : List Nat) (vecs : List Vec) : List Vec :=
  vecs.map (remapVecOnU (2 * nRoot) oldN U)

structure UnlockStep where
  vtx : Nat
  coeffs : List Int

structure Witness where
  unlocks : List UnlockStep
  exprs : List (List Int)

structure EquivWitness where
  fwd : Witness
  bwd : Witness

structure CopyStep where
  U : List Nat
  V : List (Nat × Int × Int)

def stepRelVec (len v nv : Nat) (a b : Int) : Vec :=
  (List.range len).map fun i =>
    if i == 2 * v then -a
    else if i == 2 * v + 1 then -b
    else if i == 2 * nv then a
    else if i == 2 * nv + 1 then b
    else 0

def findIdxIn (U : List Nat) (v : Nat) : Option Nat :=
  U.findIdx? (· == v)

def extendRelsStep (curN totalVerts : Nat) (st : CopyStep) (rels : List Vec) : List Vec :=
  let len := 2 * totalVerts
  let copied := (rels.filter (vecSupportedOnU st.U)).map (remapVecOnU len curN st.U)
  let cond := st.V.filterMap fun (v, a, b) =>
    match findIdxIn st.U v with
    | some k => some (stepRelVec len v (curN + k) a b)
    | none => none
  rels ++ copied ++ cond

def buildTowerRelsAux (curN totalVerts : Nat) (rels : List Vec) : List CopyStep → List Vec
  | [] => rels
  | st :: rest =>
    buildTowerRelsAux (curN + st.U.length) totalVerts (extendRelsStep curN totalVerts st rels) rest

def buildTowerRels (steps : List CopyStep) (totalVerts : Nat) : List Vec :=
  buildTowerRelsAux 1 totalVerts [] steps

def buildPageRels (rootSteps : List CopyStep) (nRoot : Nat) (pV : List (Nat × Int × Int)) : List Vec :=
  let rels0 := buildTowerRels rootSteps nRoot
  let L0 := 2 * nRoot
  let leftRels := rels0.map (padRight (2 * L0))
  let rightRels := rels0.map (padLeft L0)
  let cond := pV.map fun (v, a, b) => stepRelVec (2 * L0) v (nRoot + v) a b
  leftRels ++ rightRels ++ cond

def checkUnlocks (nVerts : Nat) : List UnlockStep → List Vec → Option (List Vec)
  | [], cur => some cur
  | st :: rest, cur =>
    let len := 2 * nVerts
    if st.vtx < nVerts && (linCombVec len st.coeffs cur == diffVec len st.vtx) then
      checkUnlocks nVerts rest (cur ++ [unitVec len (2 * st.vtx), unitVec len (2 * st.vtx + 1)])
    else none

def checkExprs (len : Nat) (cur : List Vec) : List Vec → List (List Int) → Bool
  | [], [] => true
  | tv :: tvs, cs :: es =>
    (tv.length == len) && (linCombVec len cs cur == tv) && checkExprs len cur tvs es
  | _, _ => false

def checkWitness (nVerts : Nat) (rels target source : List Vec) (w : Witness) : Bool :=
  let len := 2 * nVerts
  if (rels ++ source).all (fun v => v.length == len) then
    match checkUnlocks nVerts w.unlocks (rels ++ source) with
    | none => false
    | some cur => checkExprs len cur target w.exprs
  else false

def checkEquiv (nVerts : Nat) (rels a b : List Vec) (ew : EquivWitness) : Bool :=
  checkWitness nVerts rels a b ew.fwd && checkWitness nVerts rels b a ew.bwd


lemma evalVec_zeroVec {G : Type*} [AddCommGroup G] (len : Nat) (z : List G) :
    evalVec (zeroVec len) z = 0 := by
  induction len generalizing z with
  | zero => simp [zeroVec, evalVec]
  | succ n ih =>
    cases z with
    | nil => simp [zeroVec, evalVec]
    | cons g gs =>
      unfold zeroVec
      rw [List.replicate_succ]
      simp [evalVec, zeroVec] at ih ⊢
      exact ih gs

lemma evalVec_scaleVec {G : Type*} [AddCommGroup G] (s : Int) (v : Vec) (z : List G) :
    evalVec (scaleVec s v) z = s • evalVec v z := by
  induction v generalizing z with
  | nil => simp [scaleVec, evalVec]
  | cons c cs ih =>
    cases z with
    | nil => simp [scaleVec, evalVec]
    | cons g gs =>
      change (s * c) • g + evalVec (scaleVec s cs) gs = s • (c • g + evalVec cs gs)
      rw [ih gs, smul_add, mul_zsmul]

lemma evalVec_addVec {G : Type*} [AddCommGroup G] (a b : Vec) (z : List G)
    (ha : a.length = z.length) (hb : b.length = z.length) :
    evalVec (addVec a b) z = evalVec a z + evalVec b z := by
  induction a generalizing b z with
  | nil =>
    cases z with
    | nil =>
      cases b with
      | nil => simp [addVec, evalVec]
      | cons _ _ => simp at hb
    | cons _ _ => simp at ha
  | cons x xs ih =>
    cases b with
    | nil =>
      cases z with
      | nil => simp at ha
      | cons _ _ => simp at hb
    | cons y ys =>
      cases z with
      | nil => simp at ha
      | cons g gs =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        simp only [addVec, evalVec, add_zsmul, ih ys gs ha hb]
        abel

lemma length_scaleVec (s : Int) (v : Vec) : (scaleVec s v).length = v.length := by
  simp [scaleVec]

lemma length_addVec_eq {a b : Vec} {len : Nat} (ha : a.length = len) (hb : b.length = len) :
    (addVec a b).length = len := by
  induction a generalizing b len with
  | nil =>
    cases b with
    | nil => simpa [addVec] using ha
    | cons _ _ => simp at ha hb; omega
  | cons x xs ih =>
    cases b with
    | nil => simp at ha hb; omega
    | cons y ys =>
      cases len with
      | zero => simp at ha
      | succ n =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        simp [addVec, ih ha hb]

lemma length_linCombVec (len : Nat) (cs : List Int) (vs : List Vec)
    (hvs : ∀ v ∈ vs, v.length = len) : (linCombVec len cs vs).length = len := by
  induction cs generalizing vs with
  | nil => simp [linCombVec, zeroVec]
  | cons c cs ih =>
    cases vs with
    | nil => simp [linCombVec, zeroVec]
    | cons v vs =>
      simp only [linCombVec]
      exact length_addVec_eq (by rw [length_scaleVec]; exact hvs v (by simp))
        (ih vs (fun w hw => hvs w (by simp [hw])))

lemma evalVec_linComb_zero {G : Type*} [AddCommGroup G] (len : Nat)
    (cs : List Int) (vs : List Vec) (dz : List G) (hdz : dz.length = len)
    (hlen : ∀ v ∈ vs, v.length = len)
    (hzero : ∀ v ∈ vs, evalVec v dz = 0) :
    evalVec (linCombVec len cs vs) dz = 0 := by
  induction cs generalizing vs with
  | nil => simp [linCombVec, evalVec_zeroVec]
  | cons c cs ih =>
    cases vs with
    | nil => simp [linCombVec, evalVec_zeroVec]
    | cons v vs =>
      simp only [linCombVec]
      have hv_len : (scaleVec c v).length = dz.length := by
        rw [length_scaleVec, hdz]; exact hlen v (by simp)
      have hrest_len : (linCombVec len cs vs).length = dz.length := by
        rw [hdz]; exact length_linCombVec len cs vs (fun w hw => hlen w (by simp [hw]))
      rw [evalVec_addVec _ _ dz hv_len hrest_len, evalVec_scaleVec, hzero v (by simp), smul_zero, zero_add]
      exact ih vs (fun w hw => hlen w (by simp [hw])) (fun w hw => hzero w (by simp [hw]))

lemma evalVec_zipWith_sub {G : Type*} [AddCommGroup G] (v : Vec) (z z' : List G)
    (h : z.length = z'.length) :
    evalVec v (List.zipWith (· - ·) z z') = evalVec v z - evalVec v z' := by
  induction v generalizing z z' with
  | nil => simp [evalVec]
  | cons c cs ih =>
    cases z with
    | nil =>
      cases z' with
      | nil => simp [evalVec]
      | cons _ _ => simp at h
    | cons g gs =>
      cases z' with
      | nil => simp at h
      | cons g' gs' =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp only [List.zipWith_cons_cons, evalVec, smul_sub, ih gs gs' h]
        abel

lemma evalVec_eq_sum_getElem {G : Type*} [AddCommGroup G] (v : Vec) (z : List G)
    (h : v.length = z.length) :
    evalVec v z = ∑ i : Fin z.length, v[i.1]'(h.symm ▸ i.2) • z[i.1] := by
  induction v generalizing z with
  | nil =>
    cases z with
    | nil => simp [evalVec]
    | cons _ _ => simp at h
  | cons c cs ih =>
    cases z with
    | nil => simp at h
    | cons g gs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [evalVec]
      have hsum : (∑ i : Fin (g :: gs).length, (c :: cs)[i.1] • (g :: gs)[i.1]) =
          c • g + ∑ i : Fin gs.length, cs[i.1] • gs[i.1] := by
        simpa [Fin.val_zero, Fin.val_succ] using
          Fin.sum_univ_succ (n := gs.length)
            (fun i : Fin (gs.length + 1) => (c :: cs)[i.1]'(by simp [h]; omega) • (g :: gs)[i.1])
      rw [hsum, ih gs h]

lemma evalVec_map_range {G : Type*} [AddCommGroup G] (f : Nat → Int) (z : List G) :
    evalVec ((List.range z.length).map f) z = ∑ i : Fin z.length, f i.1 • z[i.1] := by
  rw [evalVec_eq_sum_getElem _ z (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma evalVec_unitVec {G : Type*} [AddCommGroup G] (z : List G) (idx : Nat)
    (hidx : idx < z.length) :
    evalVec (unitVec z.length idx) z = z[idx] := by
  unfold unitVec
  rw [evalVec_map_range, Finset.sum_eq_single ⟨idx, hidx⟩]
  · simp
  · intro b _ hne
    have hval : b.1 ≠ idx := fun h => hne (Fin.ext h)
    simp [hval]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

lemma evalVec_diffVec {G : Type*} [AddCommGroup G] (z : List G) (vtx : Nat)
    (h1 : 2 * vtx < z.length) (h2 : 2 * vtx + 1 < z.length) :
    evalVec (diffVec z.length vtx) z = z[2 * vtx] - z[2 * vtx + 1] := by
  unfold diffVec
  rw [evalVec_map_range]
  let i0 : Fin z.length := ⟨2 * vtx, h1⟩
  let i1 : Fin z.length := ⟨2 * vtx + 1, h2⟩
  have hne01 : i0 ≠ i1 := fun heq => by
    have := congrArg Fin.val heq; simp [i0, i1] at this
  rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin z.length)))]
  · rw [Finset.sum_pair hne01]
    have hne_val : (2 * vtx + 1 == 2 * vtx) = false := by simp [beq_eq_false_iff_ne]
    simp [i0, i1, hne_val, sub_eq_add_neg]
  · intro b _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    have hb0 : b.1 ≠ 2 * vtx := fun h => hb.1 (Fin.ext h)
    have hb1 : b.1 ≠ 2 * vtx + 1 := fun h => hb.2 (Fin.ext h)
    simp [hb0, hb1]

lemma evalVec_slopeVec {G : Type*} [AddCommGroup G] (z : List G) (vtx : Nat) (a b : Int)
    (h1 : 2 * vtx < z.length) (h2 : 2 * vtx + 1 < z.length) :
    evalVec (slopeVec z.length vtx a b) z = a • z[2 * vtx] + b • z[2 * vtx + 1] := by
  unfold slopeVec
  rw [evalVec_map_range]
  let i0 : Fin z.length := ⟨2 * vtx, h1⟩
  let i1 : Fin z.length := ⟨2 * vtx + 1, h2⟩
  have hne01 : i0 ≠ i1 := fun heq => by
    have := congrArg Fin.val heq; simp [i0, i1] at this
  rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin z.length)))]
  · rw [Finset.sum_pair hne01]
    have hne_val : (2 * vtx + 1 == 2 * vtx) = false := by simp [beq_eq_false_iff_ne]
    simp [i0, i1, hne_val]
  · intro b' _ hb'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb'
    have hb0 : b'.1 ≠ 2 * vtx := fun h => hb'.1 (Fin.ext h)
    have hb1 : b'.1 ≠ 2 * vtx + 1 := fun h => hb'.2 (Fin.ext h)
    simp [hb0, hb1]

lemma evalVec_stepRelVec {G : Type*} [AddCommGroup G] (z : List G) (v nv : Nat) (a b : Int)
    (hv_ne : v ≠ nv)
    (hv1 : 2 * v < z.length) (hv2 : 2 * v + 1 < z.length)
    (hnv1 : 2 * nv < z.length) (hnv2 : 2 * nv + 1 < z.length) :
    evalVec (stepRelVec z.length v nv a b) z =
      (a • z[2 * nv] + b • z[2 * nv + 1]) - (a • z[2 * v] + b • z[2 * v + 1]) := by
  unfold stepRelVec
  rw [evalVec_map_range]
  let i0 : Fin z.length := ⟨2 * v, hv1⟩
  let i1 : Fin z.length := ⟨2 * v + 1, hv2⟩
  let j0 : Fin z.length := ⟨2 * nv, hnv1⟩
  let j1 : Fin z.length := ⟨2 * nv + 1, hnv2⟩
  let S : Finset (Fin z.length) := {i0, i1, j0, j1}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have h02 : i0 ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp [i0, j0] at this; omega
    have h03 : i0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [i0, j1] at this; omega
    have h12 : i1 ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp [i1, j0] at this; omega
    have h13 : i1 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [i1, j1] at this; omega
    have h23 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_pair h23]
    have e1 : (2 * v + 1 == 2 * v) = false := by simp
    have e2 : (2 * nv == 2 * v) = false := by simp; omega
    have e3 : (2 * nv == 2 * v + 1) = false := by simp; omega
    have e4 : (2 * nv + 1 == 2 * v) = false := by simp; omega
    have e5 : (2 * nv + 1 == 2 * v + 1) = false := by simp; omega
    have e6 : (2 * nv + 1 == 2 * nv) = false := by simp
    simp only [i0, i1, j0, j1, beq_self_eq_true, ↓reduceIte, e1, e2, e3, e4, e5, e6, Bool.false_eq_true, neg_smul]
    abel
  · intro x _ hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hx0 : x.1 ≠ 2 * v := fun h => hx.1 (Fin.ext h)
    have hx1 : x.1 ≠ 2 * v + 1 := fun h => hx.2.1 (Fin.ext h)
    have hx2 : x.1 ≠ 2 * nv := fun h => hx.2.2.1 (Fin.ext h)
    have hx3 : x.1 ≠ 2 * nv + 1 := fun h => hx.2.2.2 (Fin.ext h)
    simp [hx0, hx1, hx2, hx3]

lemma evalVec_padRight {G : Type*} [AddCommGroup G] (v : Vec) (z1 z2 : List G)
    (hv : v.length = z1.length) :
    evalVec (v ++ List.replicate z2.length 0) (z1 ++ z2) = evalVec v z1 := by
  induction v generalizing z1 with
  | nil =>
    cases z1 with
    | nil =>
      simp only [List.nil_append, evalVec]
      exact evalVec_zeroVec z2.length z2
    | cons _ _ => simp at hv
  | cons c cs ih =>
    cases z1 with
    | nil => simp at hv
    | cons g gs =>
      simp only [List.length_cons, Nat.succ.injEq] at hv
      simp only [List.cons_append, evalVec, ih gs hv]

lemma evalVec_padLeft {G : Type*} [AddCommGroup G] (v : Vec) (z1 z2 : List G) :
    evalVec (List.replicate z1.length 0 ++ v) (z1 ++ z2) = evalVec v z2 := by
  induction z1 with
  | nil => simp
  | cons g gs ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, evalVec, zero_zsmul, zero_add, ih]

lemma checkUnlocks_sound {G : Type*} [AddCommGroup G] (nVerts : Nat)
    (z z' : List G) (hz : z.length = 2 * nVerts) (hz' : z'.length = 2 * nVerts)
    (hdi : ∀ (v : Nat) (h1 : 2 * v < 2 * nVerts) (h2 : 2 * v + 1 < 2 * nVerts),
      z[2 * v]'(hz ▸ h1) - z[2 * v + 1]'(hz ▸ h2) =
      z'[2 * v]'(hz' ▸ h1) - z'[2 * v + 1]'(hz' ▸ h2) →
      z[2 * v]'(hz ▸ h1) = z'[2 * v]'(hz' ▸ h1) ∧
      z[2 * v + 1]'(hz ▸ h2) = z'[2 * v + 1]'(hz' ▸ h2))
    (unlocks : List UnlockStep) (cur fin : List Vec)
    (hok : checkUnlocks nVerts unlocks cur = some fin)
    (hcur_len : ∀ v ∈ cur, v.length = 2 * nVerts)
    (hcur_zero : ∀ v ∈ cur, evalVec v (List.zipWith (· - ·) z z') = 0) :
    (∀ v ∈ fin, v.length = 2 * nVerts) ∧
    (∀ v ∈ fin, evalVec v (List.zipWith (· - ·) z z') = 0) := by
  induction unlocks generalizing cur with
  | nil =>
    simp only [checkUnlocks, Option.some.injEq] at hok
    subst hok; exact ⟨hcur_len, hcur_zero⟩
  | cons st rest ih =>
    simp only [checkUnlocks] at hok
    split_ifs at hok with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨hv_lt, hlin⟩ := hcond
      set dz := List.zipWith (· - ·) z z'
      have hdz_len : dz.length = 2 * nVerts := by simp [dz, hz, hz']
      have hlc := evalVec_linComb_zero (2 * nVerts) st.coeffs cur dz hdz_len hcur_len hcur_zero
      rw [hlin] at hlc
      have h1 : 2 * st.vtx < 2 * nVerts := by omega
      have h2 : 2 * st.vtx + 1 < 2 * nVerts := by omega
      have hdiff0 : dz[2 * st.vtx]'(hdz_len ▸ h1) - dz[2 * st.vtx + 1]'(hdz_len ▸ h2) = 0 := by
        have hd := evalVec_diffVec dz st.vtx (hdz_len ▸ h1) (hdz_len ▸ h2)
        have hd' : evalVec (diffVec (2 * nVerts) st.vtx) dz = dz[2 * st.vtx]'(hdz_len ▸ h1) - dz[2 * st.vtx + 1]'(hdz_len ▸ h2) := by
          simpa [hdz_len] using hd
        exact hd'.symm.trans hlc
      have hdz1 : dz[2 * st.vtx]'(hdz_len ▸ h1) = z[2 * st.vtx]'(hz ▸ h1) - z'[2 * st.vtx]'(hz' ▸ h1) := by simp [dz]
      have hdz2 : dz[2 * st.vtx + 1]'(hdz_len ▸ h2) = z[2 * st.vtx + 1]'(hz ▸ h2) - z'[2 * st.vtx + 1]'(hz' ▸ h2) := by simp [dz]
      rw [hdz1, hdz2] at hdiff0
      have hdiff_eq : z[2 * st.vtx]'(hz ▸ h1) - z[2 * st.vtx + 1]'(hz ▸ h2) =
          z'[2 * st.vtx]'(hz' ▸ h1) - z'[2 * st.vtx + 1]'(hz' ▸ h2) := by
        apply sub_eq_zero.mp
        calc (z[2 * st.vtx]'(hz ▸ h1) - z[2 * st.vtx + 1]'(hz ▸ h2)) -
              (z'[2 * st.vtx]'(hz' ▸ h1) - z'[2 * st.vtx + 1]'(hz' ▸ h2))
            = (z[2 * st.vtx]'(hz ▸ h1) - z'[2 * st.vtx]'(hz' ▸ h1)) -
              (z[2 * st.vtx + 1]'(hz ▸ h2) - z'[2 * st.vtx + 1]'(hz' ▸ h2)) := by abel
          _ = 0 := hdiff0
      obtain ⟨hx_eq, hy_eq⟩ := hdi st.vtx h1 h2 hdiff_eq
      refine ih (cur ++ [unitVec (2 * nVerts) (2 * st.vtx), unitVec (2 * nVerts) (2 * st.vtx + 1)]) hok ?_ ?_
      · intro v hv
        rw [List.mem_append] at hv
        rcases hv with hv | hv
        · exact hcur_len v hv
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> simp [unitVec]
      · intro v hv
        rw [List.mem_append] at hv
        rcases hv with hv | hv
        · exact hcur_zero v hv
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · have hu := evalVec_unitVec dz (2 * st.vtx) (hdz_len ▸ h1)
            have hu' : evalVec (unitVec (2 * nVerts) (2 * st.vtx)) dz = dz[2 * st.vtx]'(hdz_len ▸ h1) := by
              simpa [hdz_len] using hu
            rw [hu', hdz1, hx_eq, sub_self]
          · have hu := evalVec_unitVec dz (2 * st.vtx + 1) (hdz_len ▸ h2)
            have hu' : evalVec (unitVec (2 * nVerts) (2 * st.vtx + 1)) dz = dz[2 * st.vtx + 1]'(hdz_len ▸ h2) := by
              simpa [hdz_len] using hu
            rw [hu', hdz2, hy_eq, sub_self]

lemma checkExprs_sound {G : Type*} [AddCommGroup G] (len : Nat)
    (z z' : List G) (hz : z.length = len) (hz' : z'.length = len)
    (cur : List Vec)
    (hcur_len : ∀ v ∈ cur, v.length = len)
    (hcur_zero : ∀ v ∈ cur, evalVec v (List.zipWith (· - ·) z z') = 0)
    (target : List Vec) (exprs : List (List Int))
    (hok : checkExprs len cur target exprs = true) :
    evalSub target z = evalSub target z' := by
  induction target generalizing exprs with
  | nil => simp [evalSub]
  | cons tv tvs ih =>
    cases exprs with
    | nil => simp [checkExprs] at hok
    | cons cs es =>
      simp only [checkExprs, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨_, hlin⟩, hrest⟩ := hok
      simp only [evalSub, List.map_cons, List.cons.injEq]
      refine ⟨?_, ih es hrest⟩
      have hdz_len : (List.zipWith (· - ·) z z').length = len := by simp [hz, hz']
      have hlc := evalVec_linComb_zero len cs cur (List.zipWith (· - ·) z z') hdz_len hcur_len hcur_zero
      rw [hlin, evalVec_zipWith_sub tv z z' (hz.trans hz'.symm)] at hlc
      exact sub_eq_zero.mp hlc

theorem checkWitness_sound {G : Type*} [AddCommGroup G] (nVerts : Nat)
    (rels : List Vec) (z z' : List G) (hz : z.length = 2 * nVerts) (hz' : z'.length = 2 * nVerts)
    (hrels : ∀ r ∈ rels, evalVec r z = 0 ∧ evalVec r z' = 0)
    (hdi : ∀ (v : Nat) (h1 : 2 * v < 2 * nVerts) (h2 : 2 * v + 1 < 2 * nVerts),
      z[2 * v]'(hz ▸ h1) - z[2 * v + 1]'(hz ▸ h2) =
      z'[2 * v]'(hz' ▸ h1) - z'[2 * v + 1]'(hz' ▸ h2) →
      z[2 * v]'(hz ▸ h1) = z'[2 * v]'(hz' ▸ h1) ∧
      z[2 * v + 1]'(hz ▸ h2) = z'[2 * v + 1]'(hz' ▸ h2))
    (target source : List Vec) (w : Witness)
    (hok : checkWitness nVerts rels target source w = true)
    (heq : evalSub source z = evalSub source z') :
    evalSub target z = evalSub target z' := by
  unfold checkWitness at hok
  dsimp only at hok
  split_ifs at hok with hlen_b
  · have hlen : ∀ v ∈ rels ++ source, v.length = 2 * nVerts := fun v hv => by
      simpa using List.all_eq_true.mp hlen_b v hv
    have hzero : ∀ v ∈ rels ++ source, evalVec v (List.zipWith (· - ·) z z') = 0 := by
      intro v hv
      rw [evalVec_zipWith_sub v z z' (hz.trans hz'.symm)]
      rw [List.mem_append] at hv
      rcases hv with hr | hs
      · rw [(hrels v hr).1, (hrels v hr).2, sub_self]
      · have heval : evalVec v z = evalVec v z' := by
          clear hok hlen_b hlen
          induction source with
          | nil => simp at hs
          | cons u us ih =>
            simp only [evalSub, List.map_cons, List.cons.injEq] at heq
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact heq.1
            · exact ih heq.2 hs'
        rw [heval, sub_self]
    cases hu : checkUnlocks nVerts w.unlocks (rels ++ source) with
    | none => simp [hu] at hok
    | some cur =>
      rw [hu] at hok
      obtain ⟨hcur_len, hcur_zero⟩ := checkUnlocks_sound nVerts z z' hz hz' hdi w.unlocks (rels ++ source) cur hu hlen hzero
      exact checkExprs_sound (2 * nVerts) z z' hz hz' cur hcur_len hcur_zero target w.exprs hok


structure DiffInjTower (G : Type) [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    (μ₀ : FinProb Ω₀) (X₀ Y₀ : Ω₀ → G) (n : Nat) where
  Ω : Type
  instFin : Fintype Ω
  μ : FinProb Ω
  Z : Ω → List G
  hlen : ∀ ω, (Z ω).length = 2 * n
  hmarg : ∀ (v : Nat) (h1 : 2 * v < 2 * n) (h2 : 2 * v + 1 < 2 * n),
    SameLaw μ (fun ω => ((Z ω)[2 * v]'(hlen ω ▸ h1), (Z ω)[2 * v + 1]'(hlen ω ▸ h2)))
              μ₀ (fun ω => (X₀ ω, Y₀ ω))

attribute [instance] DiffInjTower.instFin

lemma diffInj_of_sameLaw {G Ω₀ Ω : Type} [AddCommGroup G] [Fintype Ω₀] [Fintype Ω]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G}
    (hdi₀ : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X₀ ω₁ - Y₀ ω₁ = X₀ ω₂ - Y₀ ω₂ →
      X₀ ω₁ = X₀ ω₂ ∧ Y₀ ω₁ = Y₀ ω₂)
    {μ : FinProb Ω} {X Y : Ω → G}
    (hlaw : SameLaw μ (fun ω => (X ω, Y ω)) μ₀ (fun ω => (X₀ ω, Y₀ ω)))
    {ω₁ ω₂ : Ω} (h1 : 0 < μ.p ω₁) (h2 : 0 < μ.p ω₂)
    (hdiff : X ω₁ - Y ω₁ = X ω₂ - Y ω₂) :
    X ω₁ = X ω₂ ∧ Y ω₁ = Y ω₂ := by
  have hm1 : 0 < mass μ₀ (fun ω => (X₀ ω, Y₀ ω)) (X ω₁, Y ω₁) := by
    rw [← hlaw]; exact (mass_pos_iff _ _ _).mpr ⟨ω₁, rfl, h1⟩
  have hm2 : 0 < mass μ₀ (fun ω => (X₀ ω, Y₀ ω)) (X ω₂, Y ω₂) := by
    rw [← hlaw]; exact (mass_pos_iff _ _ _).mpr ⟨ω₂, rfl, h2⟩
  obtain ⟨a₁, ha₁_eq, ha₁_pos⟩ := (mass_pos_iff _ _ _).mp hm1
  obtain ⟨a₂, ha₂_eq, ha₂_pos⟩ := (mass_pos_iff _ _ _).mp hm2
  have hx1 : X₀ a₁ = X ω₁ := (Prod.mk.inj ha₁_eq).1
  have hy1 : Y₀ a₁ = Y ω₁ := (Prod.mk.inj ha₁_eq).2
  have hx2 : X₀ a₂ = X ω₂ := (Prod.mk.inj ha₂_eq).1
  have hy2 : Y₀ a₂ = Y ω₂ := (Prod.mk.inj ha₂_eq).2
  have h := hdi₀ a₁ a₂ ha₁_pos ha₂_pos (by rw [hx1, hy1, hx2, hy2, hdiff])
  exact ⟨hx1.symm.trans (h.1.trans hx2), hy1.symm.trans (h.2.trans hy2)⟩

noncomputable def HT {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G} {n : Nat}
    (T : DiffInjTower G μ₀ X₀ Y₀ n) (U : List Vec) : ℝ :=
  H T.μ (fun ω => evalSub U (T.Z ω))

lemma HT_nonneg {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G} {n : Nat}
    (T : DiffInjTower G μ₀ X₀ Y₀ n) (U : List Vec) : 0 ≤ HT T U :=
  H_nonneg T.μ _

lemma HT_nil {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G} {n : Nat}
    (T : DiffInjTower G μ₀ X₀ Y₀ n) : HT T [] = 0 :=
  H_const T.μ ([] : List G)

lemma HT_le_of_witness {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G}
    (hdi₀ : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X₀ ω₁ - Y₀ ω₁ = X₀ ω₂ - Y₀ ω₂ →
      X₀ ω₁ = X₀ ω₂ ∧ Y₀ ω₁ = Y₀ ω₂)
    {n : Nat} (T : DiffInjTower G μ₀ X₀ Y₀ n) (rels : List Vec)
    (hrels : ∀ r ∈ rels, ∀ ω, 0 < T.μ.p ω → evalVec r (T.Z ω) = 0)
    (target source : List Vec) (w : Witness)
    (hok : checkWitness n rels target source w = true) :
    HT T target ≤ HT T source := by
  unfold HT
  apply H_le_of_determines
  intro ω₁ ω₂ h1 h2 heq
  exact checkWitness_sound n rels (T.Z ω₁) (T.Z ω₂) (T.hlen ω₁) (T.hlen ω₂)
    (fun r hr => ⟨hrels r hr ω₁ h1, hrels r hr ω₂ h2⟩)
    (fun v hv1 hv2 hdiff => diffInj_of_sameLaw hdi₀ (T.hmarg v hv1 hv2) h1 h2 hdiff)
    target source w hok heq

lemma HT_eq_of_equiv {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G}
    (hdi₀ : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X₀ ω₁ - Y₀ ω₁ = X₀ ω₂ - Y₀ ω₂ →
      X₀ ω₁ = X₀ ω₂ ∧ Y₀ ω₁ = Y₀ ω₂)
    {n : Nat} (T : DiffInjTower G μ₀ X₀ Y₀ n) (rels : List Vec)
    (hrels : ∀ r ∈ rels, ∀ ω, 0 < T.μ.p ω → evalVec r (T.Z ω) = 0)
    (a b : List Vec) (ew : EquivWitness)
    (hok : checkEquiv n rels a b ew = true) :
    HT T a = HT T b := by
  simp only [checkEquiv, Bool.and_eq_true] at hok
  exact le_antisymm (HT_le_of_witness hdi₀ T rels hrels a b ew.fwd hok.1)
    (HT_le_of_witness hdi₀ T rels hrels b a ew.bwd hok.2)

lemma HT_submod_of_witnesses {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G}
    (hdi₀ : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X₀ ω₁ - Y₀ ω₁ = X₀ ω₂ - Y₀ ω₂ →
      X₀ ω₁ = X₀ ω₂ ∧ Y₀ ω₁ = Y₀ ω₂)
    {n : Nat} (T : DiffInjTower G μ₀ X₀ Y₀ n) (rels : List Vec)
    (hrels : ∀ r ∈ rels, ∀ ω, 0 < T.μ.p ω → evalVec r (T.Z ω) = 0)
    (us ui u1 u2 : List Vec) (ws wi1 wi2 : Witness)
    (hws : checkWitness n rels us (u1 ++ u2) ws = true)
    (hwi1 : checkWitness n rels ui u1 wi1 = true)
    (hwi2 : checkWitness n rels ui u2 wi2 = true) :
    HT T us + HT T ui ≤ HT T u1 + HT T u2 := by
  have hsub := H_submodularity T.μ
    (fun ω => evalSub u1 (T.Z ω)) (fun ω => evalSub u2 (T.Z ω)) (fun ω => evalSub ui (T.Z ω))
  have h1 : H T.μ (fun ω => (evalSub u1 (T.Z ω), evalSub ui (T.Z ω))) = HT T u1 := by
    apply H_eq_of_same_partition
    intro ω₁ ω₂ hp1 hp2
    constructor
    · intro h; exact (Prod.mk.inj h).1
    · intro h
      refine Prod.ext h ?_
      exact checkWitness_sound n rels (T.Z ω₁) (T.Z ω₂) (T.hlen ω₁) (T.hlen ω₂)
        (fun r hr => ⟨hrels r hr ω₁ hp1, hrels r hr ω₂ hp2⟩)
        (fun v hv1 hv2 hd => diffInj_of_sameLaw hdi₀ (T.hmarg v hv1 hv2) hp1 hp2 hd)
        ui u1 wi1 hwi1 h
  have h2 : H T.μ (fun ω => (evalSub u2 (T.Z ω), evalSub ui (T.Z ω))) = HT T u2 := by
    apply H_eq_of_same_partition
    intro ω₁ ω₂ hp1 hp2
    constructor
    · intro h; exact (Prod.mk.inj h).1
    · intro h
      refine Prod.ext h ?_
      exact checkWitness_sound n rels (T.Z ω₁) (T.Z ω₂) (T.hlen ω₁) (T.hlen ω₂)
        (fun r hr => ⟨hrels r hr ω₁ hp1, hrels r hr ω₂ hp2⟩)
        (fun v hv1 hv2 hd => diffInj_of_sameLaw hdi₀ (T.hmarg v hv1 hv2) hp1 hp2 hd)
        ui u2 wi2 hwi2 h
  have h12 : H T.μ (fun ω => ((evalSub u1 (T.Z ω), evalSub u2 (T.Z ω)), evalSub ui (T.Z ω))) =
      HT T (u1 ++ u2) := by
    apply H_eq_of_same_partition
    intro ω₁ ω₂ hp1 hp2
    have happ : ∀ ω, evalSub (u1 ++ u2) (T.Z ω) = evalSub u1 (T.Z ω) ++ evalSub u2 (T.Z ω) :=
      fun ω => List.map_append
    have hlen1 : (evalSub u1 (T.Z ω₁)).length = (evalSub u1 (T.Z ω₂)).length := by simp [evalSub]
    constructor
    · intro h
      have h12' := (Prod.mk.inj h).1
      rw [happ, happ, (Prod.mk.inj h12').1, (Prod.mk.inj h12').2]
    · intro h
      rw [happ, happ] at h
      obtain ⟨hu1, hu2⟩ := List.append_inj h hlen1
      refine Prod.ext (Prod.ext hu1 hu2) ?_
      exact checkWitness_sound n rels (T.Z ω₁) (T.Z ω₂) (T.hlen ω₁) (T.hlen ω₂)
        (fun r hr => ⟨hrels r hr ω₁ hp1, hrels r hr ω₂ hp2⟩)
        (fun v hv1 hv2 hd => diffInj_of_sameLaw hdi₀ (T.hmarg v hv1 hv2) hp1 hp2 hd)
        ui u1 wi1 hwi1 hu1
  have hs : HT T us ≤ HT T (u1 ++ u2) := HT_le_of_witness hdi₀ T rels hrels us (u1 ++ u2) ws hws
  have hsub' : HT T (u1 ++ u2) + HT T ui ≤ HT T u1 + HT T u2 := by
    rw [← h12, ← h1, ← h2]; exact hsub
  linarith


def baseTower {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    (μ₀ : FinProb Ω₀) (X₀ Y₀ : Ω₀ → G) : DiffInjTower G μ₀ X₀ Y₀ 1 where
  Ω := Ω₀
  instFin := inferInstance
  μ := μ₀
  Z := fun ω => [X₀ ω, Y₀ ω]
  hlen := fun _ => rfl
  hmarg := fun v h1 h2 => by
    have hv0 : v = 0 := by omega
    subst hv0
    intro a; rfl

def flattenPairs {G : Type} : List (G × G) → List G
  | [] => []
  | (x, y) :: rest => x :: y :: flattenPairs rest

lemma length_flattenPairs {G : Type} (l : List (G × G)) :
    (flattenPairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    simp only [flattenPairs, List.length_cons, ih]; omega

lemma getElem_flattenPairs_even {G : Type} (l : List (G × G)) (k : Nat) (hk : k < l.length) :
    (flattenPairs l)[2 * k]'(by rw [length_flattenPairs]; omega) = l[k].1 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [flattenPairs, List.length_cons] at hk ⊢
      have hidx : 2 * (k' + 1) = (2 * k') + 2 := by omega
      simpa [hidx] using ih k' (by omega)

lemma getElem_flattenPairs_odd {G : Type} (l : List (G × G)) (k : Nat) (hk : k < l.length) :
    (flattenPairs l)[2 * k + 1]'(by rw [length_flattenPairs]; omega) = l[k].2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [flattenPairs, List.length_cons] at hk ⊢
      have hidx : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
      simpa [hidx] using ih k' (by omega)

lemma slopeVec_split {n m vtx : Nat} (hv : vtx < n) (a b : Int) :
    slopeVec (2 * (n + m)) vtx a b = slopeVec (2 * n) vtx a b ++ List.replicate (2 * m) 0 := by
  unfold slopeVec
  rw [show 2 * (n + m) = 2 * n + 2 * m by omega, List.range_add, List.map_append]
  congr 1
  rw [List.map_map]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_map, Function.comp_apply, List.getElem_range, List.getElem_replicate]
  have h1 : (2 * n + i == 2 * vtx) = false := by simp; omega
  have h2 : (2 * n + i == 2 * vtx + 1) = false := by simp; omega
  simp [h1, h2]

lemma evalVec_remapVecOnU {G : Type*} [AddCommGroup G] (n oldN : Nat) (U : List Nat)
    (hU : ∀ u ∈ U, u < oldN) (hU_nd : U.Nodup) (hle : oldN + U.length ≤ n)
    (v : Vec) (hv_len : v.length = 2 * n) (hv_supp : vecSupportedOnU U v = true)
    (z_old : List G) (hz_old : z_old.length = 2 * oldN)
    (z_new : List G) (hz_new : z_new.length = 2 * U.length)
    (z_tail : List G) (hz_tail : z_tail.length = 2 * (n - (oldN + U.length)))
    (z_src : List G) (hz_src : z_src.length = 2 * n)
    (hmatch : ∀ (k : Nat) (hk : k < U.length),
      z_new[2 * k]'(by omega) = z_src[2 * U[k]]'(by have := hU U[k] (List.getElem_mem hk); omega) ∧
      z_new[2 * k + 1]'(by omega) = z_src[2 * U[k] + 1]'(by have := hU U[k] (List.getElem_mem hk); omega)) :
    evalVec (remapVecOnU (2 * n) oldN U v) (z_old ++ z_new ++ z_tail) = evalVec v z_src := by
  set z := z_old ++ z_new ++ z_tail
  have hz_len : z.length = 2 * n := by simp [z, hz_old, hz_new, hz_tail]; omega
  unfold remapVecOnU
  have hL : evalVec ((List.range (2 * n)).map fun i =>
      if 2 * oldN ≤ i && i < 2 * (oldN + U.length) then
        let k := (i - 2 * oldN) / 2
        let par := (i - 2 * oldN) % 2
        match U[k]? with
        | some u => v.getD (2 * u + par) 0
        | none => 0
      else 0) z =
      ∑ k : Fin U.length,
        (v.getD (2 * U[k.1]) 0 • z_src[2 * U[k.1]]'(by have := hU U[k.1] (List.getElem_mem k.2); omega) +
         v.getD (2 * U[k.1] + 1) 0 • z_src[2 * U[k.1] + 1]'(by have := hU U[k.1] (List.getElem_mem k.2); omega)) := by
    have hmr := evalVec_map_range (fun i =>
      if 2 * oldN ≤ i && i < 2 * (oldN + U.length) then
        let k := (i - 2 * oldN) / 2
        let par := (i - 2 * oldN) % 2
        match U[k]? with
        | some u => v.getD (2 * u + par) 0
        | none => 0
      else 0) z
    have hmr' : evalVec ((List.range (2 * n)).map fun i =>
      if 2 * oldN ≤ i && i < 2 * (oldN + U.length) then
        let k := (i - 2 * oldN) / 2
        let par := (i - 2 * oldN) % 2
        match U[k]? with
        | some u => v.getD (2 * u + par) 0
        | none => 0
      else 0) z = ∑ i : Fin z.length,
        (if 2 * oldN ≤ i.1 && i.1 < 2 * (oldN + U.length) then
          let k := (i.1 - 2 * oldN) / 2
          let par := (i.1 - 2 * oldN) % 2
          match U[k]? with
          | some u => v.getD (2 * u + par) 0
          | none => 0
        else 0) • z[i.1] := by
      simpa [hz_len] using hmr
    let emb0 : Fin U.length → Fin z.length := fun k => ⟨2 * oldN + 2 * k.1, by omega⟩
    let emb1 : Fin U.length → Fin z.length := fun k => ⟨2 * oldN + 2 * k.1 + 1, by omega⟩
    let S0 : Finset (Fin z.length) := Finset.univ.image emb0
    let S1 : Finset (Fin z.length) := Finset.univ.image emb1
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨k0, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨k1, _, heq⟩
      have := congrArg Fin.val heq; simp [emb0, emb1] at this; omega
    have hinj0 : Function.Injective emb0 := fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [emb0] at this; omega)
    have hinj1 : Function.Injective emb1 := fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [emb1] at this; omega)
    rw [hmr']
    rw [← Finset.sum_subset (Finset.subset_univ (S0 ∪ S1))]
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj0 h),
          Finset.sum_image (fun a _ b _ h => hinj1 h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.2
      have hz0 : z[(emb0 k).1]'(emb0 k).2 = z_new[2 * k.1]'(by omega) := by
        simp only [z, emb0]
        rw [List.getElem_append_left (by simp [hz_old, hz_new]),
            List.getElem_append_right (by omega)]
        congr 1; omega
      have hz1 : z[(emb1 k).1]'(emb1 k).2 = z_new[2 * k.1 + 1]'(by omega) := by
        simp only [z, emb1]
        rw [List.getElem_append_left (by simp [hz_old, hz_new]; omega),
            List.getElem_append_right (by omega)]
        congr 1; omega
      have hcond0 : (2 * oldN ≤ (emb0 k).1 && (emb0 k).1 < 2 * (oldN + U.length)) = true := by
        simp [emb0]; omega
      have hcond1 : (2 * oldN ≤ (emb1 k).1 && (emb1 k).1 < 2 * (oldN + U.length)) = true := by
        simp [emb1]; omega
      have hd0 : ((emb0 k).1 - 2 * oldN) / 2 = k.1 := by simp [emb0]
      have hm0 : ((emb0 k).1 - 2 * oldN) % 2 = 0 := by simp [emb0]
      have hd1 : ((emb1 k).1 - 2 * oldN) / 2 = k.1 := by simp [emb1]; omega
      have hm1 : ((emb1 k).1 - 2 * oldN) % 2 = 1 := by simp [emb1]; omega
      simp only [hcond0, hcond1, ↓reduceIte, hd0, hm0, hd1, hm1, List.getElem?_eq_getElem hk, add_zero,
        hz0, hz1, (hmatch k.1 hk).1, (hmatch k.1 hk).2]
    · intro x _ hx
      simp only [Finset.mem_union, S0, S1, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hx
      by_cases hrange : 2 * oldN ≤ x.1 ∧ x.1 < 2 * (oldN + U.length)
      · exfalso
        have hk : (x.1 - 2 * oldN) / 2 < U.length := by omega
        by_cases hpar : (x.1 - 2 * oldN) % 2 = 0
        · exact hx.1 ⟨⟨(x.1 - 2 * oldN) / 2, hk⟩, Fin.ext (by simp [emb0]; omega)⟩
        · exact hx.2 ⟨⟨(x.1 - 2 * oldN) / 2, hk⟩, Fin.ext (by simp [emb1]; omega)⟩
      · have hbf : (2 * oldN ≤ x.1 && x.1 < 2 * (oldN + U.length)) = false := by
          simp; omega
        simp [hbf]
  rw [hL, evalVec_eq_sum_getElem v z_src (hv_len.trans hz_src.symm)]
  let embR0 : Fin U.length → Fin z_src.length := fun k => ⟨2 * U[k.1], by have := hU U[k.1] (List.getElem_mem k.2); omega⟩
  let embR1 : Fin U.length → Fin z_src.length := fun k => ⟨2 * U[k.1] + 1, by have := hU U[k.1] (List.getElem_mem k.2); omega⟩
  let R0 : Finset (Fin z_src.length) := Finset.univ.image embR0
  let R1 : Finset (Fin z_src.length) := Finset.univ.image embR1
  have hdisjR : Disjoint R0 R1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_image.mp hx0 with ⟨k0, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨k1, _, heq⟩
    have := congrArg Fin.val heq; simp [embR0, embR1] at this; omega
  have hinjR0 : Function.Injective embR0 := fun a b h => by
    have := congrArg Fin.val h; simp [embR0] at this
    have hu : U[a.1] = U[b.1] := by omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff hU_nd).mp hu)
  have hinjR1 : Function.Injective embR1 := fun a b h => by
    have := congrArg Fin.val h; simp [embR1] at this
    have hu : U[a.1] = U[b.1] := by omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff hU_nd).mp hu)
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (R0 ∪ R1))]
  · rw [Finset.sum_union hdisjR, Finset.sum_image (fun a _ b _ h => hinjR0 h),
        Finset.sum_image (fun a _ b _ h => hinjR1 h), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    have hlt0 : 2 * U[k.1] < v.length := by have := hU U[k.1] (List.getElem_mem hk); omega
    have hlt1 : 2 * U[k.1] + 1 < v.length := by have := hU U[k.1] (List.getElem_mem hk); omega
    simp [embR0, embR1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1]
  · intro x _ hx
    simp only [Finset.mem_union, R0, R1, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hx
    have hxv : x.1 < v.length := by omega
    have hall := List.all_eq_true.mp hv_supp x.1 (List.mem_range.mpr hxv)
    have hget : v.getD x.1 0 = v[x.1]'hxv := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxv]
    by_cases h0 : v[x.1]'hxv = 0
    · simp [h0]
    · exfalso
      have hne0 : (v.getD x.1 0 == 0) = false := by rw [hget]; simp [h0]
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hall
      have hmemU : x.1 / 2 ∈ U := List.contains_iff_mem.mp hall
      obtain ⟨k, hk, hUk⟩ := List.getElem_of_mem hmemU
      by_cases hpar : x.1 % 2 = 0
      · exact hx.1 ⟨⟨k, hk⟩, Fin.ext (by simp [embR0, hUk]; omega)⟩
      · exact hx.2 ⟨⟨k, hk⟩, Fin.ext (by simp [embR1, hUk]; omega)⟩

structure ExtendedStep (G : Type) [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    (μ₀ : FinProb Ω₀) (X₀ Y₀ : Ω₀ → G) {n : Nat}
    (T : DiffInjTower G μ₀ X₀ Y₀ n) (st : CopyStep) where
  T' : DiffInjTower G μ₀ X₀ Y₀ (n + st.U.length)
  sameLaw_old : SameLaw T'.μ (fun ω => (T'.Z ω).take (2 * n)) T.μ T.Z
  sameLaw_new : SameLaw T'.μ (fun ω => (T'.Z ω).drop (2 * n))
    T.μ (fun ω => flattenPairs (st.U.map (fun u => ((T.Z ω).getD (2 * u) 0, (T.Z ω).getD (2 * u + 1) 0))))
  ci_eq :
    H T'.μ T'.Z + H T'.μ (fun ω => evalSub (condSub (2 * (n + st.U.length)) st.V) (T'.Z ω)) =
    H T'.μ (fun ω => (T'.Z ω).take (2 * n)) +
    H T'.μ (fun ω => ((T'.Z ω).drop (2 * n), evalSub (condSub (2 * (n + st.U.length)) st.V) (T'.Z ω)))
  supp_old : ∀ ω, 0 < T'.μ.p ω → ∃ ω₁, 0 < T.μ.p ω₁ ∧ (T'.Z ω).take (2 * n) = T.Z ω₁
  supp_new : ∀ ω, 0 < T'.μ.p ω → ∃ ω₂, 0 < T.μ.p ω₂ ∧
    (T'.Z ω).drop (2 * n) = flattenPairs (st.U.map (fun u => ((T.Z ω₂).getD (2 * u) 0, (T.Z ω₂).getD (2 * u + 1) 0))) ∧
    evalSub (condSub (2 * n) st.V) ((T'.Z ω).take (2 * n)) = evalSub (condSub (2 * n) st.V) (T.Z ω₂)

noncomputable def extendTower {G : Type} [AddCommGroup G] {Ω₀ : Type} [Fintype Ω₀]
    {μ₀ : FinProb Ω₀} {X₀ Y₀ : Ω₀ → G} {n : Nat}
    (T : DiffInjTower G μ₀ X₀ Y₀ n) (st : CopyStep)
    (hU : ∀ u ∈ st.U, u < n) (hV : ∀ p ∈ st.V, p.1 < n) :
    ExtendedStep G μ₀ X₀ Y₀ T st := by
  let fX : T.Ω → List (G × G) :=
    fun ω => st.U.map (fun u => ((T.Z ω).getD (2 * u) 0, (T.Z ω).getD (2 * u + 1) 0))
  let fY : T.Ω → List G := fun ω => evalSub (condSub (2 * n) st.V) (T.Z ω)
  let fZ : T.Ω → List G := T.Z
  have hcopy := copy_lemma T.μ fX fY fZ
  let μ' : FinProb (T.Ω × T.Ω) := Classical.choose hcopy
  have hspec := Classical.choose_spec hcopy
  obtain ⟨hlaw1, hlaw2, hci, hsupp⟩ := hspec
  let Z' : T.Ω × T.Ω → List G := fun ω => T.Z ω.1 ++ flattenPairs (fX ω.2)
  have hlen' : ∀ ω, (Z' ω).length = 2 * (n + st.U.length) := fun ω => by
    simp only [Z', List.length_append, T.hlen ω.1, length_flattenPairs, fX, List.length_map]; omega
  have htake : ∀ ω, (Z' ω).take (2 * n) = T.Z ω.1 := fun ω => by
    simp [Z', T.hlen ω.1]
  have hdrop : ∀ ω, (Z' ω).drop (2 * n) = flattenPairs (fX ω.2) := fun ω => by
    simp [Z', T.hlen ω.1]
  have hsame_old : SameLaw μ' (fun ω => (Z' ω).take (2 * n)) T.μ T.Z := by
    have h := sameLaw_comp hlaw1 (fun t => t.2.2)
    have heq1 : (fun ω => (Z' ω).take (2 * n)) = (fun t => t.2.2) ∘ (fun ω => (fX ω.1, fY ω.1, fZ ω.1)) := by
      funext ω; exact htake ω
    have heq2 : T.Z = (fun t => t.2.2) ∘ (fun ω => (fX ω, fY ω, fZ ω)) := rfl
    rw [heq1, heq2]; exact h
  have hsame_new : SameLaw μ' (fun ω => (Z' ω).drop (2 * n)) T.μ (fun ω => flattenPairs (fX ω)) := by
    have h := sameLaw_comp hlaw2 (fun t => flattenPairs t.1)
    have heq1 : (fun ω => (Z' ω).drop (2 * n)) = (fun t => flattenPairs t.1) ∘ (fun ω => (fX ω.2, fY ω.1)) := by
      funext ω; exact hdrop ω
    have heq2 : (fun ω => flattenPairs (fX ω)) = (fun t => flattenPairs t.1) ∘ (fun ω => (fX ω, fY ω)) := rfl
    rw [heq1, heq2]; exact h
  have hmarg' : ∀ (v : Nat) (h1 : 2 * v < 2 * (n + st.U.length)) (h2 : 2 * v + 1 < 2 * (n + st.U.length)),
      SameLaw μ' (fun ω => ((Z' ω)[2 * v]'(hlen' ω ▸ h1), (Z' ω)[2 * v + 1]'(hlen' ω ▸ h2)))
                 μ₀ (fun ω => (X₀ ω, Y₀ ω)) := by
    intro v h1 h2
    by_cases hvn : v < n
    · have h1n : 2 * v < 2 * n := by omega
      have h2n : 2 * v + 1 < 2 * n := by omega
      have hcomp := sameLaw_comp hsame_old (fun l => (l.getD (2 * v) 0, l.getD (2 * v + 1) 0))
      have heq1 : (fun ω => ((Z' ω)[2 * v]'(hlen' ω ▸ h1), (Z' ω)[2 * v + 1]'(hlen' ω ▸ h2))) =
          (fun l => (l.getD (2 * v) 0, l.getD (2 * v + 1) 0)) ∘ (fun ω => (Z' ω).take (2 * n)) := by
        funext ω
        simp only [Function.comp_apply, htake ω, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (T.hlen ω.1 ▸ h1n), List.getElem?_eq_getElem (T.hlen ω.1 ▸ h2n),
          Option.getD_some, Z', List.getElem_append_left (T.hlen ω.1 ▸ h1n),
          List.getElem_append_left (T.hlen ω.1 ▸ h2n)]
      have heq2 : (fun ω => ((T.Z ω)[2 * v]'(T.hlen ω ▸ h1n), (T.Z ω)[2 * v + 1]'(T.hlen ω ▸ h2n))) =
          (fun l => (l.getD (2 * v) 0, l.getD (2 * v + 1) 0)) ∘ T.Z := by
        funext ω
        simp only [Function.comp_apply, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (T.hlen ω ▸ h1n), List.getElem?_eq_getElem (T.hlen ω ▸ h2n),
          Option.getD_some]
      rw [heq1]
      intro a; exact (hcomp a).trans (by rw [← heq2]; exact T.hmarg v h1n h2n a)
    · let k := v - n
      have hk : k < st.U.length := by omega
      let u := st.U[k]
      have hu_lt : u < n := hU u (List.getElem_mem hk)
      have hu1 : 2 * u < 2 * n := by omega
      have hu2 : 2 * u + 1 < 2 * n := by omega
      have hcomp := sameLaw_comp hlaw2 (fun t => t.1.getD k (0, 0))
      have heq1 : (fun ω => ((Z' ω)[2 * v]'(hlen' ω ▸ h1), (Z' ω)[2 * v + 1]'(hlen' ω ▸ h2))) =
          (fun t => t.1.getD k (0, 0)) ∘ (fun ω => (fX ω.2, fY ω.1)) := by
        funext ω
        simp only [Function.comp_apply, Z', List.getD_eq_getElem?_getD]
        have hlenZ : (T.Z ω.1).length = 2 * n := T.hlen ω.1
        have hge1 : (T.Z ω.1).length ≤ 2 * v := by omega
        have hge2 : (T.Z ω.1).length ≤ 2 * v + 1 := by omega
        rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
        have hidx1 : 2 * v - (T.Z ω.1).length = 2 * k := by omega
        have hidx2 : 2 * v + 1 - (T.Z ω.1).length = 2 * k + 1 := by omega
        have hfk : k < (fX ω.2).length := by simp [fX, hk]
        have hfe := getElem_flattenPairs_even (fX ω.2) k hfk
        have hfo := getElem_flattenPairs_odd (fX ω.2) k hfk
        simp only [hidx1, hidx2, hfe, hfo, List.getElem?_eq_getElem hfk, Option.getD_some]
      have heq2 : (fun ω => ((T.Z ω)[2 * u]'(T.hlen ω ▸ hu1), (T.Z ω)[2 * u + 1]'(T.hlen ω ▸ hu2))) =
          (fun t => t.1.getD k (0, 0)) ∘ (fun ω => (fX ω, fY ω)) := by
        funext ω
        have hfk : k < (fX ω).length := by simp [fX, hk]
        have hu1' : 2 * st.U[k] < (T.Z ω).length := T.hlen ω ▸ hu1
        have hu2' : 2 * st.U[k] + 1 < (T.Z ω).length := T.hlen ω ▸ hu2
        change ((T.Z ω)[2 * u]'(T.hlen ω ▸ hu1), (T.Z ω)[2 * u + 1]'(T.hlen ω ▸ hu2)) = (fX ω).getD k (0, 0)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfk, Option.getD_some]
        simp only [fX, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hu1', List.getElem?_eq_getElem hu2', Option.getD_some, u]
      rw [heq1]
      intro a; exact (hcomp a).trans (by rw [← heq2]; exact T.hmarg u hu1 hu2 a)
  have hcond_eq : ∀ ω, evalSub (condSub (2 * (n + st.U.length)) st.V) (Z' ω) = fY ω.1 := by
    intro ω
    simp only [evalSub, condSub, fY, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply]
    rw [slopeVec_split (hV p hp) p.2.1 p.2.2]
    have hlen_l : (slopeVec (2 * n) p.1 p.2.1 p.2.2).length = (T.Z ω.1).length := by
      simp [slopeVec, T.hlen ω.1]
    have hlen_r : (flattenPairs (fX ω.2)).length = 2 * st.U.length := by
      simp [length_flattenPairs, fX]
    simpa [Z', hlen_r] using evalVec_padRight (slopeVec (2 * n) p.1 p.2.1 p.2.2) (T.Z ω.1) (flattenPairs (fX ω.2)) hlen_l
  have hflat_inj : ∀ l₁ l₂ : List (G × G), l₁.length = l₂.length → flattenPairs l₁ = flattenPairs l₂ → l₁ = l₂ := by
    intro l₁ l₂ hl hfl
    refine List.ext_getElem hl fun k hk1 hk2 => ?_
    have he := congrArg (fun l => l.getD (2 * k) 0) hfl
    have ho := congrArg (fun l => l.getD (2 * k + 1) 0) hfl
    have h1e : 2 * k < (flattenPairs l₁).length := by rw [length_flattenPairs]; omega
    have h2e : 2 * k < (flattenPairs l₂).length := by rw [length_flattenPairs]; omega
    have h1o : 2 * k + 1 < (flattenPairs l₁).length := by rw [length_flattenPairs]; omega
    have h2o : 2 * k + 1 < (flattenPairs l₂).length := by rw [length_flattenPairs]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1e, List.getElem?_eq_getElem h2e,
      List.getElem?_eq_getElem h1o, List.getElem?_eq_getElem h2o, Option.getD_some] at he ho
    rw [getElem_flattenPairs_even l₁ k hk1, getElem_flattenPairs_even l₂ k hk2] at he
    rw [getElem_flattenPairs_odd l₁ k hk1, getElem_flattenPairs_odd l₂ k hk2] at ho
    exact Prod.ext he ho
  have hci_final :
      H μ' Z' + H μ' (fun ω => evalSub (condSub (2 * (n + st.U.length)) st.V) (Z' ω)) =
      H μ' (fun ω => (Z' ω).take (2 * n)) +
      H μ' (fun ω => ((Z' ω).drop (2 * n), evalSub (condSub (2 * (n + st.U.length)) st.V) (Z' ω))) := by
    have h1 : H μ' Z' = H μ' (fun ω => ((fX ω.1, fZ ω.1), (fX ω.2, fY ω.1))) := by
      apply H_eq_of_same_partition
      intro ω₁ ω₂ _ _
      have hlen1 : (T.Z ω₁.1).length = (T.Z ω₂.1).length := (T.hlen _).trans (T.hlen _).symm
      constructor
      · intro h
        obtain ⟨hz1, hfx2⟩ := List.append_inj h hlen1
        have hfx2_eq := hflat_inj (fX ω₁.2) (fX ω₂.2) (by simp [fX]) hfx2
        exact Prod.ext (Prod.ext (by simp [fX, hz1]) hz1) (Prod.ext hfx2_eq (by simp [fY, hz1]))
      · intro h
        have hz1 : T.Z ω₁.1 = T.Z ω₂.1 := (Prod.mk.inj (Prod.mk.inj h).1).2
        have hfx2 : fX ω₁.2 = fX ω₂.2 := (Prod.mk.inj (Prod.mk.inj h).2).1
        simp [Z', hz1, hfx2]
    have h2 : H μ' (fun ω => evalSub (condSub (2 * (n + st.U.length)) st.V) (Z' ω)) = H μ' (fun ω => fY ω.1) := by
      congr 1; funext ω; exact hcond_eq ω
    have h3 : H μ' (fun ω => (Z' ω).take (2 * n)) = H μ' (fun ω => ((fX ω.1, fZ ω.1), fY ω.1)) := by
      apply H_eq_of_same_partition
      intro ω₁ ω₂ _ _
      simp only [htake]
      constructor
      · intro hz1; exact Prod.ext (Prod.ext (by simp [fX, hz1]) hz1) (by simp [fY, hz1])
      · intro h; exact (Prod.mk.inj (Prod.mk.inj h).1).2
    have h4 : H μ' (fun ω => ((Z' ω).drop (2 * n), evalSub (condSub (2 * (n + st.U.length)) st.V) (Z' ω))) =
        H μ' (fun ω => (fX ω.2, fY ω.1)) := by
      apply H_eq_of_same_partition
      intro ω₁ ω₂ _ _
      simp only [hdrop, hcond_eq]
      constructor
      · intro h
        exact Prod.ext (hflat_inj (fX ω₁.2) (fX ω₂.2) (by simp [fX]) (Prod.mk.inj h).1) (Prod.mk.inj h).2
      · intro h
        exact Prod.ext (by rw [(Prod.mk.inj h).1]) (Prod.mk.inj h).2
    rw [h1, h2, h3, h4]
    exact hci
  exact
    { T' := { Ω := T.Ω × T.Ω, instFin := inferInstance, μ := μ', Z := Z', hlen := hlen', hmarg := hmarg' }
      sameLaw_old := hsame_old
      sameLaw_new := hsame_new
      ci_eq := hci_final
      supp_old := fun ω hp => ⟨ω.1, (hsupp ω hp).2.1, htake ω⟩
      supp_new := fun ω hp => ⟨ω.2, (hsupp ω hp).2.2, hdrop ω, by rw [htake ω]; exact (hsupp ω hp).1⟩ }


structure VarSpec where
  page : Option Nat
  vecs : List Vec

inductive EqRule
  | emptyZero (v : Nat)
  | marginal1v (vCanon vOther vtx : Nat) (a b : Int) (ewC ewO : EquivWitness)
  | rootCI (stepIdx vAll vV vOld vNewV : Nat)
      (ewAll ewV ewOld ewNewV : EquivWitness)
  | rootCopyEq (stepIdx v1 v2 : Nat) (srcVecs : List Vec) (ew1 ew2 : EquivWitness)
  | pageCI (pageIdx vAll vV vOld vNewV : Nat)
      (embAll embV embOld embNewV : Bool)
      (ewAll ewV ewOld ewNewV : EquivWitness)

inductive UbRule
  | slopeUb (slopeIdx v : Nat) (ew : EquivWitness)
  | monoRoot (vSmall vBig : Nat) (w : Witness)
  | submodRoot (vS vI v1 v2 : Nat) (ws wi1 wi2 : Witness)
  | submodPage (pageIdx vS vI v1 v2 : Nat)
      (eS eI e1 e2 : Bool)
      (ws wi1 wi2 : Witness)

structure C3bCert where
  rootSteps : List CopyStep
  pages : List (List (Nat × Int × Int))
  vars : List VarSpec
  objVar : Nat
  objEquiv : EquivWitness
  denom : Nat
  wX : Nat
  wY : Nat
  wXY : Nat
  eqs : List (Int × EqRule)
  ubs : List (Nat × UbRule)

def countRootVerts (steps : List CopyStep) : Nat :=
  steps.foldl (fun acc st => acc + st.U.length) 1

def stepStartVert (steps : List CopyStep) (idx : Nat) : Nat :=
  (steps.take idx).foldl (fun acc st => acc + st.U.length) 1

def liftVarToPage (nRoot : Nat) (vs : VarSpec) (pageIdx : Nat) (useCopy1 : Bool) : Option (List Vec) :=
  match vs.page with
  | some p => if p == pageIdx then some vs.vecs else none
  | none =>
    if vs.vecs.all (fun v => v.length == 2 * nRoot) then
      if useCopy1 then some (vs.vecs.map (padLeft (2 * nRoot)))
      else some (vs.vecs.map (padRight (4 * nRoot)))
    else none

def checkEqRule (cert : C3bCert) (nRoot : Nat) (rels0 : List Vec) (pageRels : List (List Vec)) : EqRule → Bool
  | .emptyZero v =>
    match cert.vars[v]? with
    | some vs => vs.page.isNone && vs.vecs.isEmpty
    | none => false
  | .marginal1v vC vO vtx a b ewC ewO =>
    vtx < nRoot &&
    match cert.vars[vC]?, cert.vars[vO]? with
    | some vsC, some vsO =>
      vsC.page.isNone && vsO.page.isNone &&
      checkEquiv nRoot rels0 vsC.vecs [slopeVec (2 * nRoot) 0 a b] ewC &&
      checkEquiv nRoot rels0 vsO.vecs [slopeVec (2 * nRoot) vtx a b] ewO
    | _, _ => false
  | .rootCI stepIdx vAll vV vOld vNewV ewAll ewV ewOld ewNewV =>
    match cert.rootSteps[stepIdx]?, cert.vars[vAll]?, cert.vars[vV]?, cert.vars[vOld]?, cert.vars[vNewV]? with
    | some st, some vsAll, some vsV, some vsOld, some vsNewV =>
      let oldN := stepStartVert cert.rootSteps stepIdx
      let newN := oldN + st.U.length
      let oldList := List.range oldN
      let newList := (List.range st.U.length).map (fun k => oldN + k)
      let allList := List.range newN
      vsAll.page.isNone && vsV.page.isNone && vsOld.page.isNone && vsNewV.page.isNone &&
      checkEquiv nRoot rels0 vsAll.vecs (vertsSub (2 * nRoot) allList) ewAll &&
      checkEquiv nRoot rels0 vsV.vecs (condSub (2 * nRoot) st.V) ewV &&
      checkEquiv nRoot rels0 vsOld.vecs (vertsSub (2 * nRoot) oldList) ewOld &&
      checkEquiv nRoot rels0 vsNewV.vecs (vertsSub (2 * nRoot) newList ++ condSub (2 * nRoot) st.V) ewNewV
    | _, _, _, _, _ => false
  | .rootCopyEq stepIdx v1 v2 srcVecs ew1 ew2 =>
    match cert.rootSteps[stepIdx]?, cert.vars[v1]?, cert.vars[v2]? with
    | some st, some vs1, some vs2 =>
      let oldN := stepStartVert cert.rootSteps stepIdx
      vs1.page.isNone && vs2.page.isNone &&
      listNodup st.U &&
      srcVecs.all (fun v => v.length == 2 * nRoot && vecSupportedOnU st.U v) &&
      checkEquiv nRoot rels0 vs1.vecs srcVecs ew1 &&
      checkEquiv nRoot rels0 vs2.vecs (remapSubOnU nRoot oldN st.U srcVecs) ew2
    | _, _, _ => false
  | .pageCI pageIdx vAll vV vOld vNewV eAll eV eOld eNewV ewAll ewV ewOld ewNewV =>
    match cert.pages[pageIdx]?, pageRels[pageIdx]?, cert.vars[vAll]?, cert.vars[vV]?, cert.vars[vOld]?, cert.vars[vNewV]? with
    | some pV, some relsP, some vsAll, some vsV, some vsOld, some vsNewV =>
      match liftVarToPage nRoot vsAll pageIdx eAll,
            liftVarToPage nRoot vsV pageIdx eV,
            liftVarToPage nRoot vsOld pageIdx eOld,
            liftVarToPage nRoot vsNewV pageIdx eNewV with
      | some bAll, some bV, some bOld, some bNewV =>
        let oldList := List.range nRoot
        let newList := (List.range nRoot).map (fun k => nRoot + k)
        let allList := List.range (2 * nRoot)
        checkEquiv (2 * nRoot) relsP bAll (vertsSub (4 * nRoot) allList) ewAll &&
        checkEquiv (2 * nRoot) relsP bV (condSub (4 * nRoot) pV) ewV &&
        checkEquiv (2 * nRoot) relsP bOld (vertsSub (4 * nRoot) oldList) ewOld &&
        checkEquiv (2 * nRoot) relsP bNewV (vertsSub (4 * nRoot) newList ++ condSub (4 * nRoot) pV) ewNewV
      | _, _, _, _ => false
    | _, _, _, _, _, _ => false

def checkUbRule (cert : C3bCert) (nRoot : Nat) (rels0 : List Vec) (pageRels : List (List Vec)) : UbRule → Bool
  | .slopeUb slopeIdx v ew =>
    match cert.vars[v]? with
    | some vs =>
      let (a, b) := if slopeIdx == 0 then (1, 0) else if slopeIdx == 1 then (0, 1) else (1, 1)
      slopeIdx < 3 && vs.page.isNone &&
      checkEquiv nRoot rels0 vs.vecs [slopeVec (2 * nRoot) 0 a b] ew
    | none => false
  | .monoRoot vS vB w =>
    match cert.vars[vS]?, cert.vars[vB]? with
    | some vsS, some vsB =>
      vsS.page.isNone && vsB.page.isNone && checkWitness nRoot rels0 vsS.vecs vsB.vecs w
    | _, _ => false
  | .submodRoot vS vI v1 v2 ws wi1 wi2 =>
    match cert.vars[vS]?, cert.vars[vI]?, cert.vars[v1]?, cert.vars[v2]? with
    | some vsS, some vsI, some vs1, some vs2 =>
      vsS.page.isNone && vsI.page.isNone && vs1.page.isNone && vs2.page.isNone &&
      checkWitness nRoot rels0 vsS.vecs (vs1.vecs ++ vs2.vecs) ws &&
      checkWitness nRoot rels0 vsI.vecs vs1.vecs wi1 &&
      checkWitness nRoot rels0 vsI.vecs vs2.vecs wi2
    | _, _, _, _ => false
  | .submodPage pageIdx vS vI v1 v2 eS eI e1 e2 ws wi1 wi2 =>
    match pageRels[pageIdx]?, cert.vars[vS]?, cert.vars[vI]?, cert.vars[v1]?, cert.vars[v2]? with
    | some relsP, some vsS, some vsI, some vs1, some vs2 =>
      match liftVarToPage nRoot vsS pageIdx eS,
            liftVarToPage nRoot vsI pageIdx eI,
            liftVarToPage nRoot vs1 pageIdx e1,
            liftVarToPage nRoot vs2 pageIdx e2 with
      | some bS, some bI, some b1, some b2 =>
        checkWitness (2 * nRoot) relsP bS (b1 ++ b2) ws &&
        checkWitness (2 * nRoot) relsP bI b1 wi1 &&
        checkWitness (2 * nRoot) relsP bI b2 wi2
      | _, _, _, _ => false
    | _, _, _, _, _ => false

def eqTerms : EqRule → List (Nat × Int)
  | .emptyZero v => [(v, 1)]
  | .marginal1v vC vO _ _ _ _ _ => [(vO, 1), (vC, -1)]
  | .rootCI _ vAll vV vOld vNewV _ _ _ _ => [(vAll, 1), (vV, 1), (vOld, -1), (vNewV, -1)]
  | .rootCopyEq _ v1 v2 _ _ _ => [(v1, 1), (v2, -1)]
  | .pageCI _ vAll vV vOld vNewV _ _ _ _ _ _ _ _ => [(vAll, 1), (vV, 1), (vOld, -1), (vNewV, -1)]

def ubTerms : UbRule → List (Nat × Int)
  | .slopeUb _ v _ => [(v, 1)]
  | .monoRoot vS vB _ => [(vS, 1), (vB, -1)]
  | .submodRoot vS vI v1 v2 _ _ _ => [(vS, 1), (vI, 1), (v1, -1), (v2, -1)]
  | .submodPage _ vS vI v1 v2 _ _ _ _ _ _ _ => [(vS, 1), (vI, 1), (v1, -1), (v2, -1)]

def forceInt (x : Int) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.negSucc n

lemma forceInt_eq (x : Int) : forceInt x = x := by
  cases x <;> rfl

def termCoeff (v : Nat) (terms : List (Nat × Int)) : Int :=
  terms.foldl (fun acc (idx, c) => if idx == v then forceInt (acc + c) else acc) 0

def rcAt (cert : C3bCert) (v : Nat) : Int :=
  let sEq := cert.eqs.foldl (fun acc (y, r) =>
    match termCoeff v (eqTerms r) with
    | 0 => acc
    | c => forceInt (acc + y * c)) 0
  let sUb := cert.ubs.foldl (fun acc (y, r) =>
    match termCoeff v (ubTerms r) with
    | 0 => acc
    | c => forceInt (acc + Int.ofNat y * c)) sEq
  if v == cert.objVar then sUb - Int.ofNat cert.denom else sUb

lemma rcAt_eq_plain (cert : C3bCert) (v : Nat) :
    rcAt cert v =
      (let sEq := cert.eqs.foldl (fun acc (y, r) => acc + y * termCoeff v (eqTerms r)) 0
       let sUb := cert.ubs.foldl (fun acc (y, r) => acc + Int.ofNat y * termCoeff v (ubTerms r)) sEq
       if v == cert.objVar then sUb - Int.ofNat cert.denom else sUb) := by
  have heq_f : ∀ (l : List (Int × EqRule)) (init : Int),
      l.foldl (fun acc (y, r) => match termCoeff v (eqTerms r) with | 0 => acc | c => forceInt (acc + y * c)) init =
      l.foldl (fun acc (y, r) => acc + y * termCoeff v (eqTerms r)) init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro init; rcases p with ⟨y, r⟩
      simp only [List.foldl_cons]
      have hstep : (match termCoeff v (eqTerms r) with | 0 => init | c => forceInt (init + y * c)) =
          init + y * termCoeff v (eqTerms r) := by
        cases h : termCoeff v (eqTerms r) with
        | ofNat n =>
          cases n with
          | zero => change init = init + y * 0; rw [mul_zero, add_zero]
          | succ m => exact forceInt_eq _
        | negSucc m => exact forceInt_eq _
      rw [hstep]; exact ih _
  have hub_f : ∀ (l : List (Nat × UbRule)) (init : Int),
      l.foldl (fun acc (y, r) => match termCoeff v (ubTerms r) with | 0 => acc | c => forceInt (acc + Int.ofNat y * c)) init =
      l.foldl (fun acc (y, r) => acc + Int.ofNat y * termCoeff v (ubTerms r)) init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro init; rcases p with ⟨y, r⟩
      simp only [List.foldl_cons]
      have hstep : (match termCoeff v (ubTerms r) with | 0 => init | c => forceInt (init + Int.ofNat y * c)) =
          init + Int.ofNat y * termCoeff v (ubTerms r) := by
        cases h : termCoeff v (ubTerms r) with
        | ofNat n =>
          cases n with
          | zero => change init = init + Int.ofNat y * 0; rw [mul_zero, add_zero]
          | succ m => exact forceInt_eq _
        | negSucc m => exact forceInt_eq _
      rw [hstep]; exact ih _
  unfold rcAt
  dsimp only
  rw [heq_f, hub_f]

def checkStepsValid : Nat → List CopyStep → Bool
  | _, [] => true
  | curN, st :: rest =>
    listNodup st.U &&
    st.U.all (· < curN) && st.V.all (fun p => p.1 < curN && st.U.contains p.1) &&
    checkStepsValid (curN + st.U.length) rest

def checkC3bMeta (cert : C3bCert) : Bool :=
  let nRoot := countRootVerts cert.rootSteps
  let rels0 := buildTowerRels cert.rootSteps nRoot
  let nVars := cert.vars.length
  let stepsOk := checkStepsValid 1 cert.rootSteps &&
    cert.pages.all (fun pV => pV.all (fun p => p.1 < nRoot))
  let objOk := match cert.vars[cert.objVar]? with
    | some vs => vs.page.isNone &&
      checkEquiv nRoot rels0 vs.vecs [unitVec (2 * nRoot) 0, unitVec (2 * nRoot) 1] cert.objEquiv
    | none => false
  let rcOk := (List.range nVars).all (fun v => decide (0 ≤ rcAt cert v))
  let sumSlope (sIdx : Nat) : Nat :=
    cert.ubs.foldl (fun acc (y, r) =>
      match r with
      | .slopeUb idx _ _ => if idx == sIdx then acc + y else acc
      | _ => acc) 0
  let weightsOk := sumSlope 0 == cert.wX && sumSlope 1 == cert.wY && sumSlope 2 == cert.wXY
  stepsOk && objOk && rcOk && weightsOk

def checkC3bEqs (cert : C3bCert) : Bool :=
  let nRoot := countRootVerts cert.rootSteps
  let rels0 := buildTowerRels cert.rootSteps nRoot
  let pageRels := cert.pages.map (buildPageRels cert.rootSteps nRoot)
  cert.eqs.all (fun p => checkEqRule cert nRoot rels0 pageRels p.2)

def checkC3bUbSlice (cert : C3bCert) (lo hi : Nat) : Bool :=
  let nRoot := countRootVerts cert.rootSteps
  let rels0 := buildTowerRels cert.rootSteps nRoot
  let pageRels := cert.pages.map (buildPageRels cert.rootSteps nRoot)
  ((cert.ubs.drop lo).take (hi - lo)).all (fun p => checkUbRule cert nRoot rels0 pageRels p.2)

def checkC3bCert (cert : C3bCert) : Bool :=
  let nRoot := countRootVerts cert.rootSteps
  let rels0 := buildTowerRels cert.rootSteps nRoot
  let pageRels := cert.pages.map (buildPageRels cert.rootSteps nRoot)
  checkC3bMeta cert &&
  cert.eqs.all (fun p => checkEqRule cert nRoot rels0 pageRels p.2) &&
  cert.ubs.all (fun p => checkUbRule cert nRoot rels0 pageRels p.2)

lemma checkC3bCert_of_slices (cert : C3bCert) (k : Nat)
    (hmeta : checkC3bMeta cert = true)
    (heqs : checkC3bEqs cert = true)
    (h1 : checkC3bUbSlice cert 0 k = true)
    (h2 : checkC3bUbSlice cert k cert.ubs.length = true) :
    checkC3bCert cert = true := by
  unfold checkC3bCert
  simp only [Bool.and_eq_true]
  refine ⟨⟨hmeta, heqs⟩, ?_⟩
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hik : i < k
  · have hmem : cert.ubs[i] ∈ (cert.ubs.drop 0).take (k - 0) := by
      simp only [List.drop_zero, Nat.sub_zero]
      exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
    exact List.all_eq_true.mp h1 _ hmem
  · have hmem : cert.ubs[i] ∈ (cert.ubs.drop k).take (cert.ubs.length - k) := by
      exact List.mem_iff_getElem.mpr ⟨i - k, by simp; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp h2 _ hmem

end C3bKakeya
