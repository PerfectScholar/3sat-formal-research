import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareSolver

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
set_option maxHeartbeats 3000000

abbrev Link := Nat×Nat×Bool

def readLink (ctx : Context) (x y : Nat) : Option Bool :=
  let i := ctx.1.idxOf (pairKey x y)
  let j := ctx.1.idxOf anchor
  if same ctx.2 i j then some false
  else if opposite ctx.2 i j then some true else none

theorem read_link_sound (vs : System) (x y : Nat) (xm : x∈names vs) (ym : y∈names vs)
    (flip : Bool) (hit : readLink (Kernel.prepare (liftSystem vs)) x y=some flip)
    (a : Nat→Bool) (fit : Satisfies vs a) : a x=(if flip then !(a y) else a y) := by
  let ls := liftSystem vs
  let p := productPaint a
  have model := lift_model vs a fit
  have pm : pairKey x y∈names ls := pair_cover vs x y xm ym
  have am : anchor∈names ls := by simpa [pair_diagonal] using pair_cover vs x x xm xm
  let i := (names ls).idxOf (pairKey x y)
  let j := (names ls).idxOf anchor
  have hi : i<(names ls).length := List.idxOf_lt_length_of_mem pm
  have hj : j<(names ls).length := List.idxOf_lt_length_of_mem am
  have ix : (names ls)[i]=pairKey x y := List.getElem_idxOf hi
  have jx : (names ls)[j]=anchor := List.getElem_idxOf hj
  have live := (kernel_exact ls p).mpr model
  change (if same (basis ls) i j then some false else
    if opposite (basis ls) i j then some true else none)=some flip at hit
  by_cases eq : same (basis ls) i j=true
  · have out : flip=false := by simpa [eq] using hit.symm
    subst flip
    have rel := (relation_exact ls ⟨i,hi⟩ ⟨j,hj⟩ 1 1).mp eq _ live
    change (1:ℚ)*(Gram.spinVal (p (names ls)[i]):ℚ)=1*(Gram.spinVal (p (names ls)[j]):ℚ) at rel
    rw [ix,jx,show p (pairKey x y)=(a x==a y) from paint_pair a x y,
      show p anchor=true from paint_anchor a] at rel
    cases hx : a x <;> cases hy : a y <;>
      simp [Gram.spinVal,hx,hy] at rel ⊢ <;> norm_num at rel
  · by_cases opp : opposite (basis ls) i j=true
    · have out : flip=true := by simpa [eq,opp] using hit.symm
      subst flip
      have rel := (relation_exact ls ⟨i,hi⟩ ⟨j,hj⟩ 1 (-1)).mp opp _ live
      change (1:ℚ)*(Gram.spinVal (p (names ls)[i]):ℚ)=(-1)*(Gram.spinVal (p (names ls)[j]):ℚ) at rel
      rw [ix,jx,show p (pairKey x y)=(a x==a y) from paint_pair a x y,
        show p anchor=true from paint_anchor a] at rel
      cases hx : a x <;> cases hy : a y <;>
        simp [Gram.spinVal,hx,hy] at rel ⊢ <;> norm_num at rel
    · simp [eq,opp] at hit

def candidates (ns : List Nat) : List (Nat×Nat) :=
  ns.flatMap fun x=>ns.map fun y=>(x,y)

def chooseLink (ns : List Nat) (ctx : Context) : Option Link :=
  match (candidates ns).find? (fun p=>p.1 != p.2 && (readLink ctx p.1 p.2).isSome) with
  | none=>none
  | some p=>(readLink ctx p.1 p.2).map fun flip=>(p.1,p.2,flip)

theorem candidates_exact (ns : List Nat) (x y : Nat) :
    (x,y)∈candidates ns↔x∈ns ∧ y∈ns := by
  constructor
  · intro mem
    obtain ⟨a,am,inner⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,bm,eq⟩ := List.mem_map.mp inner
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨am,bm⟩
  · rintro ⟨xm,ym⟩
    exact List.mem_flatMap.mpr ⟨x,xm,List.mem_map_of_mem ym⟩

theorem choose_link_sound (ns : List Nat) (ctx : Context) (link : Link) (h : chooseLink ns ctx=some link) :
    link.1∈ns ∧ link.2.1∈ns ∧ link.1≠link.2.1 ∧
      readLink ctx link.1 link.2.1=some link.2.2 := by
  unfold chooseLink at h
  split at h
  · contradiction
  · rename_i p hp
    have members := (candidates_exact ns p.1 p.2).mp (List.mem_of_find?_eq_some hp)
    have check := List.find?_some (p:=fun p : Nat×Nat=>p.1 != p.2 && (readLink ctx p.1 p.2).isSome) hp
    have ne : p.1≠p.2 := by simpa using (Bool.and_eq_true_iff.mp check).1
    cases hread : readLink ctx p.1 p.2 with
    | none => simp [hread] at h
    | some bit =>
      simp only [hread,Option.map_some,Option.some.injEq] at h
      subst link
      exact ⟨members.1,members.2,ne,hread⟩

def substitute (link : Link) (a : Nat→Bool) (x : Nat) : Bool :=
  if x=link.1 then (if link.2.2 then !(a link.2.1) else a link.2.1) else a x

def rename (link : Link) (w : Weight) : Weight :=
  if w.1=link.1 then (link.2.1,if link.2.2 then -w.2 else w.2) else w

def mergeRow (link : Link) (v : Vector) : Vector := canonical (v.map (rename link))

def mergeSystem (link : Link) (vs : System) : System := vs.map (mergeRow link)

theorem rename_read (link : Link) (v : Vector) (a : Nat→Bool) :
    Gram.read a (v.map (rename link))=Gram.read (substitute link a) v := by
  induction v with
  | nil => rfl
  | cons w ws ih =>
    change Gram.entryValue a (rename link w)+Gram.read a (ws.map (rename link))=
      Gram.entryValue (substitute link a) w+Gram.read (substitute link a) ws
    rw [ih]
    by_cases eq : w.1=link.1
    · cases f : link.2.2 <;> cases t : a link.2.1 <;>
        simp [rename,substitute,Gram.entryValue,Gram.spinVal,eq,f,t]
    · simp [rename,substitute,Gram.entryValue,eq]

theorem merge_read (link : Link) (v : Vector) (a : Nat→Bool) :
    Gram.read a (mergeRow link v)=Gram.read (substitute link a) v := by
  rw [mergeRow,canonical_read,rename_read]

theorem merge_exact (vs : System) (link : Link)
    (sound : ∀ a,Satisfies vs a→a link.1=(if link.2.2 then !(a link.2.1) else a link.2.1)) :
    (∃ a,Satisfies (mergeSystem link vs) a)↔∃ a,Satisfies vs a := by
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨substitute link a,fun v vm=>?_⟩
    rw [←merge_read]
    exact fit _ (List.mem_map_of_mem vm)
  · rintro ⟨a,fit⟩
    have same : substitute link a=a := by
      funext x
      by_cases eq : x=link.1
      · simp [substitute,eq,←sound a fit]
      · simp [substitute,eq]
    refine ⟨a,fun v vm=>?_⟩
    obtain ⟨old,om,rfl⟩ := List.mem_map.mp vm
    rw [merge_read,same]
    exact fit old om

theorem canonical_names (v : Vector) : TallyProject.names (canonical v)⊆TallyProject.names v := by
  intro x xm
  obtain ⟨w,wm,eq⟩ := List.mem_map.mp xm
  obtain ⟨y,ym,rfl⟩ := List.mem_map.mp (List.mem_filter.mp wm).1
  change y=x at eq
  subst x
  exact List.mem_dedup.mp ym

theorem merge_names (vs : System) (link : Link) (target : link.2.1∈names vs) (ne : link.1≠link.2.1) :
    names (mergeSystem link vs)⊆(names vs).erase link.1 := by
  intro x xm
  obtain ⟨v,vm,inside⟩ := List.mem_flatMap.mp (List.mem_dedup.mp xm)
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp vm
  obtain ⟨w,wm,eq⟩ := List.mem_map.mp (canonical_names _ inside)
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp wm
  have oldName := names_cover vs old om (List.mem_map_of_mem pm)
  have both : x∈names vs ∧ x≠link.1 := by
    by_cases same : p.1=link.1
    · simp [rename,same] at eq
      exact ⟨eq ▸ target,fun e=>ne (e.symm.trans eq.symm)⟩
    · simp [rename,same] at eq
      exact ⟨eq ▸ oldName,fun e=>same (eq.trans e)⟩
  exact (List.mem_erase_of_ne both.2).mpr both.1

theorem merge_strict (vs : System) (link : Link) (source : link.1∈names vs) (target : link.2.1∈names vs)
    (ne : link.1≠link.2.1) : (names (mergeSystem link vs)).length<(names vs).length := by
  have smaller : (names (mergeSystem link vs)).length≤((names vs).erase link.1).length :=
    List.Nodup.length_le_of_subset (List.nodup_dedup _) (merge_names vs link target ne)
  have count : ((names vs).erase link.1).length=(names vs).length-1 := List.length_erase_of_mem source
  have pos : 0<(names vs).length := List.length_pos_of_mem source
  omega

def step (vs : System) : Option System :=
  let high := Kernel.prepare (liftSystem vs)
  if bad high.2 high.1.length then none else
    match chooseLink (names vs) high with
    | none => some vs
    | some link=>some (mergeSystem link vs)

theorem step_none (vs : System) (h : step vs=none) : ¬∃ a,Satisfies vs a := by
  unfold step at h
  dsimp only at h
  split at h
  · rename_i yes
    intro live
    exact bad_reject (liftSystem vs) yes ((lift_exact vs).mpr live)
  · split at h <;> contradiction

theorem step_some (vs after : System) (h : step vs=some after) :
    (∃ a,Satisfies after a)↔∃ a,Satisfies vs a := by
  unfold step at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · obtain rfl := Option.some.inj h
      rfl
    · rename_i link hl
      obtain rfl := Option.some.inj h
      obtain ⟨xm,ym,ne,relation⟩ := choose_link_sound (names vs) (Kernel.prepare (liftSystem vs)) link hl
      exact merge_exact vs link (fun a fit=>read_link_sound vs _ _ xm ym _ relation a fit)

theorem step_contracts (vs after : System) (h : step vs=some after) :
    after=vs ∨ (names after).length<(names vs).length := by
  unfold step at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · exact Or.inl (Option.some.inj h).symm
    · rename_i link hl
      obtain rfl := Option.some.inj h
      obtain ⟨xm,ym,ne,_⟩ := choose_link_sound (names vs) (Kernel.prepare (liftSystem vs)) link hl
      exact Or.inr (merge_strict vs link xm ym ne)

#print axioms read_link_sound
#print axioms choose_link_sound
#print axioms merge_read
#print axioms merge_exact
#print axioms merge_names
#print axioms merge_strict
#print axioms step_none
#print axioms step_some
#print axioms step_contracts

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback

