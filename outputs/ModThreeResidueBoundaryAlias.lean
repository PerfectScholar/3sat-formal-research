import ModThreeResidueLocalShareNative
import ResidualColourPaletteBoundaryGateBackboneNative

/-! A matched pair of forbidden residues on the same three positions
forces a Boolean equality component before any local packet is emitted. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxHeartbeats 3300000
set_option maxRecDepth 20300

def ports (c : Cell) : List Nat := [c.x,c.y,c.z]

def order (x y : Nat) : Nat × Nat := if x ≤ y then (x,y) else (y,x)

def key (c : Cell) : Nat × Nat × Nat :=
  let first := order c.x c.y
  let tail := order first.2 c.z
  let head := order first.1 tail.1
  (head.1,head.2,tail.2)

def keyList (c : Cell) : List Nat := let t := key c; [t.1,t.2.1,t.2.2]

private theorem order_perm (x y : Nat) : [(order x y).1,(order x y).2].Perm [x,y] := by
  by_cases h : x ≤ y
  · simp [order,h]
  · simpa [order,h] using List.Perm.swap x y []

theorem key_perm (c : Cell) : (keyList c).Perm (ports c) := by
  let p := order c.x c.y
  let q := order p.2 c.z
  let r := order p.1 q.1
  change [r.1,r.2,q.2].Perm [c.x,c.y,c.z]
  exact ((order_perm p.1 q.1).append_right [q.2]).trans
    (((order_perm p.2 c.z).cons p.1).trans ((order_perm c.x c.y).append_right [c.z]))

private theorem sorted_key (c : Cell) : (keyList c).Pairwise (· ≤ ·) := by
  unfold keyList key order
  dsimp only
  repeat' (split)
  all_goals simp [List.pairwise_cons]; omega

theorem key_exact (c d : Cell) : key c = key d ↔ (ports c).Perm (ports d) := by
  constructor
  · intro h
    have names : keyList c = keyList d := by simp [keyList,h]
    exact (key_perm c).symm.trans (names ▸ key_perm d)
  · intro h
    have joined := (key_perm c).trans (h.trans (key_perm d).symm)
    have names := joined.eq_of_pairwise' (sorted_key c) (sorted_key d)
    change [(key c).1,(key c).2.1,(key c).2.2] =
      [(key d).1,(key d).2.1,(key d).2.2] at names
    rcases hc : key c with ⟨x,y,z⟩
    rcases hd : key d with ⟨x',y',z'⟩
    simp only [hc,hd,List.cons.injEq,and_true] at names
    obtain ⟨rfl,rfl,rfl⟩ := names
    rfl

def Holds (c : Cell) (a : Nat → Bool) : Prop := Allowed c.pole (a c.x) (a c.y) (a c.z)

def Models (cs : List Cell) (a : Nat → Bool) : Prop := ∀ c ∈ cs,Holds c a

theorem models_accepts (cs : List Cell) (a : Nat → Bool) : Models cs a ↔ accepts cs a := by
  constructor
  · intro h k fit
    apply h
    unfold readCell
    rw [List.getD_eq_getElem _ _ fit]
    exact List.getElem_mem _
  · intro h c used
    obtain ⟨k,fit,rfl⟩ := List.mem_iff_getElem.mp used
    have got := h k fit
    simpa only [readCell,List.getD_eq_getElem _ _ fit,Holds] using got

def matched (c d : Cell) : Bool :=
  ((c.pole == 1 && d.pole == 2) || (c.pole == 2 && d.pole == 1)) && key c == key d

private theorem two_phases : ∀ x y z : Bool,
    (Allowed 1 x y z ∧ Allowed 2 x y z) ↔ x = y ∧ x = z := by
  decide +kernel

theorem matched_semantics {c d : Cell} (same : matched c d = true) (a : Nat → Bool) :
    (Holds c a ∧ Holds d a) ↔ a c.x = a c.y ∧ a c.x = a c.z := by
  have phases : (c.pole = 1 ∧ d.pole = 2) ∨ (c.pole = 2 ∧ d.pole = 1) :=
    by simpa [matched,Bool.and_eq_true,Bool.or_eq_true] using (Bool.and_eq_true_iff.mp same).1
  have shape := (key_exact c d).mp (beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).2)
  have sameSum : bit (a c.x) + bit (a c.y) + bit (a c.z) =
      bit (a d.x) + bit (a d.y) + bit (a d.z) := by
    have equals := (shape.map (bit ∘ a)).sum_eq
    simpa [ports,add_assoc] using equals
  unfold Holds
  rcases phases with ⟨p,q⟩ | ⟨p,q⟩
  · rw [p,q]
    change (_ ∧ bit (a d.x) + bit (a d.y) + bit (a d.z) ≠ 2) ↔ _
    rw [← sameSum]
    exact two_phases ..
  · rw [p,q]
    change (_ ∧ bit (a d.x) + bit (a d.y) + bit (a d.z) ≠ 1) ↔ _
    rw [← sameSum,and_comm]
    exact two_phases ..

theorem matched_nonzero {c d : Cell} (same : matched c d = true) : c.pole ≠ 0 := by
  have phases : (c.pole = 1 ∧ d.pole = 2) ∨ (c.pole = 2 ∧ d.pole = 1) :=
    by simpa [matched,Bool.and_eq_true,Bool.or_eq_true] using (Bool.and_eq_true_iff.mp same).1
  rcases phases with ⟨p,_⟩ | ⟨p,_⟩ <;> rw [p] <;> decide +kernel

def link (x y : Nat) : CNF Nat := [[(x,false),(y,true)],[(y,false),(x,true)]]

def ties (cs : List Cell) (c : Cell) : CNF Nat :=
  if cs.any (matched c) then link c.x c.y ++ link c.x c.z else []

def core (cs : List Cell) : CNF Nat := cs.flatMap (ties cs)

def labels (cs : List Cell) : List Nat := cs.flatMap ports

def frame (cs : List Cell) : GuardImplicationTable.Oracle × List Nat :=
  (GuardImplicationTable.build (core cs),labels cs)

def root (q : (GuardImplicationTable.Oracle × List Nat) × Nat) : Nat :=
  (q.1.2.find? (fun y => Backbone.related q.1.1 q.2 (y,true))).getD q.2

def remap (q : GuardImplicationTable.Oracle × List Nat) (c : Cell) : Cell :=
  ⟨root (q,c.x),root (q,c.y),root (q,c.z),c.pole⟩

def normalize (cs : List Cell) : List Cell := cs.map (remap (frame cs))

theorem link_exact (x y : Nat) (a : Nat → Bool) : (link x y).eval a = true ↔ a x = a y := by
  cases hx : a x <;> cases hy : a y <;>
    simp [link,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy]

theorem core_thin (cs : List Cell) : ∀ r ∈ core cs,r.length ≤ 2 := by
  intro r used
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp used
  by_cases t : cs.any (matched c) = true
  · simp [ties,t,link] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact Nat.le_refl 2
  · simp [ties,t] at h

theorem core_sound {cs : List Cell} {a : Nat → Bool} (model : Models cs a) :
    (core cs).eval a = true := by
  apply (CNF.eval_flatMap_eq_true_iff _ _ _).mpr
  intro c used
  by_cases h : cs.any (matched c) = true
  · obtain ⟨d,hd,same⟩ := List.any_eq_true.mp h
    obtain ⟨xy,xz⟩ := (matched_semantics same a).mp ⟨model c used,model d hd⟩
    simpa only [ties,h,ite_true,CNF.eval_append,Bool.and_eq_true,link_exact] using And.intro xy xz
  · simp [ties,h]

theorem matches_in_core {cs : List Cell} {c d : Cell} (hc : c ∈ cs) (hd : d ∈ cs)
    (same : matched c d = true) {a : Nat → Bool} (model : (core cs).eval a = true) :
    a c.x = a c.y ∧ a c.x = a c.z := by
  have ready := (CNF.eval_flatMap_eq_true_iff _ _ _).mp model c hc
  have scan : cs.any (matched c) = true := List.any_eq_true.mpr ⟨d,hd,same⟩
  simpa [ties,scan,link_exact] using ready

private theorem related_public (cs : List Cell) (u v : Nat) :
    Backbone.related (frame cs).1 u (v,true) = true ↔
      ∀ a : Nat → Bool,(core cs).eval a = true → a u = a v := by
  simpa [frame,Literal.eval] using Backbone.related_exact (core_thin cs) u (v,true)

theorem root_semantics {cs : List Cell} {a : Nat → Bool} (model : (core cs).eval a = true) (x : Nat) :
    a (root (frame cs,x)) = a x := by
  unfold root
  cases hit : (frame cs).2.find? (fun y => Backbone.related (frame cs).1 x (y,true)) with
  | none => rfl
  | some y =>
    have yes := List.find?_some (p := fun y => Backbone.related (frame cs).1 x (y,true)) hit
    exact ((related_public cs x y).mp yes a model).symm

theorem root_same {cs : List Cell} {x y : Nat} (found : x ∈ labels cs)
    (equal : ∀ a : Nat → Bool,(core cs).eval a = true → a x = a y) :
    root (frame cs,x) = root (frame cs,y) := by
  let test (v : Nat) (w : Nat) := Backbone.related (frame cs).1 v (w,true)
  have eq : (labels cs).find? (test x) = (labels cs).find? (test y) := by
    apply List.find?_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    rw [related_public cs x z,related_public cs y z]
    exact ⟨fun h a hw => (equal a hw).symm.trans (h a hw),fun h a hw => (equal a hw).trans (h a hw)⟩
  have existsHit : (labels cs).find? (test x) ≠ none := by
    intro none
    have self := (related_public cs x x).mpr (fun _ _ => rfl)
    have missing := List.find?_eq_none.mp none x found
    exact missing self
  change ((labels cs).find? (test x)).getD x = ((labels cs).find? (test y)).getD y
  rw [← eq]
  cases h : (labels cs).find? (test x)
  · exact (existsHit h).elim
  · rfl

theorem matched_contracted {cs : List Cell} {c d : Cell} (hc : c ∈ cs) (hd : d ∈ cs)
    (same : matched c d = true) :
    let r := remap (frame cs) c
    r.x = r.y ∧ r.x = r.z := by
  have x : c.x ∈ labels cs := List.mem_flatMap.mpr ⟨c,hc,by simp [ports]⟩
  exact ⟨root_same x (fun _ h => (matches_in_core hc hd same h).1),
    root_same x (fun _ h => (matches_in_core hc hd same h).2)⟩

theorem normalize_exact (cs : List Cell) (a : Nat → Bool) :
    Models (normalize cs) a ↔ Models cs (a ∘ fun i => root (frame cs,i)) := by
  simp only [Models,normalize,List.forall_mem_map]
  rfl

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias
