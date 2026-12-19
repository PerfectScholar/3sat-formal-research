import ResidualCyclicWindowRelativeBinarySharedMask

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open SeparatorRank (Model candidates)
open FrameClosure (Small)
open AffineTriangularPivots (Homogeneous pivots models_match_pivots xor_twice)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

abbrev Template := (XORSAT.System × List Nat) × CNF Nat

def shape (f : CNF Nat) (ns : List Nat) (labels : List Nat) : Template :=
  let body := freeFrame f ns
  let d := PairFrame.directions body
  let piv := pivots d labels
  ((d,piv),body.restrictList (SemanticSection.pins piv))

def repairRows (t : Template) (g : XORSAT.System) : XORSAT.System :=
  (SemanticSection.Periods.Repair.relax g t.1.1).map (SemanticSection.Grounding.reduceRow (SemanticSection.pins t.1.2))

private theorem homogeneous {f : CNF Nat} (small : Small f) : Homogeneous (PairFrame.directions f) := by
  have valid := (PairFrame.directions_exact small _).mpr (FlipNormalization.zeroStabilizes _)
  intro e he
  have zero (vs : List Nat) : ((vs.map fun _ => (false : Bool)).sum) = false := by
    induction vs with
    | nil => rfl
    | cons _ vs ih => rw [List.map_cons,List.sum_cons,ih]; rfl
  exact (valid e he).symm.trans (zero e.vars)

private theorem repair_sat {f : CNF Nat} (small : Small f) (g : XORSAT.System) (labels : List Nat) :
    let d := PairFrame.directions f
    let rs : State := (SemanticSection.Periods.Repair.relax g d,f)
    Satisfiable (SemanticSection.ground rs (pivots d labels)) ↔ Satisfiable (g,f) := by
  let d := PairFrame.directions f
  let rs : State := (SemanticSection.Periods.Repair.relax g d,f)
  let ns := pivots d labels
  change (∃ a,Model (SemanticSection.ground rs ns) a) ↔ (∃ a,Model (g,f) a)
  simp only [SemanticSection.ground_model]
  constructor
  · rintro ⟨a,rows,ordinary⟩
    obtain ⟨move,valid,aff⟩ := (SemanticSection.Periods.Repair.relax_exact g d _).mp rows
    exact ⟨_,aff,((PairFrame.directions_exact small move).mp valid _).mp ordinary⟩
  · rintro ⟨a,aff,ordinary⟩
    obtain ⟨move,valid,match_⟩ := models_match_pivots (homogeneous small) labels a
    let b := FlipNormalization.xor a move
    have unchanged : SemanticSection.clear ns b = b := by
      funext v
      by_cases hit : v ∈ ns
      · have h := match_ v hit
        simp [SemanticSection.clear,b,hit,FlipNormalization.xor,h]
      · simp [SemanticSection.clear,hit]
    refine ⟨b,?_⟩
    rw [unchanged]
    exact ⟨(SemanticSection.Periods.Repair.relax_exact g d b).mpr
      ⟨move,valid,by simpa only [b,xor_twice] using aff⟩,
      ((PairFrame.directions_exact small move).mp valid a).mp ordinary⟩

theorem shape_sat {s : State} (small : Small s.2) {ps : Clause Nat}
    (live : ∃ a,Models s.2 ps a) (labels : List Nat) :
    let qs := fixed (GuardImplicationTable.build s.2) s.2 ps
    let t := shape s.2 (mask qs) labels
    Satisfiable (repairRows t (reducedRows s qs),t.2) ↔ ∃ a,s.1.Holds a ∧ Models s.2 ps a :=
  (repair_sat (free_small small _) _ labels).trans (ground_sat small live)

/-- The common ordinary frame is supplied once. Equal repaired affine outputs need one call. -/
def finishPair (cap : Nat) (f : CNF Nat) (left right : XORSAT.System) : Option Bool :=
  if left = right then SemanticSection.solveSection cap (left,f)
  else join (SemanticSection.solveSection cap (left,f)) (SemanticSection.solveSection cap (right,f))

theorem finishPair_exact {cap : Nat} {f : CNF Nat} {left right : XORSAT.System} {b : Bool}
    (out : finishPair cap f left right = some b) :
    b = true ↔ Satisfiable (left,f) ∨ Satisfiable (right,f) := by
  unfold finishPair at out
  split at out
  · rename_i same
    subst right
    simpa only [or_self] using SemanticSection.solveSection_exact out
  · exact join_exact out (fun _ => SemanticSection.solveSection_exact) (fun _ => SemanticSection.solveSection_exact)

def tryFixed (cap : Nat) (s : State) (left right : Clause Nat) : Option Bool :=
  if mask left = mask right then
    let t := shape s.2 (mask left) (candidates s)
    finishPair cap t.2 (repairRows t (reducedRows s left)) (repairRows t (reducedRows s right))
  else none

theorem tryFixed_exact {cap : Nat} {s : State} (small : Small s.2) {p q : Clause Nat} {b : Bool}
    (liveP : ∃ a,Models s.2 p a) (liveQ : ∃ a,Models s.2 q a)
    (out : tryFixed cap s (fixed (GuardImplicationTable.build s.2) s.2 p)
      (fixed (GuardImplicationTable.build s.2) s.2 q) = some b) :
    b = true ↔ (∃ a,s.1.Holds a ∧ Models s.2 p a) ∨ (∃ a,s.1.Holds a ∧ Models s.2 q a) := by
  unfold tryFixed at out
  split at out
  · rename_i same
    refine (finishPair_exact out).trans (or_congr (shape_sat small liveP _) ?_)
    rw [same]
    exact shape_sat small liveQ _
  · contradiction

def tryTwo (cap : Nat) (s : State) (o : Oracle) (p q : Clause Nat) : Option Bool :=
  if ProjectedPins.Shared.check o p && ProjectedPins.Shared.check o q then
    tryFixed cap s (fixed o s.2 p) (fixed o s.2 q)
  else none

theorem tryTwo_exact {cap : Nat} {s : State} (small : Small s.2) {p q : Clause Nat} {b : Bool}
    (out : tryTwo cap s (GuardImplicationTable.build s.2) p q = some b) :
    b = true ↔ (∃ a,s.1.Holds a ∧ Models s.2 p a) ∨ (∃ a,s.1.Holds a ∧ Models s.2 q a) := by
  unfold tryTwo at out
  split at out
  · rename_i h
    obtain ⟨pLive,qLive⟩ := Bool.and_eq_true_iff.mp h
    exact tryFixed_exact small ((live_exact small p).mp pLive) ((live_exact small q).mp qLive) out
  · contradiction

def tryPivot (cap : Nat) (s : State) (o : Oracle) (v : Nat) : Option Bool :=
  tryTwo cap s o [(v,false)] [(v,true)]

theorem tryPivot_exact {cap : Nat} {s : State} (small : Small s.2) {v : Nat} {b : Bool}
    (out : tryPivot cap s (GuardImplicationTable.build s.2) v = some b) :
    b = true ↔ Satisfiable s := by
  refine (tryTwo_exact small out).trans ?_
  simp only [Models,PinsHold,List.forall_mem_singleton]
  constructor
  · rintro (⟨a,g,f,_⟩ | ⟨a,g,f,_⟩) <;> exact ⟨a,g,f⟩
  · rintro ⟨a,g,f⟩
    cases hv : a v
    · exact Or.inl ⟨a,g,f,hv⟩
    · exact Or.inr ⟨a,g,f,hv⟩

def scan (cap : Nat) (s : State) : Option Bool :=
  let o := GuardImplicationTable.build s.2
  (candidates s).findSome? (tryPivot cap s o)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then scan cap s else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (out : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  unfold attempt at out
  split at out
  · rename_i yes
    have small : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp yes r hr)
    change (candidates s).findSome? (tryPivot cap s (GuardImplicationTable.build s.2)) = some b at out
    obtain ⟨_,_,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp out
    exact tryPivot_exact small found
  · contradiction

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt cap s).orElse (fun _ => ConditionalPeriod.solveMixed cap s)

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => ConditionalPeriod.solveMixed_exact) out

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool}
    (old : ConditionalPeriod.solveMixed cap s = some b) : solveMixed cap s = some b := by
  unfold solveMixed
  cases h : attempt cap s with
  | none => exact old
  | some a =>
    have same := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (ConditionalPeriod.solveMixed_exact old).symm)
    exact congrArg some same

#print axioms shape_sat
#print axioms finishPair_exact
#print axioms tryFixed_exact
#print axioms tryTwo_exact
#print axioms tryPivot_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms solveMixed_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask
