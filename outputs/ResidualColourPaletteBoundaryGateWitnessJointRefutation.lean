import ResidualColourPaletteBoundaryGateWitnessJointPrivateNative

/-! A surviving relaxed private-row candidate needs a checked refutation
before it can authorize deletion. The background oracle is passed in from
preparation and shared across all blocker and private-row comparisons. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

abbrev Background := CNF Nat × Oracle
abbrev Probe := Background × CNF Nat × Pivot
abbrev Separation := (Background × CNF Nat) × (Lit × Clause Nat × Clause Nat)
abbrev Search := Background × CNF Nat × Book

def problem (q : Probe) : Joint.Problem := (q.1.1,q.2)

def attachedFrame (q : Probe) : Joint.Frame :=
  (q.1.1 ++ Joint.units q.2.2,q.1.2,q.2)

def refutes (q : Probe) : Bool :=
  let context := attachedFrame q
  (Joint.pairs (problem q)).all fun p => Joint.checkPair (context,p) == some false

def cleared (q : Probe) : Bool :=
  if !mayNeedBoth (q.1.2,q.2) then true else
    if q.2.2.2.1 == q.2.2.2.2 then false else refutes q

def clearAcross (q : Separation) : Bool :=
  q.2.2.1.all fun u => q.2.2.2.all fun v => cleared (q.1.1,q.1.2,q.2.1,u,v)

def gate (q : Background × CNF Nat) (p : TwoWay.Pair) : Bool :=
  (p.1.1.2 == p.2.1.2) && (p.1.1.1 != p.2.1.1) &&
  (!conflict (q.1.2,p.1.1.1,p.1.1.1) && !conflict (q.1.2,p.2.1.1,p.2.1.1)) &&
  clearAcross ((q.1,outside q.2 p.1.1.2),
    (p.1.1.2,removeLiteral (p.1.2,p.1.1.2),removeLiteral (p.2.2,p.1.1.2)))

def forLeft (q : Search × Record) : Option TwoWay.Pair :=
  q.1.2.2.findSome? fun r =>
    if gate (q.1.1,q.1.2.1) (q.2,r) then some (q.2,r) else none

def choose (q : Search) : Option TwoWay.Pair := q.2.2.findSome? fun r => forLeft (q,r)

theorem attachedFrame_eq (b rs : CNF Nat) (p : Pivot) :
    attachedFrame ((b,build b),rs,p) = Joint.frame (b,rs,p) := rfl

theorem refutes_exact {b rs : CNF Nat} (thin : Binary b) {x u v : Lit}
    (checked : refutes ((b,build b),rs,x,u,v) = true) :
    ¬ Joint.ExistsJoint (b,rs,x,u,v) := by
  intro mixed
  obtain ⟨p,used,fixed⟩ := Joint.joint_iff_pairs.mp mixed
  have check : Joint.checkPair (Joint.frame (b,rs,x,u,v),p) = some false :=
    beq_iff_eq.mp (List.all_eq_true.mp checked p used)
  exact Bool.false_ne_true ((Joint.checkPair_exact thin used check).mpr fixed)

theorem refutes_of_partials {b rs : CNF Nat} {x u v : Lit}
    (every : ∀ p ∈ Joint.pairs (b,rs,x,u,v),
      Joint.checkPair (Joint.frame (b,rs,x,u,v),p) = some false) :
    refutes ((b,build b),rs,x,u,v) = true := by
  apply List.all_eq_true.mpr
  intro p found
  exact beq_iff_eq.mpr (every p found)

theorem clearAcross_exact {q : Separation} :
    clearAcross q = true ↔
      ∀ u ∈ q.2.2.1,∀ v ∈ q.2.2.2,cleared (q.1.1,q.1.2,q.2.1,u,v) = true := by
  simp only [clearAcross,List.all_eq_true]

theorem clearance_sound {b rs : CNF Nat} (thin : Binary b) {x : Lit} {left right : Clause Nat}
    (yes : clearAcross (((b,build b),rs),(x,left,right)) = true) :
    CrossRefuted b rs x left right := by
  intro u inL v inR ps model covered essential inU inV
  have passed := clearAcross_exact.mp yes u inL v inR
  by_cases loose : mayNeedBoth (build b,rs,x,u,v) = true
  · by_cases same : u = v
    · subst u
      simp [cleared,loose] at passed
    · have fail : refutes ((b,build b),rs,x,u,v) = true := by
        simpa [cleared,loose,same] using passed
      obtain ⟨l,hl,ownsL⟩ := essential u inU
      obtain ⟨r,hr,ownsR⟩ := essential v inV
      exact refutes_exact thin fail ⟨same,l,hl,r,hr,ps,covered,model,ownsL,ownsR⟩
  · exact loose (necessary_private_pair thin model covered essential inU inV)

theorem chooses_records {q : Search} {p : TwoWay.Pair} (found : choose q = some p) :
    p.1 ∈ q.2.2 ∧ p.2 ∈ q.2.2 ∧ gate (q.1,q.2.1) p = true := by
  change q.2.2.findSome? (fun r => forLeft (q,r)) = some p at found
  obtain ⟨earlier,l,later,split,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  change q.2.2.findSome? (fun r => if gate (q.1,q.2.1) (l,r) then some (l,r) else none) = some p at hit
  obtain ⟨initial,r,rest,parts,works,_⟩ := List.findSome?_eq_some_iff.mp hit
  by_cases good : gate (q.1,q.2.1) (l,r) = true
  · have eq : (l,r) = p := by simpa [good] using works
    subst p
    exact ⟨by rw [split]; exact List.mem_append_right _ List.mem_cons_self,
      by rw [parts]; exact List.mem_append_right _ List.mem_cons_self,good⟩
  · simp [good] at works

theorem chosen_cut_exact {b rs : CNF Nat} (thin : Binary b) {cs : Book} {p : TwoWay.Pair}
    (valid : Correct (build b) rs cs) (found : choose ((b,build b),rs,cs) = some p) :
    (b ++ TwoWay.cut rs p.1.1.2).Satisfiable ↔ (b ++ rs).Satisfiable := by
  obtain ⟨left,right,pass⟩ := chooses_records found
  rcases p with ⟨⟨⟨y,x⟩,a⟩,⟨⟨z,w⟩,c⟩⟩
  simp only [gate,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨rfl,_⟩,vy,vz⟩,clear⟩ := pass
  obtain ⟨_,_,ny,hy,leftOK⟩ := valid.1 _ _ left
  obtain ⟨_,_,nz,hz,rightOK⟩ := valid.1 _ _ right
  exact cut_exact_of thin ny nz hy hz (restricted_blockers leftOK) (restricted_blockers rightOK)
    vy vz (clearance_sound thin clear)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation
