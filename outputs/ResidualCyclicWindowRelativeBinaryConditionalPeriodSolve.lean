import ResidualCyclicWindowRelativeBinaryConditionalPeriod

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod

open Cslib.Logic.PL
open AffineAbsorption (State)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open SeparatorRank (Model candidates)
open FrameClosure (Small)
open AffineTriangularPivots (pivots models_match_pivots xor_twice)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

namespace Grounding
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround
  (rewrite rewrite_exact rewrite_binary rewrite_poly)
end Grounding

set_option maxHeartbeats 1500000

def phaseState (s : State) (data : Cache) (p : Phase) : State :=
  let d := directions data p
  let repaired := Grounding.rewrite (SemanticSection.Periods.Repair.relax s.1 d,s.2) [p]
  SemanticSection.ground repaired (pivots d (candidates s))

theorem phaseState_sat {s : State} (small : Small s.2) (p : Phase) :
    Satisfiable (phaseState s (cache s.2) p) ↔ ∃ a,Model s a ∧ a p.1 = p.2 := by
  let d := directions (cache s.2) p
  let ns := pivots d (candidates s)
  let q : State := (SemanticSection.Periods.Repair.relax s.1 d,s.2)
  have branchModel (a : Nat → Bool) :
      Model (Grounding.rewrite q [p]) a ↔ q.1.Holds a ∧ Fibre s.2 p a := by
    unfold Model
    rw [Grounding.rewrite_exact]
    simp [Fibre,q]
  change (∃ a,Model (SemanticSection.ground (Grounding.rewrite q [p]) ns) a) ↔ _
  simp only [SemanticSection.ground_model,branchModel]
  constructor
  · rintro ⟨a,repair,frame⟩
    obtain ⟨move,valid,aff⟩ := (SemanticSection.Periods.Repair.relax_exact s.1 d _).mp repair
    have ordinary := ((directions_exact small p move).mp valid).2 _ |>.mp frame
    exact ⟨_,⟨aff,ordinary.1⟩,ordinary.2⟩
  · rintro ⟨a,⟨aff,ordinary⟩,pin⟩
    obtain ⟨move,valid,reads⟩ := models_match_pivots (directions_zero (cache s.2) p) (candidates s) a
    let b := FlipNormalization.xor a move
    have clearEq : SemanticSection.clear ns b = b := by
      funext v
      by_cases used : v ∈ ns
      · have equal := reads v used
        simp [SemanticSection.clear,used,b,FlipNormalization.xor,equal]
      · simp [SemanticSection.clear,used]
    have frame : Fibre s.2 p b := ((directions_exact small p move).mp valid).2 a |>.mp ⟨ordinary,pin⟩
    refine ⟨b,?_⟩
    rw [clearEq]
    exact ⟨(SemanticSection.Periods.Repair.relax_exact s.1 d b).mpr
      ⟨move,valid,by simpa only [b,xor_twice] using aff⟩,frame⟩

def tryPhase (cap : Nat) (s : State) (data : Cache) (p : Phase) : Option Bool :=
  if ProjectedPins.Shared.check data.1 [p] then SemanticSection.solveSection cap (phaseState s data p)
  else some false

theorem tryPhase_exact {cap : Nat} {s : State} (small : Small s.2) {p : Phase} {b : Bool}
    (out : tryPhase cap s (cache s.2) p = some b) :
    b = true ↔ ∃ a,Model s a ∧ a p.1 = p.2 := by
  unfold tryPhase at out
  split at out
  · exact (SemanticSection.solveSection_exact out).trans (phaseState_sat small p)
  · rename_i empty
    have fixed : b = false := (Option.some.inj out).symm
    rw [fixed]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨a,model,pin⟩
    exact empty ((phase_live small p).mpr ⟨a,model.2,pin⟩)

def join (a b : Option Bool) : Option Bool :=
  if a == some true || b == some true then some true
  else if a == some false && b == some false then some false
  else none

theorem join_exact {a b : Option Bool} {c : Bool} {P Q : Prop}
    (h : join a b = some c)
    (left : ∀ x, a = some x → (x = true ↔ P))
    (right : ∀ x, b = some x → (x = true ↔ Q)) : c = true ↔ P ∨ Q := by
  cases a with
  | none =>
    cases b with
    | none => simp [join] at h
    | some b =>
      cases b <;> simp [join] at h
      subst c
      exact ⟨fun _ => Or.inr ((right true rfl).mp rfl),fun _ => rfl⟩
  | some a =>
    cases a
    · have hp : ¬ P := fun hp => Bool.false_ne_true ((left false rfl).mpr hp)
      cases b with
      | none => simp [join] at h
      | some b =>
        cases b <;> simp [join] at h <;> subst c <;> simpa [hp] using right _ rfl
    · simp [join] at h
      subst c
      exact ⟨fun _ => Or.inl ((left true rfl).mp rfl),fun _ => rfl⟩

def tryPivot (cap : Nat) (s : State) (data : Cache) (v : Nat) : Option Bool :=
  join (tryPhase cap s data (v,false)) (tryPhase cap s data (v,true))

theorem tryPivot_exact {cap : Nat} {s : State} (small : Small s.2) {v : Nat} {b : Bool}
    (out : tryPivot cap s (cache s.2) v = some b) : b = true ↔ Satisfiable s := by
  refine (join_exact out (fun _ => tryPhase_exact small) (fun _ => tryPhase_exact small)).trans ?_
  constructor
  · rintro (⟨a,model,_⟩ | ⟨a,model,_⟩) <;> exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    cases hv : a v
    · exact Or.inl ⟨a,model,hv⟩
    · exact Or.inr ⟨a,model,hv⟩

def scan (cap : Nat) (s : State) : Option Bool :=
  let data := cache s.2
  (candidates s).findSome? (tryPivot cap s data)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then scan cap s else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (out : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  unfold attempt at out
  split at out
  · rename_i checked
    have small : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)
    change (candidates s).findSome? (tryPivot cap s (cache s.2)) = some b at out
    obtain ⟨_,_,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp out
    exact tryPivot_exact small found
  · contradiction

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (SemanticSection.solveMixed cap s).orElse (fun _ => attempt cap s)

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => SemanticSection.solveMixed_exact) (fun _ => attempt_exact) out

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool}
    (old : SemanticSection.solveMixed cap s = some b) : solveMixed cap s = some b := by
  simp [solveMixed,old]

#print axioms phaseState_sat
#print axioms tryPhase_exact
#print axioms tryPivot_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms solveMixed_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod
