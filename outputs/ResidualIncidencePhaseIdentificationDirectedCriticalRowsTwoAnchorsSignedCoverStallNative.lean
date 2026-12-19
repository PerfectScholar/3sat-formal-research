import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPadding
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Padding (Shape)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots_poly narrow narrow_poly narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF

private theorem home_poly : ComputableInPolyTime home N N := binary_mul' (const 2) id'

private theorem local_poly : ComputableInPolyTime (fun p : Nat × Nat => localName p.1 p.2) (encPair N N) N := by
  let root := fst N N
  let v := snd N N
  let inside := binary_add' (binary_mul' (const 243) root) v
  let tag := binary_add' (binary_mul' (const 2) inside) (const 1)
  let onPort := beq v (const Witness.neutralPort)
  exact (onPort.ite (home_poly.comp root) tag).of_enc_eq (fun _ => by
    simp only [localName,beq_iff_eq,Function.comp_apply])

attribute [local irreducible] localName Witness.neutralBoard in
private theorem copy_poly : ComputableInPolyTime copy N F := by
  let inRow := fst (encPair N R) L
  let l := snd (encPair N R) L
  let new := local_poly.comp (inRow.fst'.prod l.fst')
  let rename (p : Nat × Clause') (l : Literal Nat) := (localName p.1 l.1,l.2)
  have step : ComputableInPolyTime (fun p : (Nat × Clause') × Literal Nat => rename p.1 p.2)
      (encPair (encPair N R) L) L := new.prod l.snd'
  let row := mapWithInput (f := rename) (snd N R) step
  exact mapWithInput (f := fun (u : Nat) r => r.relabel (localName u))
    (const (encOut := F) Witness.neutralBoard) row

theorem pad_poly : ComputableInPolyTime pad F F := by
  let hLit : ComputableInPolyTime (fun l : Literal Nat => (home l.1,l.2)) L L :=
    (home_poly.comp (fst N B)).prod (snd N B)
  let renamed := map (map hLit)
  let bank := flatMapWithInput (f := fun (_ : Rows) v => copy v)
    pivots_poly (copy_poly.comp (snd F N))
  exact listAppend' renamed bank

def Stalled (f : Rows) : Prop := (∀ r ∈ f,r.length ≤ 3) ∧ SignedCover.discover f = none

def stalledSAT : Set Rows := {f | Stalled f ∧ f.Satisfiable}

def stalledCheck (f : Rows) : Bool := narrow f && (SignedCover.discover f).isNone

theorem stalled_check_exact (f : Rows) : stalledCheck f = true ↔ Stalled f := by
  simp [stalledCheck,Stalled,narrow_exact]

theorem stalled_check_poly : ComputableInPolyTime stalledCheck F B := by
  let isNone := optionElimWithInput (body := fun (_ : Rows) (_ : SignedCover.Plan) => false)
    SignedCover.discover_poly (const (encOut := B) true) (const (encOut := B) false)
  refine bool_and' narrow_poly (isNone.of_enc_eq ?_)
  intro f
  cases SignedCover.discover f <;> rfl

noncomputable def route (f : Rows) : Rows := if Encoding.shapeCheck f then pad f else [[]]

theorem route_poly : ComputableInPolyTime route F F :=
  Encoding.shapeCheck_poly.ite pad_poly (const [[]])

theorem route_exact (f : Rows) :
    (Shape f ∧ f ≠ []) ∧ f.Satisfiable ↔ route f ∈ stalledSAT := by
  change ((Shape f ∧ f ≠ []) ∧ f.Satisfiable) ↔ Stalled (route f) ∧ (route f).Satisfiable
  by_cases good : Encoding.shapeCheck f = true
  · obtain ⟨orig,live⟩ := (Encoding.shapeCheck_exact f).mp good
    have yes : Stalled (pad f) :=
      ⟨fun r hr => ((pad_shape orig).1.1 r hr).1.le,padded_discover_stalls orig⟩
    simp only [route,good,ite_true,yes,true_and,orig,ne_eq,live,not_false_eq_true]
    exact (pad_exact f).symm
  · have bad : ¬ (Shape f ∧ f ≠ []) := fun h => good ((Encoding.shapeCheck_exact f).mpr h)
    simp [route,good,bad,CNF.Satisfiable,CNF.eval_cons]

theorem stalled_complete : NPComplete F stalledSAT := by
  have lower : NPHard F stalledSAT := Encoding.shape_npHard.trans ⟨route,route_poly,route_exact⟩
  have upper : PolyTimeReducible F F stalledSAT ThreeSAT := by
    refine ⟨fun f => if stalledCheck f then f else ([[]] : Rows),
      stalled_check_poly.ite id' (const [[]]),?_⟩
    intro f
    change (Stalled f ∧ f.Satisfiable) ↔ (if stalledCheck f then f else [[]]) ∈ ThreeSAT
    cases h : stalledCheck f with
    | true =>
      have well := (stalled_check_exact f).mp h
      change (Stalled f ∧ f.Satisfiable) ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
      exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨well,p.2⟩⟩
    | false =>
      have declines : ¬ Stalled f := fun good => Bool.false_ne_true
        (h.symm.trans ((stalled_check_exact f).mpr good))
      simp [declines,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact ⟨upper.mem_NP ThreeSAT_npComplete.1,lower⟩

#print axioms pad_poly
#print axioms stalled_check_poly
#print axioms route_poly
#print axioms route_exact
#print axioms stalled_complete

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall
