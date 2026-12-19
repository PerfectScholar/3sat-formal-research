import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeel

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.Articulation (Query regions regions_poly)
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev K := encList N
private abbrev Q := encPair F N
private abbrev Verdict := encOption B

theorem partner_poly :
    ComputableInPolyTime (fun p : Literal Nat × Clause' => partner p.1 p.2) (encPair L R) (encOption L) := by
  let ctx := fst (encPair L R) L
  let k := snd (encPair L R) L
  let test (p : Literal Nat × Clause') (k : Literal Nat) := k.2 != p.1.2
  have same : ComputableInPolyTime (fun p : (Literal Nat × Clause') × Literal Nat => test p.1 p.2)
      (encPair (encPair L R) L) B := bool_not.comp (beq k.snd' ctx.fst'.snd')
  let found := findWithInput (test := test) (snd L R) same
  let fallback := (ComputableInPolyTime.head? (encL := R) L).comp (snd L R)
  let run := optionElimWithInput (body := fun (_ : Literal Nat × Clause') k => some k)
    found fallback ((optionSome L).comp (snd (encPair L R) L))
  exact run.of_enc_eq (fun p => by
    unfold partner test
    cases p.2.find? (fun k => k.2 != p.1.2) <;> simp)

theorem negate_poly : ComputableInPolyTime (fun l : Literal Nat => l.negate) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem pair_rows_poly :
    ComputableInPolyTime (fun p : Literal Nat × Literal Nat => pairRows p.1 p.2) (encPair L L) F := by
  let l := fst L L
  let k := snd L L
  let raw := cons' l (cons' k (const (encOut := R) []))
  let other := cons' (negate_poly.comp l) (cons' (negate_poly.comp k) (const (encOut := R) []))
  exact cons' raw (cons' other (const (encOut := F) []))

attribute [local irreducible] partner pairRows in
private theorem row_code_poly : ComputableInPolyTime rowCode R F := by
  let body (q : Clause') (l : Literal Nat) := (partner l q.tail).elim [[]] (pairRows l)
  let found := partner_poly.comp ((snd R L).prod ((ComputableInPolyTime.tail (encA := L)).comp (fst R L)))
  have build : ComputableInPolyTime (fun p : Clause' × Literal Nat => body p.1 p.2) (encPair R L) F :=
    optionElimWithInput (body := fun (p : Clause' × Literal Nat) k => pairRows p.2 k)
      found (const (encOut := F) [[]]) (pair_rows_poly.comp ((fst (encPair R L) L).snd'.prod (snd (encPair R L) L)))
  exact (optionElimWithInput (body := body) (ComputableInPolyTime.head? (encL := R) L)
    (const (encOut := F) [[]]) build).of_enc_eq (fun r => by cases r <;> rfl)

attribute [local irreducible] rowCode in
theorem code_poly : ComputableInPolyTime code F F :=
  flatMapWithInput (f := fun (_ : Rows) r => rowCode r) id' (row_code_poly.comp (snd F R))

theorem check_poly : ComputableInPolyTime check F B := TwoSAT.computableInPolyTime_solve.comp code_poly

attribute [local irreducible] regions check TwoTerminal.localRows in
private theorem qualified_poly : ComputableInPolyTime qualified Q (encList K) := by
  let input := (fst Q K).fst'.prod (snd Q K)
  have test : ComputableInPolyTime (fun p : Query × Names => check (TwoTerminal.localRows p.1.1 p.2))
      (encPair Q K) B := check_poly.comp (TwoTerminal.localRows_poly.comp input)
  exact filterWithInput (test := fun (q : Query) s => check (TwoTerminal.localRows q.1 s)) regions_poly test

attribute [local irreducible] qualified in
theorem areas_poly : ComputableInPolyTime areas F (encList K) :=
  flatMapWithInput (f := fun (f : Rows) root => qualified (f,root))
    (CNF.computableInPolyTime_distinctVars N) qualified_poly

attribute [local irreducible] areas in
theorem prepare_poly : ComputableInPolyTime prepare F F :=
  TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp areas_poly))

attribute [local irreducible] prepare SignedCover.solve narrow in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let first := SignedCover.solve_poly.comp prepare_poly
  let more := optionElimWithInput (body := fun (_ : Rows) b => some b)
    first SignedCover.solve_poly ((optionSome B).comp (snd F B))
  exact (narrow_poly.ite more SignedCover.solve_poly).of_enc_eq (fun f => by
    unfold solve
    cases narrow f
    · rfl
    · cases h : SignedCover.solve (prepare f) <;> simp [h])

#print axioms partner_poly
#print axioms negate_poly
#print axioms pair_rows_poly
#print axioms code_poly
#print axioms check_poly
#print axioms areas_poly
#print axioms prepare_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel
