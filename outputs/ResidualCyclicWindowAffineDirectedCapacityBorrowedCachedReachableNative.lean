import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachable

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)
open Shared (compatible)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := encPinOracle
private abbrev M := encPair L L
private abbrev P := encPair (encPair R L) (encPair M M)
private abbrev Ps := encList P
private abbrev Out := encOption F
private abbrev Base := GuardImplicationTable.encOracle
private abbrev S := encPair XORSAT.encoding F

private abbrev CandidatePair := encPair (encPair O P) P
private abbrev Choices := encPair CandidatePair (encPair M M)

private theorem check_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => Shared.check p.1 p.2)
    (encPair Base R) B := by
  let J := encPair Base R
  let K := encPair J L
  let a := fst K L
  let b := snd K L
  let o := a.fst'.fst'
  let x := a.snd'
  let pairs := Shared.compatible_poly.comp (o.prod (x.prod b))
  let row := allWithInput (test := fun (p : (Oracle × Clause Nat) × Lit) y => compatible p.1.1 p.2 y)
    (fst J L).snd' pairs
  let all := allWithInput (test := fun (p : Oracle × Clause Nat) x => p.2.all (compatible p.1 x))
    (snd Base R) row
  exact bool_and' (bool_not.comp (fst Base R).fst') all

private theorem antecedents_poly :
    ComputableInPolyTime (fun p : ((PinOracle × Plan) × Plan) × (Move × Move) =>
      antecedents p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2) Choices R := by
  let a := fst CandidatePair (encPair M M)
  let b := snd CandidatePair (encPair M M)
  exact cons' a.fst'.fst'.snd' (cons' a.fst'.snd'.fst'.snd'
    (cons' a.snd'.fst'.snd' (cons' b.fst'.fst' (cons' b.snd'.fst' (const [])))))

attribute [local irreducible] antecedents Shared.check pinCompatible in
private theorem checks_pair_poly :
    ComputableInPolyTime (fun p : ((PinOracle × Plan) × Plan) × (Move × Move) =>
      checksPair p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) Choices B := by
  let o := (fst CandidatePair (encPair M M)).fst'.fst'
  let choice := snd CandidatePair (encPair M M)
  let okay := pin_compatible_poly.comp (o.prod (choice.fst'.snd'.prod choice.snd'.snd'))
  let joint := check_poly.comp (o.fst'.prod antecedents_poly)
  exact okay.ite (const true) (bool_not.comp joint)

attribute [local irreducible] checksPair in
theorem together_poly : ComputableInPolyTime
    (fun p : (PinOracle × Plan) × Plan => together p.1.1 p.1.2 p.2) CandidatePair B := by
  let S₁ := encPair CandidatePair M
  let score := checks_pair_poly.comp (((fst S₁ M).fst').prod ((fst S₁ M).snd'.prod (snd S₁ M)))
  let moves : ComputableInPolyTime (fun p : Plan => [p.2.1,p.2.2]) P (encList M) :=
    cons' (snd (encPair R L) (encPair M M)).fst' (cons' (snd (encPair R L) (encPair M M)).snd' (const []))
  let right := allWithInput (test := fun (p : ((PinOracle × Plan) × Plan) × Move) n =>
    checksPair p.1.1.1 p.1.1.2 p.1.2 p.2 n) (moves.comp (fst CandidatePair M).snd') score
  let both := allWithInput (test := fun (p : (PinOracle × Plan) × Plan) m =>
    [p.2.2.1,p.2.2.2].all (checksPair p.1.1 p.1.2 p.2 m))
    (moves.comp (fst (encPair O P) P).snd') right
  exact (beq (fst (encPair O P) P).snd' (snd (encPair O P) P)).ite (const true) both

private theorem remaining_poly :
    ComputableInPolyTime (fun p : Clause Nat × Lit => remaining p.1 p.2) (encPair R L) R := by
  let p := fst (encPair R L) L
  let l := snd (encPair R L) L
  exact filterWithInput (test := fun (p : Clause Nat × Lit) l => l != p.2)
    (fst R L) (bool_not.comp (beq l p.snd'))

attribute [local irreducible] remaining in
private theorem clauses_poly : ComputableInPolyTime clauses Ps F :=
  map (remaining_poly.comp (fst (encPair R L) (encPair M M)))

attribute [local irreducible] Cached.prepare Cached.plans together Borrowed.clauses in
theorem project_rows_poly : ComputableInPolyTime (fun p : PinOracle × CNF Nat => projectRows p.1 p.2)
    (encPair O F) Out := by
  let Pack := encPair O Ps
  let W := encPair Pack P
  let p := fst W P
  let r := snd W P
  let ps := snd O Ps
  let inner := allWithInput (test := fun (p : (PinOracle × List Plan) × Plan) r =>
    together p.1.1 p.2 r) (ps.comp (fst Pack P))
    (together_poly.comp ((p.fst'.fst'.prod p.snd').prod r))
  let outer := allWithInput (test := fun (p : PinOracle × List Plan) q =>
    p.2.all (together p.1 q)) ps inner
  let out := clauses_poly.comp ps
  let run := outer.ite ((optionSome F).comp out) (const none)
  let wrap := ((fst O (encPair F F)).prod Cached.plans_poly).comp Cached.prepare_poly
  exact (run.comp wrap).of_enc_eq fun _ => rfl

attribute [local irreducible] projectRows Cached.detectsConflict in
theorem inspect_poly :
    ComputableInPolyTime (fun p : (Oracle × CNF Nat) × Lit => inspect p.1.1 p.1.2 p.2)
      (encPair (encPair Base F) L) B := by
  let J := encPair (encPair Base F) L
  let packed := fst (encPair Base F) L
  let p := snd (encPair Base F) L
  let project := project_rows_poly.comp ((packed.fst'.prod p).prod packed.snd')
  let q := fst J F
  let rows := cons' (cons' q.snd' (const ([] : Clause Nat))) (snd J F)
  let ask := Cached.detects_conflict_poly.comp (q.fst'.fst'.prod rows)
  exact optionElimWithInput (body := fun (p : (Oracle × CNF Nat) × Lit) extra =>
    Cached.detectsConflict p.1.1 ([p.2] :: extra)) project (const false) ask

attribute [local irreducible] inspect in
private theorem reports_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat => reports p.1 p.2)
    (encPair Base F) R := by
  let rows := snd Base F
  let catalogue := ((AutarkyProfile.dedup_poly L).comp (flatten L)).comp rows
  exact filterWithInput (test := fun (p : Oracle × CNF Nat) l => inspect p.1 p.2 l) catalogue inspect_poly

attribute [local irreducible] Signed.recover reports GuardImplicationTable.build in
theorem refutes_poly : ComputableInPolyTime refutes S B := by
  let K := encPair F R
  let p := fst (encPair K R) L
  let l := snd (encPair K R) L
  let row := allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) l => p.1.2.contains l)
    (snd K R) (contains p.fst'.snd' l)
  let scan := anyWithInput (test := fun (p : CNF Nat × Clause Nat) r => r.all (p.2.contains ·))
    (fst F R) row
  let prep := (snd Base F).prod reports_poly
  let cached := (GuardImplicationTable.build_poly.comp (snd XORSAT.encoding F)).prod Signed.recover_poly
  exact (scan.comp prep).comp cached

attribute [local irreducible] refutes in
theorem decide_on_poly : ComputableInPolyTime decideOn S (encOption B) :=
  (bool_and' ((computableInPolyTime_all_length_le 2).comp (snd XORSAT.encoding F)) refutes_poly).ite
    (const (some false)) (const none)

attribute [local irreducible] decideOn CapacityBranch.condition in
theorem decide_denied_poly : ComputableInPolyTime (fun p : State × Clause Nat => decideDenied p.1 p.2)
    (encPair S R) (encOption B) := decide_on_poly.comp CapacityBranch.condition_poly

theorem checked_move_pair_poly :
    ComputableInPolyTime (fun p : ((PinOracle × Plan) × Plan) × (Move × Move) =>
      checksPair p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) Choices B :=
  checks_pair_poly

#print axioms together_poly
#print axioms project_rows_poly
#print axioms inspect_poly
#print axioms refutes_poly
#print axioms decide_denied_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable
