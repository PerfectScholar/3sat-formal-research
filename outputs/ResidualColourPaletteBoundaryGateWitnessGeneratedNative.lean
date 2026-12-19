import ResidualColourPaletteBoundaryGateWitnessGeneratedSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable
  (Oracle encOracle encRows build_poly precedes_poly)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encRows
private abbrev O := encOracle
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev P := encPair L L
private abbrev CP := encPair R R
private abbrev Query := encPair O CP
private abbrev Cand := encPair Query P
private abbrev OC := encPair O C
private abbrev Frames := encPair C Zs
private abbrev Fr := encPair Frames O
private abbrev F := encPair C (encPair O C)
private abbrev ScopeCode := encPair D C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B

theorem removeLiteral_poly : ComputableInPolyTime removeLiteral (encPair R L) R := by
  let input := encPair R L
  let eq := beq (snd input L) (fst input L).snd'
  exact filterWithInput
    (test := fun (p : Clause Nat × Lit) l => l != p.2) (fst R L) (bool_not.comp eq)

theorem resolvent_poly : ComputableInPolyTime resolvent (encPair CP P) R := by
  let rows := fst CP P
  let pins := snd CP P
  let l := removeLiteral_poly.comp (rows.fst'.prod pins.fst')
  let r := removeLiteral_poly.comp (rows.snd'.prod pins.snd')
  exact (CanonicalResidual.AutarkyProfile.dedup_poly L).comp (listAppend' l r)

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem conflict_poly : ComputableInPolyTime conflict (encPair O P) B := by
  let pins := snd O P
  exact precedes_poly.comp ((fst O P).prod (pins.fst'.prod (negate_poly.comp pins.snd')))

attribute [local irreducible] conflict resolvent

theorem emit_poly : ComputableInPolyTime emit Cand C := by
  let q := fst Query P
  let pins := snd Query P
  let allowed := conflict_poly.comp (q.fst'.prod pins)
  let row := resolvent_poly.comp (q.snd'.prod pins)
  have check := unary_le' (length_list L) (const (encOut := U) 3)
  have retain : ComputableInPolyTime (fun r : Clause Nat => if r.length ≤ 3 then [r] else []) R C :=
    ite_decide check (cons' id' (const [])) (const [])
  exact allowed.ite (retain.comp row) (const [])

theorem forLeft_poly : ComputableInPolyTime forLeft (encPair Query L) C := by
  let input := encPair Query L
  let p := fst input L
  let make := emit_poly.comp (p.fst'.prod (p.snd'.prod (snd input L)))
  exact flatMapWithInput (f := fun (q : PairQuery × Lit) (m : Lit) => emit (q.1,q.2,m))
    (fst Query L).snd'.snd' make

theorem forPair_poly : ComputableInPolyTime forPair Query C :=
  flatMapWithInput (f := fun (q : PairQuery) (l : Lit) => forLeft (q,l))
    (snd O CP).fst' forLeft_poly

theorem forRow_poly : ComputableInPolyTime forRow (encPair OC R) C := by
  let input := encPair OC R
  let p := fst input R
  let make := forPair_poly.comp (p.fst'.fst'.prod (p.snd'.prod (snd input R)))
  exact flatMapWithInput (f := fun (q : (Oracle × CNF Nat) × Clause Nat) (r : Clause Nat) =>
    forPair (q.1.1,q.2,r)) (fst OC R).snd' make

theorem learn_poly : ComputableInPolyTime learn OC C :=
  (CanonicalResidual.AutarkyProfile.dedup_poly R).comp
    (flatMapWithInput (f := fun (p : Oracle × CNF Nat) (u : Clause Nat) => forRow (p,u))
      (snd O C) forRow_poly)

theorem catalog_poly : ComputableInPolyTime catalog OC C :=
  listAppend' (snd O C) learn_poly

private theorem index_poly : ComputableInPolyTime (fun rs : CNF Nat => rs.zipIdx) C Zs := by
  have row : ComputableInPolyTime (id (α := Row)) (encPair R U) Z :=
    ((fst R U).prod (unary_to_binary.comp (snd R U))).of_enc_eq (fun _ => rfl)
  exact ((map row).comp (zipIdx R)).of_enc_eq (fun _ => by simp)

attribute [local irreducible] catalog Latent.reduce Latent.active

theorem selectRows_poly : ComputableInPolyTime selectRows Fr F := by
  let raw := fst Frames O
  let o := snd Frames O
  let original := (map Semantic.demand_poly).comp raw.snd'
  let extended := index_poly.comp (catalog_poly.comp (o.prod original))
  let kept := Latent.active_poly.comp (o.prod raw.snd')
  let selected := (map (fst R N)).comp (Latent.reduce_poly.comp (o.prod (extended.prod kept)))
  exact raw.fst'.prod (o.prod selected)

theorem prepare_poly : ComputableInPolyTime prepare ScopeCode F :=
  selectRows_poly.comp ((id'.prod (build_poly.comp (fst C Zs))).comp Latent.openFrame_poly)

private theorem combined : ComputableInPolyTime (fun q : Prepared => q.1 ++ q.2.2) F C :=
  listAppend' (fst C (encPair O C)) (snd C (encPair O C)).snd'

theorem foldedScope_poly : ComputableInPolyTime foldedScope ScopeCode C :=
  combined.comp prepare_poly

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  Semantic.solveWith_poly.comp prepare_poly

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem foldPrepared_poly : ComputableInPolyTime foldPrepared Raw C :=
  (fst B (encPair ScopeCode R)).ite (const ([[]] : CNF Nat)) (foldedScope_poly.comp scope_poly)

theorem foldCNF_poly : ComputableInPolyTime foldCNF C C :=
  foldPrepared_poly.comp WitnessSplit.prepare_poly

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly.comp WitnessSplit.prepare_poly) Latent.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated