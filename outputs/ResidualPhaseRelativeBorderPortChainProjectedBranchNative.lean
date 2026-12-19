import ResidualPhaseRelativeBorderPortChainProjectedBranch
import ResidualPhaseRelativeBorderPortChainProjectedPinsNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableRows)

private abbrev V := encNat
private abbrev B := encBool
private abbrev A := encPins
private abbrev O := encOption B
private abbrev E := encodeTables
private abbrev C := encConstraint encTable V
private abbrev F := encCNF
private abbrev I := encPair V encUnary
private abbrev P := encPair B B

set_option maxHeartbeats 1200000

theorem seen_poly : ComputableInPolyTime
    (fun p : Constraint Table Nat × Place × Place × BitPair => seen p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair C (encPair I (encPair I P))) B := by
  let args := encPair C (encPair I (encPair I P))
  let word := encList B
  let params := fst args word
  let row := snd args word
  let left := params.snd'.fst'.snd'
  let right := params.snd'.snd'.fst'.snd'
  let bits := params.snd'.snd'.snd'
  have agrees := bool_and' (beq (listGetDWithInput row left false) bits.fst')
    (beq (listGetDWithInput row right false) bits.snd')
  have rows := computableInPolyTime_tableRows.comp (encConstraint_rel_polyTime (fst C (encPair I (encPair I P))))
  exact anyWithInput
    (test := fun (p : Constraint Table Nat × Place × Place × BitPair) r =>
      (r.getD p.2.1.2 false==p.2.2.2.1) && (r.getD p.2.2.1.2 false==p.2.2.2.2)) rows agrees

private theorem exclusions_poly : ComputableInPolyTime
    (fun p : Constraint Table Nat × Place × Place => exclusions p.1 p.2.1 p.2.2)
    (encPair C (encPair I I)) F := by
  let query := encPair C (encPair I I)
  let q := fst query P
  let bits := snd query P
  have test := bool_not.comp (seen_poly.comp
    (q.fst'.prod (q.snd'.fst'.prod (q.snd'.snd'.prod bits))))
  have missing := filterWithInput
    (test := fun (p : Constraint Table Nat × Place × Place) b => !seen p.1 p.2.1 p.2.2 b)
    (const (encIn := query) (encOut := encList P) bitPairs) test
  let left := q.snd'.fst'.fst'
  let right := q.snd'.snd'.fst'
  have row : ComputableInPolyTime (fun p : (Constraint Table Nat × Place × Place) × BitPair =>
      [(p.1.2.1.1,!p.2.1),(p.1.2.2.1,!p.2.2)])
      (encPair query P) (encList (encPair V B)) :=
    cons' (left.prod (bool_not.comp bits.fst'))
      (cons' (right.prod (bool_not.comp bits.snd')) (const []))
  exact mapWithInput (f := fun (p : Constraint Table Nat × Place × Place) (b : BitPair) =>
    [(p.2.1.1,!b.1),(p.2.2.1,!b.2)]) missing row

theorem localShadow_poly : ComputableInPolyTime localShadow C F := by
  have positions : ComputableInPolyTime (fun c : Constraint Table Nat => c.scope.zipIdx) C (encList I) :=
    (zipIdx V).comp (encConstraint_scope_polyTime id')
  let input := encPair C I
  let q := fst input I
  have clause := exclusions_poly.comp (q.fst'.prod (q.snd'.prod (snd input I)))
  have inner : ComputableInPolyTime
      (fun p : Constraint Table Nat × Place => p.1.scope.zipIdx.flatMap (exclusions p.1 p.2)) input F :=
    flatMapWithInput (f := fun (p : Constraint Table Nat × Place) j => exclusions p.1 p.2 j)
      (positions.comp (fst C I)) clause
  exact flatMapWithInput (f := fun (c : Constraint Table Nat) i =>
    c.scope.zipIdx.flatMap (exclusions c i)) positions inner

theorem shadow_poly : ComputableInPolyTime shadow E F := by
  refine ((flatten (encList (encPair encNat encBool))).comp (map localShadow_poly)).of_enc_eq ?_
  intro f
  simp [shadow,List.flatten_eq_flatMap,List.flatMap_map,F,encCNF]

theorem probePins_poly : ComputableInPolyTime probePins (encPair E A) B := by
  have input := (snd E A).prod (fst E A)
  exact (optionGetD B).comp ((solveTables_poly.comp (condition_poly.comp input)).prod (const false))

attribute [local irreducible] shadow run selected

theorem candidates_poly : ComputableInPolyTime candidates E (encOption encCandidates) := by
  have cap : ComputableInPolyTime (fun g : Tables => g.length+1) E encUnary :=
    unary_add' (length_list C) (const 1)
  have data : ComputableInPolyTime (fun g : Tables => ((shadow g,g.length+1),selected g))
      E (encPair encContext (encList V)) := (shadow_poly.prod cap).prod selected_poly
  have result := run_poly.comp data
  exact result.of_enc_eq (fun _ => rfl)

private theorem ask_poly : ComputableInPolyTime (fun p : Tables × Candidates => ask p.1 p.2)
    (encPair E encCandidates) B := by
  let input := encPair E encCandidates
  exact anyWithInput (test := fun p pins => probePins (p.1,pins)) (snd E encCandidates)
    (probePins_poly.comp ((fst input A).fst'.prod (snd input A)))

theorem runPart_poly : ComputableInPolyTime runPart E O := by
  exact optionMapWithInput (f := ask) candidates_poly ask_poly

theorem runParts_poly : ComputableInPolyTime runParts E O :=
  Components.settle_poly.comp ((map runPart_poly).comp Components.parts_poly)

theorem solve_poly : ComputableInPolyTime solve encodeNet O :=
  narrow_poly.ite ((capCheck_poly.comp Support.prepared_poly).ite
    (runParts_poly.comp Support.prepared_poly) (const none)) (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
