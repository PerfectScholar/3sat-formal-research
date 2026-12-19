import ResidualPhaseChoiceLeaf
import ResidualPhaseChoicePathNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

namespace CanonicalResidual.ProjectionWidth.ChoiceLeaf

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit blocked)
open ChoicePath (compatible across)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev Q := encPair C R
private abbrev T := encPair Q R
private abbrev P := encPair C C

private theorem feasible_poly :
    ComputableInPolyTime (fun p : CNF Nat × Lit => feasible p.1 p.2) (encPair C L) encBool :=
  bool_not.comp (BinaryAffine.blocked_poly.comp ((fst C L).prod (cons' (snd C L) (const []))))

theorem trim_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => trim p.1 p.2) P C := by
  have filterRow : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat =>
      p.2.filter (feasible p.1.1)) (encPair P R) R :=
    filterWithInput (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) l => feasible p.1.1 l)
      (snd P R) (feasible_poly.comp ((fst (encPair P R) L).fst'.fst'.prod (snd (encPair P R) L)))
  exact mapWithInput (snd C C) filterRow

private theorem across_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat => across p.1.1 p.1.2 p.2) T encBool := by
  let U := encPair T L
  let atA := fst U L
  have check := ChoicePath.compatible_poly.comp (atA.fst'.fst'.fst'.prod (atA.snd'.prod (snd U L)))
  have right := allWithInput (test := fun (p : ((CNF Nat × Clause Nat) × Clause Nat) × Lit) b => compatible p.1.1.1 p.2 b)
    (fst T L).snd' check
  exact allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) a => p.2.all (compatible p.1.1 a))
    (fst Q R).snd' right

private theorem others_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => others p.2 p.1) Q C :=
  filterWithInput (test := fun (p : CNF Nat × Clause Nat) r => r != p.2) (fst C R)
    (bool_not.comp (beq (snd Q R) (fst Q R).snd'))

private theorem neighbors_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × CNF Nat => neighbors p.1.1 p.1.2 p.2)
      (encPair Q C) C :=
  filterWithInput (test := fun (p : (CNF Nat × Clause Nat) × CNF Nat) s => !across p.1.1 p.1.2 s)
    (snd Q C) (bool_not.comp (across_poly.comp ((fst (encPair Q C) R).fst'.prod (snd (encPair Q C) R))))

private theorem eligible_poly :
    ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => eligible p.1.1 p.1.2 p.2)
      (encPair P R) encBool := by
  let source := fst P R
  let candidate := snd P R
  let rest := others_poly.comp (source.snd'.prod candidate)
  let touching := neighbors_poly.comp ((source.fst'.prod candidate).prod rest)
  exact unary_le' ((length_list R).comp touching) (const 1)

theorem pick_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => pick p.1 p.2) P (encOption R) :=
  findWithInput (snd C C) eligible_poly

private theorem restrict_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat => restrictRow p.1.1 p.1.2 p.2) T R := by
  let U := encPair T L
  let atB := fst U L
  let atA := snd U L
  have edge := ChoicePath.compatible_poly.comp (atB.fst'.fst'.fst'.prod (atA.prod atB.snd'))
  have has := anyWithInput (test := fun (p : ((CNF Nat × Clause Nat) × Clause Nat) × Lit) a => compatible p.1.1.1 a p.2)
    (fst T L).fst'.snd' edge
  have tests := filterWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) b =>
    p.1.2.any (fun a => compatible p.1.1 a b)) (snd Q R) has
  exact across_poly.ite (snd Q R) tests

theorem contract_poly :
    ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => contract p.1.1 p.1.2 p.2)
      (encPair P R) C := by
  let M := encPair P R
  have input := fst M R
  have body := restrict_poly.comp ((input.fst'.fst'.prod input.snd').prod (snd M R))
  exact mapWithInput (f := fun (p : (CNF Nat × CNF Nat) × Clause Nat) s => restrictRow p.1.1 p.2 s)
    (others_poly.comp ((fst P R).snd'.prod (snd P R))) body

private theorem emptyRow_poly : ComputableInPolyTime (fun rows : CNF Nat => rows.contains []) C encBool :=
  contains id' (const ([] : Clause Nat))

theorem advance_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => advance p.1 p.2) P C := by
  let rows := snd C C
  have step := optionElimWithInput (body := fun p r => contract p.1 p.2 r) pick_poly rows contract_poly
  exact ((emptyRow_poly.comp rows).ite rows step).of_enc_eq (fun p => by
    cases h : pick p.1 p.2 <;> simp [advance,h])

theorem contract_bits (table rows : CNF Nat) (r : Clause Nat) :
    (C (contract table rows r)).length ≤ (C rows).length := by
  have shrink : (C (contract table rows r)).length ≤ (C (others r rows)).length :=
    length_encList_map_le R R (fun s _ => length_encList_sublist L (restrict_sublist table r s))
  exact shrink.trans (length_encList_sublist R List.filter_sublist)

theorem advance_bits (table rows : CNF Nat) : (C (advance table rows)).length ≤ (C rows).length := by
  unfold advance
  split
  · exact le_rfl
  · cases found : pick table rows
    · exact le_rfl
    · exact contract_bits table rows _

set_option maxHeartbeats 800000 in
theorem sweep_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => sweep p.1 p.2) P C := by
  have fuel := (length_list R).comp (snd C C)
  have loop := (iterateWith_spec (step := advance) (fst C C) fuel (snd C C) advance_poly
    (fun p _ out => (C out).length ≤ (C p.2).length) (fun _ => le_rfl)
    (fun p _ out _ good => (advance_bits p.1 out).trans good)
    (size := fun p => (P p).length) PolyBounded.self (fun p _ out _ good => by
      apply good.trans
      rw [length_encPair]
      omega)).1
  exact loop

theorem decideResidual_poly : ComputableInPolyTime decideResidual C (encOption encBool) := by
  have empty : ComputableInPolyTime (fun rows : CNF Nat => rows.isEmpty) C encBool := by fun_prop
  exact emptyRow_poly.ite (const (some true)) (empty.ite (const (some false)) (const none))

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2) P (encOption encBool) := by
  let table := fst C C
  have blocked := BinaryAffine.blocked_poly.comp (table.prod (const (encOut := R) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (decideResidual_poly.comp (sweep_poly.comp (table.prod trim_poly)))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encBool) :=
  run_poly.comp (BinaryAffine.setup_poly.snd'.prod ChoicePath.remaining_poly)

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) := by
  have result := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ChoicePath.refute_poly
    ((optionSome encBool).comp (snd C encBool))
  apply result.of_enc_eq
  intro f
  cases h : attempt f <;> simp [refute,h]

end CanonicalResidual.ProjectionWidth.ChoiceLeaf

#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.advance_bits
#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.sweep_poly
#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.refute_poly
