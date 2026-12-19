import ResidualPhaseChoiceRepairSynthesis
import ResidualPhaseChoiceRepairNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

namespace CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain Choice Relation State offer allowed)
open BinaryAffine (Lit)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev Vs := encList V
private abbrev T := encList (encPair V V)
private abbrev S := encPair G T
private abbrev F := encPair T V
private abbrev E := encPair V Vs
private abbrev I := encPair E encUnary
private abbrev Is := encList I
private abbrev P := encPair S D

set_option maxHeartbeats 1600000

private theorem candidates_poly :
    ComputableInPolyTime (fun p : ((Relation × Choice) × Domain) × Lit =>
      candidates p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair (encPair F D) L) Vs := by
  let ctx := encPair F D
  let input := encPair ctx L
  let src := fst ctx L
  let lit := snd ctx L
  have old := ChoicePair.offer_poly.comp (src.snd'.prod lit)
  have fixed := ChoicePair.allowed_poly.comp (src.fst'.fst'.prod (src.fst'.snd'.prod old))
  let carry := fst input L
  let item := snd input L
  have value := ChoicePair.offer_poly.comp (carry.fst'.snd'.prod item)
  have ok := ChoicePair.allowed_poly.comp (carry.fst'.fst'.fst'.prod (carry.fst'.fst'.snd'.prod value))
  have good := filterWithInput (test := fun (p : ((Relation × Choice) × Domain) × Lit) y =>
    allowed p.1.1.1 p.1.1.2 (offer p.1.2 y)) src.snd'.fst' ok
  have all := mapWithInput (f := fun (p : ((Relation × Choice) × Domain) × Lit) y => offer p.1.2 y) good value
  exact fixed.ite (cons' old (const [])) all

private theorem entries_poly :
    ComputableInPolyTime (fun p : (Relation × Choice) × List Domain => entries p.1.1 p.1.2 p.2)
      (encPair F G) (encList E) := by
  let ctx := encPair F G
  let rowCtx := encPair ctx D
  let fields := fst rowCtx L
  let lit := snd rowCtx L
  have old := ChoicePair.offer_poly.comp (fields.snd'.prod lit)
  have options := candidates_poly.comp ((fields.fst'.fst'.prod fields.snd').prod lit)
  have row := mapWithInput (f := fun (p : ((Relation × Choice) × List Domain) × Domain) x =>
      (offer p.2 x,candidates p.1.1.1 p.1.1.2 p.2 x)) (snd ctx D).fst' (old.prod options)
  exact flatMapWithInput (snd F G) row

private theorem slot_poly (b : Bool) : ComputableInPolyTime (fun i => slot i b) I (encOption V) := by
  let choices := (fst E encUnary).snd'
  cases b
  · exact (ComputableInPolyTime.head? V).comp choices
  · exact (ComputableInPolyTime.head? V).comp ((listTail V).comp choices)

private theorem image_poly (b : Bool) : ComputableInPolyTime (fun i => image i b) I V :=
  optionGetDWithInput (slot_poly b) (fst E encUnary).fst'

private theorem compatible_poly (a b : Bool) :
    ComputableInPolyTime (fun p : (Relation × Indexed) × Indexed => compatible p.1.1 p.1.2 p.2 a b)
      (encPair (encPair T I) I) encBool := by
  let left := fst (encPair T I) I
  let right := snd (encPair T I) I
  let x := left.snd'.fst'.fst'
  let y := right.fst'.fst'
  let rel := left.fst'
  have old := ChoicePair.allowed_poly.comp (rel.prod (x.prod y))
  have new := ChoicePair.allowed_poly.comp (rel.prod (((image_poly a).comp left.snd').prod
    ((image_poly b).comp right)))
  have diff := bool_not.comp (beq x.fst' y.fst')
  exact (bool_and' diff old).ite new (const true)

private theorem clauseLit_poly (b : Bool) : ComputableInPolyTime (fun i : Indexed => (i.2,!b)) I L :=
  (unary_to_binary.comp (snd E encUnary)).prod (const (!b))

private theorem unary_poly (a : Bool) : ComputableInPolyTime (fun i => unary i a) I C := by
  have existsSlot := optionIsSome (slot_poly a)
  have unit := cons' (clauseLit_poly a) (const ([] : Clause Nat))
  exact (existsSlot.ite (const []) (cons' unit (const []))).of_enc_eq (fun i => by
    cases found : slot i a <;> simp [unary,reject,found])

private theorem binary_poly (a b : Bool) :
    ComputableInPolyTime (fun p : (Relation × Indexed) × Indexed => binary p.1.1 p.1.2 p.2 a b)
      (encPair (encPair T I) I) C := by
  let left := fst (encPair T I) I
  let right := snd (encPair T I) I
  have first := (clauseLit_poly a).comp left.snd'
  have second := (clauseLit_poly b).comp right
  have clause := cons' first (cons' second (const ([] : Clause Nat)))
  exact (bool_not.comp (compatible_poly a b)).ite (cons' clause (const [])) (const [])

private theorem pairs_poly :
    ComputableInPolyTime (fun p : (Relation × Indexed) × Indexed => pairs p.1.1 p.1.2 p.2)
      (encPair (encPair T I) I) C :=
  listAppend' (listAppend' (listAppend' (binary_poly false false) (binary_poly false true))
    (binary_poly true false)) (binary_poly true true)

theorem encode_poly :
    ComputableInPolyTime (fun p : Relation × List Indexed => encode p.1 p.2) (encPair T Is) C := by
  let ctx := encPair T Is
  let pair := encPair ctx I
  let left := fst pair I
  have each := pairs_poly.comp ((left.fst'.fst'.prod left.snd').prod (snd pair I))
  have rows := flatMapWithInput (f := fun (p : (Relation × List Indexed) × Indexed) j =>
    pairs p.1.1 p.2 j) (fst ctx I).snd' each
  have units := (listAppend' (unary_poly false) (unary_poly true)).comp (snd ctx I)
  exact flatMapWithInput (snd T Is) (listAppend' units rows)

private theorem numbered_poly :
    ComputableInPolyTime (fun p : (Relation × Choice) × State => (entries p.1.1 p.1.2 p.2.1).zipIdx)
      (encPair F S) Is := by
  let prior := fst F S
  let after := snd F S
  have pool : ComputableInPolyTime (fun p : (Relation × Choice) × State => entries p.1.1 p.1.2 p.2.1)
      (encPair F S) (encList E) := entries_poly.comp (prior.prod after.fst')
  exact (ComputableInPolyTime.zipIdx E).comp pool

section
attribute [local irreducible] encode entries

private theorem prepare_poly :
    ComputableInPolyTime (fun p : (Relation × Choice) × State =>
      (p.2.2,(entries p.1.1 p.1.2 p.2.1).zipIdx)) (encPair F S) (encPair T Is) :=
  ((snd F S).snd').prod numbered_poly

theorem query_poly :
    ComputableInPolyTime (fun p : (Relation × Choice) × State => query p.1.1 p.1.2 p.2)
      (encPair F S) C :=
  encode_poly.comp prepare_poly

end

theorem check_poly :
    ComputableInPolyTime (fun p : (Relation × Choice) × State => check p.1.1 p.1.2 p.2)
      (encPair F S) encBool :=
  TwoSAT.computableInPolyTime_solve.comp query_poly

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P encBool := by
  let ctx := encPair P S
  let src := fst ctx L
  let value := snd ctx L
  have target := ChoicePair.offer_poly.comp (src.fst'.snd'.prod value)
  have test := check_poly.comp ((src.fst'.fst'.snd'.prod target).prod src.snd')
  have scan := anyWithInput (test := fun (p : (State × Domain) × State) z =>
    check p.1.1.2 (offer p.1.2 z) p.2) (fst P S).snd'.fst' test
  exact scan.comp (id'.prod ChoiceHelly.project_poly)

private theorem pick_poly : ComputableInPolyTime pick S (encOption D) :=
  findWithInput (fst G T) eligible_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  have work := optionElimWithInput (body := ChoiceHelly.project) pick_poly id' ChoiceHelly.project_poly
  exact (ChoicePair.emptyDomain_poly.ite id' work).of_enc_eq (fun s => by cases h : pick s <;> simp [advance,h])

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  unfold advance
  split
  · exact le_rfl
  · cases h : pick s
    · exact le_rfl
    · exact ChoiceHelly.project_bits ..

theorem sweep_poly : ComputableInPolyTime sweep S S := by
  have fuel := (length_list D).comp (fst G T)
  exact (iterate_spec fuel id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (advance_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

theorem run_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2) (encPair C C) (encOption encBool) := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact blocked.ite (const (some true))
    (ChoicePair.decideResidual_poly.comp (sweep_poly.comp ChoicePair.start_poly))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encBool) :=
  run_poly.comp (BinaryAffine.setup_poly.snd'.prod ChoicePath.remaining_poly)

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) := by
  have program := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ChoiceRepair.refute_poly
    ((optionSome encBool).comp (snd C encBool))
  exact program.of_enc_eq (fun f => by cases h : attempt f <;> simp [refute,h])

end CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis

#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.query_poly
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.check_poly
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.refute_poly
