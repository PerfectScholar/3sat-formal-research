import ResidualPhaseChoiceHelly
import ResidualPhaseChoicePairNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain Choice Relation State offer allowed joint options)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev Q := encPair T D
private abbrev P := encPair S D
private abbrev W := encPair E V

set_option maxHeartbeats 1200000

theorem commonThree_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × (Choice × Choice) × Choice =>
      commonThree p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) (encPair Q W) encBool := by
  let input := encPair Q W
  let args := fst input L
  let choice := ChoicePair.offer_poly.comp (args.fst'.snd'.prod (snd input L))
  let old := args.fst'.fst'
  let right := args.snd'
  have a := ChoicePair.allowed_poly.comp (old.prod (choice.prod right.fst'.fst'))
  have b := ChoicePair.allowed_poly.comp (old.prod (choice.prod right.fst'.snd'))
  have c := ChoicePair.allowed_poly.comp (old.prod (choice.prod right.snd'))
  exact anyWithInput (test := fun (p : (Relation × Domain) × (Choice × Choice) × Choice) z =>
    (allowed p.1.1 (offer p.1.2 z) p.2.1.1 && allowed p.1.1 (offer p.1.2 z) p.2.1.2) &&
      allowed p.1.1 (offer p.1.2 z) p.2.2) (fst Q W).snd'.fst' (bool_and' (bool_and' a b) c)

private theorem constrain_poly : ComputableInPolyTime (fun p : Relation × Domain => constrain p.1 p.2) Q T :=
  filterWithInput (test := fun (p : Relation × Domain) (e : ChoicePair.Edge) => joint p.1 p.2 e.1 e.2)
    (fst T D) ChoicePair.joint_poly

theorem project_poly : ComputableInPolyTime (fun p : State × Domain => project p.1 p.2) P S := by
  let s := fst S D
  let r := snd S D
  have rest := ChoicePair.others_poly.comp (s.fst'.prod r)
  have args := s.snd'.prod r
  have rows := mapWithInput (f := fun (p : State × Domain) d => ChoicePair.restrict p.1.2 p.2 d)
    rest (ChoicePair.restrict_poly.comp ((args.comp (fst P D)).prod (snd P D)))
  exact rows.prod (constrain_poly.comp args)

private theorem coherent_poly :
    ComputableInPolyTime (fun p : Relation × ChoicePair.Edge => coherent p.1 p.2.1 p.2.2) (encPair T E) encBool := by
  let ab := snd T E
  exact (beq ab.fst'.fst' ab.snd'.fst').ite (beq ab.fst'.snd' ab.snd'.snd') ChoicePair.allowed_poly

theorem coherent_choices_poly :
    ComputableInPolyTime (fun p : Relation × ChoicePair.Edge => coherent p.1 p.2.1 p.2.2)
      (encPair T E) encBool := coherent_poly

private abbrev Data := (Relation × Domain) × (Relation × List Choice)
private abbrev encData := encPair Q (encPair T (encList V))

theorem bad_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × State => bad p.1.1 p.1.2 p.2)
      (encPair Q S) encBool := by
  let I := encPair encData V
  let J := encPair I V
  let data := (fst J V).fst'.fst'
  let a := (fst J V).fst'.snd'
  let b := (fst J V).snd'
  let c := snd J V
  let after := data.snd'.fst'
  have ac := coherent_poly.comp (after.prod (a.prod c))
  have bc := coherent_poly.comp (after.prod (b.prod c))
  have check := commonThree_poly.comp (data.fst'.prod ((a.prod b).prod c))
  have scanC := anyWithInput (test := fun (p : (Data × Choice) × Choice) z =>
    (coherent p.1.1.2.1 p.1.2 z && coherent p.1.1.2.1 p.2 z) &&
      !commonThree p.1.1.1.1 p.1.1.1.2 p.1.2 p.2 z)
    (fst I V).fst'.snd'.snd' (bool_and' (bool_and' ac bc) (bool_not.comp check))
  have ab := coherent_poly.comp ((fst I V).fst'.snd'.fst'.prod ((fst I V).snd'.prod (snd I V)))
  have scanB := anyWithInput (test := fun (p : Data × Choice) b =>
    coherent p.1.2.1 p.2 b && p.1.2.2.any (fun z =>
      (coherent p.1.2.1 p.2 z && coherent p.1.2.1 b z) && !commonThree p.1.1.1 p.1.1.2 p.2 b z))
    (fst encData V).snd'.snd' (bool_and' ab scanC)
  have scanA := anyWithInput (test := fun (p : Data) a => p.2.2.any (fun b =>
    coherent p.2.1 a b && p.2.2.any (fun z =>
      (coherent p.2.1 a z && coherent p.2.1 b z) && !commonThree p.1.1 p.1.2 a b z)))
    (snd Q (encPair T (encList V))).snd' scanB
  let state := snd Q S
  exact scanA.comp ((fst Q S).prod (state.snd'.prod (ChoicePair.options_poly.comp state.fst')))

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P encBool := by
  let s := fst S D
  let r := snd S D
  have fits := unary_le' ((length_list L).comp r.fst') (const 3)
  have all := bad_poly.comp ((s.snd'.prod r).prod project_poly)
  exact bool_and' fits (bool_not.comp all)

private theorem pick_poly : ComputableInPolyTime pick S (encOption D) :=
  findWithInput (fst G T) eligible_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  have work := optionElimWithInput (body := project) pick_poly id' project_poly
  exact (ChoicePair.emptyDomain_poly.ite id' work).of_enc_eq (fun s => by cases h : pick s <;> simp [advance,h])

theorem project_bits (s : State) (r : Domain) : (S (project s r)).length ≤ (S s).length := by
  have smaller (d : Domain) : (D (ChoicePair.restrict s.2 r d)).length ≤ (D d).length := by
    have sub : (R (ChoicePair.restrict s.2 r d).1).length ≤ (R d.1).length :=
      length_encList_sublist L (ChoicePair.restrict_sublist s.2 r d)
    rw [length_encPair,length_encPair]
    change 2 * (R (ChoicePair.restrict s.2 r d).1).length + 1 + (encUnary d.2).length ≤ _
    omega
  have rows : (G (project s r).1).length ≤ (G s.1).length :=
    (length_encList_map_le D D (fun d _ => smaller d)).trans (length_encList_sublist D List.filter_sublist)
  have edges : (T (project s r).2).length ≤ (T s.2).length :=
    length_encList_sublist E (constrain_sublist ..)
  rw [length_encPair,length_encPair]
  omega

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  unfold advance
  split
  · exact le_rfl
  · cases found : pick s
    · exact le_rfl
    · exact project_bits ..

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
  have program := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ChoicePair.refute_poly
    ((optionSome encBool).comp (snd C encBool))
  exact program.of_enc_eq (fun f => by cases h : attempt f <;> simp [refute,h])

end CanonicalResidual.ProjectionWidth.ChoiceHelly

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.bad_poly
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.project_bits
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.refute_poly
