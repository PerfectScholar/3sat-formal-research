import ResidualPhaseChoiceRepair
import ResidualPhaseChoiceHellyNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

namespace CanonicalResidual.ProjectionWidth.ChoiceRepair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain Choice Relation State offer allowed)
open BinaryAffine (Lit)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev F := encPair T V
private abbrev P := encPair S D
private abbrev M := encPair V V
private abbrev Ms := encList M

set_option maxHeartbeats 1200000

private theorem image_poly :
    ComputableInPolyTime (fun p : ((Relation × Choice) × Domain) × Lit => image p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair F D) L) L := by
  let ctx := encPair F D
  let input := encPair ctx L
  let src := fst ctx L
  let literal := snd ctx L
  have choose := ChoicePair.offer_poly.comp (src.snd'.prod literal)
  have test := ChoicePair.allowed_poly.comp (src.fst'.fst'.prod (src.fst'.snd'.prod choose))
  let carry := fst input L
  let alt := snd input L
  have alternate := ChoicePair.offer_poly.comp (carry.fst'.snd'.prod alt)
  have ok := ChoicePair.allowed_poly.comp (carry.fst'.fst'.fst'.prod (carry.fst'.fst'.snd'.prod alternate))
  have found := findWithInput (test := fun (p : ((Relation × Choice) × Domain) × Lit) l =>
    allowed p.1.1.1 p.1.1.2 (offer p.1.2 l)) src.snd'.fst' ok
  exact test.ite literal (optionGetDWithInput found literal)

private theorem moves_poly :
    ComputableInPolyTime (fun p : (Relation × Choice) × List Domain => moves p.1.1 p.1.2 p.2)
      (encPair F G) Ms := by
  let source := encPair F G
  let rows := encPair source D
  let fields := fst rows L
  let locate := fields.snd'
  let lit := snd rows L
  have old := ChoicePair.offer_poly.comp (locate.prod lit)
  have new := image_poly.comp ((fields.fst'.fst'.prod locate).prod lit)
  have rename := ChoicePair.offer_poly.comp (locate.prod new)
  have row := mapWithInput (f := fun (p : ((Relation × Choice) × List Domain) × Domain) l =>
    move p.1.1.1 p.1.1.2 p.2 l) (snd source D).fst' (old.prod rename)
  exact flatMapWithInput (snd F G) row

private theorem pairTest_poly :
    ComputableInPolyTime (fun p : (Relation × Move) × Move => pairTest p.1.1 p.1.2 p.2)
      (encPair (encPair T M) M) encBool := by
  let q := encPair T M
  let src := fst q M
  let a := src.snd'
  let b := snd q M
  let rel := src.fst'
  have old := ChoicePair.allowed_poly.comp (rel.prod (a.fst'.prod b.fst'))
  have new := ChoicePair.allowed_poly.comp (rel.prod (a.snd'.prod b.snd'))
  have diff := bool_not.comp (beq a.fst'.fst' b.fst'.fst')
  exact (bool_and' diff old).ite new (const true)

private abbrev TableInput := (Relation × Choice) × Relation × List Move
private abbrev encTableInput := encPair F (encPair T Ms)

theorem validates_poly :
    ComputableInPolyTime (fun p : (Relation × Choice) × State => validates p.1.1 p.1.2 p.2)
      (encPair F S) encBool := by
  let ctx := fst F S
  let output := snd F S
  have all := moves_poly.comp (ctx.prod output.fst')
  have state := ctx.prod (output.snd'.prod all)
  let point := fst encTableInput M
  let one := snd encTableInput M
  have enabled := ChoicePair.allowed_poly.comp (point.fst'.fst'.prod (point.fst'.snd'.prod one.snd'))
  have unary := allWithInput (test := fun (p : TableInput) (m : Move) => allowed p.1.1 p.1.2 m.2)
    (snd F (encPair T Ms)).snd' enabled
  let pair := encPair encTableInput M
  let withA := fst pair M
  have checker := pairTest_poly.comp ((withA.fst'.snd'.fst'.prod withA.snd').prod (snd pair M))
  have row := allWithInput (test := fun (p : TableInput × Move) m => pairTest p.1.2.1 p.2 m)
    point.snd'.snd' checker
  have allPairs := allWithInput (test := fun (p : TableInput) m => p.2.2.all (pairTest p.2.1 m))
    (snd F (encPair T Ms)).snd' row
  exact (bool_and' unary allPairs).comp state

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P encBool := by
  let Ctx := encPair P S
  let src := fst Ctx L
  let value := snd Ctx L
  have target := ChoicePair.offer_poly.comp (src.fst'.snd'.prod value)
  have test := validates_poly.comp ((src.fst'.fst'.snd'.prod target).prod src.snd')
  have offerAll := anyWithInput (test := fun (p : (State × Domain) × State) z =>
    validates p.1.1.2 (offer p.1.2 z) p.2) (fst P S).snd'.fst' test
  exact offerAll.comp (id'.prod ChoiceHelly.project_poly)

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
  have check := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact check.ite (const (some true))
    (ChoicePair.decideResidual_poly.comp (sweep_poly.comp ChoicePair.start_poly))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encBool) :=
  run_poly.comp (BinaryAffine.setup_poly.snd'.prod ChoicePath.remaining_poly)

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) := by
  have program := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ChoiceHelly.refute_poly
    ((optionSome encBool).comp (snd C encBool))
  exact program.of_enc_eq (fun f => by cases h : attempt f <;> simp [refute,h])

end CanonicalResidual.ProjectionWidth.ChoiceRepair

#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.validates_poly
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.sweep_poly
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.refute_poly
