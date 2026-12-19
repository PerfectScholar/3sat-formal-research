import ResidualSemanticSupportChoiceRelaxation
import ResidualSemanticSupportChoiceMatchingNative

/-! Verify that exception discovery and both matching instances have a polynomial bit cost. -/
namespace CanonicalResidual.SemanticSupport.ChoiceRelaxation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open ChoiceMatching (Choice Tag Lists)

set_option maxHeartbeats 800000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev V := encPair encUnary BatchBinary.encLit
private abbrev Vs := encList V
private abbrev T := encPair V V
private abbrev Ts := encList T
private abbrev E := encPair T T
private abbrev Es := encList E
private abbrev D := encPair R encUnary
private abbrev Rs := encList Vs
private abbrev K := encPair C C
private abbrev O := encOption encBool

private theorem mismatch_poly : ComputableInPolyTime (fun p : (CNF Nat × Tag) × Tag => mismatch p.1.1 p.1.2 p.2)
    (encPair (encPair C T) T) encBool := by
  let left := fst (encPair C T) T
  let a := left.snd'
  let b := snd (encPair C T) T
  have direct := unary_lt' a.fst'.fst' b.fst'.fst'
  have sameRow := beq a.fst'.fst' b.fst'.fst'
  have compatible := ChoicePath.compatible_poly.comp (left.fst'.prod (a.fst'.snd'.prod b.fst'.snd'))
  have separate := bool_not.comp (beq a.snd' b.snd')
  exact bool_and' direct (bool_not.comp (bool_or' sameRow (beq compatible separate)))

theorem exceptions_poly : ComputableInPolyTime (fun p : CNF Nat × List Tag => exceptions p.1 p.2)
    (encPair C Ts) Es := by
  let H := encPair C Ts
  let A := encPair H T
  let read := fst A T
  let a := read.snd'
  let b := snd A T
  have test := mismatch_poly.comp ((read.fst'.fst'.prod a).prod b)
  have keep := filterWithInput (test := fun (p : (CNF Nat × List Tag) × Tag) b => mismatch p.1.1 p.2 b)
    (fst H T).snd' test
  have edges := mapWithInput (f := fun (p : (CNF Nat × List Tag) × Tag) b => (p.2,b)) keep (a.prod b)
  have all := flatMapWithInput (f := fun (p : CNF Nat × List Tag) x => (p.2.filter (mismatch p.1 x)).map (x,·))
    (snd C Ts) edges
  exact (AutarkyProfile.dedup_poly E).comp all

private theorem singleton_poly : ComputableInPolyTime singleton Es (encOption E) := by
  have one := decide_eq' (length_list E) (const 1)
  exact (one.ite (head? E) (const none)).of_enc_eq (fun _ => by simp [singleton,beq_iff_eq])

private theorem pinnedRow_poly : ComputableInPolyTime (fun p : (List Tag × Exception) × ChoicePair.Domain =>
    pinnedRow p.1.1 p.1.2 p.2) (encPair (encPair Ts E) D) Vs := by
  let K := encPair Ts E
  let H := encPair K D
  let p := fst K D
  let row := snd K D
  let exc := p.snd'
  have first := beq row.snd' exc.fst'.fst'.fst'
  have second := beq row.snd' exc.snd'.fst'.fst'
  have colors := ChoiceMatching.rowColors_poly.comp (p.fst'.prod row)
  let prev := fst H V
  let current := snd H V
  have different := bool_not.comp (beq current prev.fst'.snd'.fst'.snd')
  have keep := filterWithInput (test := fun (p : (List Tag × Exception) × ChoicePair.Domain) c => c != p.1.2.1.2)
    colors different
  have shiftPoly : ComputableInPolyTime shift V V :=
    (unary_add' (fst encUnary BatchBinary.encLit) (const 1)).prod (snd encUnary BatchBinary.encLit)
  have program := first.ite (const ([(0,0,false)] : List Choice))
    (second.ite (const ([(0,0,true)] : List Choice)) ((map shiftPoly).comp keep))
  exact program.of_enc_eq (fun _ => rfl)

private theorem reserved_poly : ComputableInPolyTime (fun p : (List Tag × Exception) × CNF Nat =>
    reserved p.1.1 p.2 p.1.2) (encPair (encPair Ts E) C) Rs := by
  let H := encPair Ts E
  let I := encPair H C
  have rows := (zipIdx R).comp (snd H C)
  exact mapWithInput (f := fun (p : (List Tag × Exception) × CNF Nat) d => pinnedRow p.1.1 p.1.2 d)
    rows (pinnedRow_poly.comp ((fst I D).fst'.prod (snd I D)))

private theorem build_poly : ComputableInPolyTime (fun p : (List Tag × CNF Nat) × Exception => build p.1.1 p.1.2 p.2)
    (encPair (encPair Ts C) E) (encOption (encPair Rs Rs)) := by
  let old := fst (encPair Ts C) E
  let gap := snd (encPair Ts C) E
  let rows := old.snd'
  let tags := old.fst'
  have same := beq gap.fst'.snd' gap.snd'.snd'
  have first := ChoiceMatching.lists_poly.comp (tags.prod ((zipIdx R).comp rows))
  have second := reserved_poly.comp ((tags.prod gap).prod rows)
  exact (same.ite ((optionSome (encPair Rs Rs)).comp (first.prod second)) (const none)).of_enc_eq (fun _ => rfl)

theorem checked_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => checked p.1 p.2) K (encOption (encPair Rs Rs)) := by
  let Q := encPair K Ts
  let old := fst K Ts
  let ts := snd K Ts
  have tags : ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
      ChoiceMatching.tags p.1 (ChoicePair.options p.2.zipIdx)) K Ts :=
    ChoiceMatching.tags_poly.comp ((fst C C).prod (ChoicePair.options_poly.comp ((zipIdx R).comp (snd C C))))
  have find := singleton_poly.comp (exceptions_poly.comp (old.fst'.prod ts))
  have use := build_poly.comp (((fst Q E).snd'.prod (fst Q E).fst'.snd').prod (snd Q E))
  have run := optionElimWithInput (body := fun (p : (CNF Nat × CNF Nat) × List Tag) e => build p.2 p.1.2 e)
    find (const none) use
  apply (run.comp (id'.prod tags)).of_enc_eq
  intro p
  let marked := ChoiceMatching.tags p.1 (ChoicePair.options p.2.zipIdx)
  let selected := singleton (exceptions p.1 marked)
  change (encOption (encPair Rs Rs)) (selected.bind (build marked p.2)) =
    (encOption (encPair Rs Rs)) (selected.elim none (build marked p.2))
  cases selected <;> rfl

theorem attempt_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => attempt p.1 p.2) K O := by
  let data := snd K (encPair Rs Rs)
  have answers : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × (Lists × Lists) =>
      ChoiceMatching.decideMatch p.2.1 || ChoiceMatching.decideMatch p.2.2) (encPair K (encPair Rs Rs)) encBool :=
    bool_or' (ChoiceMatching.decideMatch_poly.comp data.fst') (ChoiceMatching.decideMatch_poly.comp data.snd')
  exact optionMapWithInput (f := fun (_ : CNF Nat × CNF Nat) (p : Lists × Lists) =>
    ChoiceMatching.decideMatch p.1 || ChoiceMatching.decideMatch p.2) checked_poly answers

def preferred (table rows : CNF Nat) : Option Bool :=
  (attempt table rows).orElse (fun _ => ChoiceMatching.attempt table rows)

theorem preferred_exact : PinnedMatching.SoundMatcher preferred := by
  intro table rows b hit
  cases found : attempt table rows with
  | none => exact ChoiceMatching.attempt_exact (by simpa [preferred,found] using hit)
  | some answer =>
    have same : answer = b := by simpa [preferred,found] using hit
    subst b
    exact attempt_exact found

theorem preferred_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => preferred p.1 p.2) K O := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) b => some b) attempt_poly
    ChoiceMatching.attempt_poly ((optionSome encBool).comp (snd K encBool))
  exact run.of_enc_eq (fun p => by cases h : attempt p.1 p.2 <;> simp [preferred,h])

def run := PinnedMatching.runWith preferred

theorem run_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names pins : List BinaryAffine.Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows)
    (pinsScope : ∀ m ∈ pins, Unate.flip m ∈ names) {b : Bool}
    (hit : run (BinaryAffine.summary base names) pins rows = some b) :
    b = true ↔ ¬ ∃ a : Nat → Bool, base.eval a = true ∧ BoundaryStates.Fits a pins ∧ rows.eval a = true :=
  PinnedMatching.runWith_exact preferred_exact wide scope pinsScope hit

theorem run_poly : ComputableInPolyTime (fun p : ChoicePath.Query × CNF Nat => run p.1.1 p.1.2 p.2)
    (encPair (encPair C R) C) O := PinnedMatching.runWith_poly preferred_poly

def solve := PinnedMatching.solveWith preferred

theorem solve_sound {k : Nat} {f : CNF Nat} {b : Bool} (hit : solve k f = some b) :
    b = true ↔ f.Satisfiable := PinnedMatching.solveWith_sound preferred_exact hit

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O := PinnedMatching.solveWith_poly preferred_poly k

end CanonicalResidual.SemanticSupport.ChoiceRelaxation
