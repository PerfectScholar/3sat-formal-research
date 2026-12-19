import ResidualSemanticSupportChoiceLearning
import ResidualSemanticSupportPairLearningNative
import ResidualPhaseChoiceHellyNative

namespace CanonicalResidual.SemanticSupport.PinnedChoices

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encPair C R
private abbrev I := encPair Q C

set_option maxHeartbeats 700000

private theorem live_poly : ComputableInPolyTime (fun p : ChoicePath.Query × Literal Nat =>
    ChoicePath.live p.1 p.2) (encPair Q L) encBool := by
  let q := fst Q L
  exact bool_not.comp (BinaryAffine.blocked_poly.comp (q.fst'.prod (cons' (snd Q L) q.snd')))

theorem trim_poly : ComputableInPolyTime (fun p : ChoicePath.Query × CNF Nat =>
    trim p.1.1 p.1.2 p.2) I C := by
  let item := encPair Q R
  have row := filterWithInput (test := fun (p : ChoicePath.Query × Clause Nat) l => ChoicePath.live p.1 l)
    (snd Q R) (live_poly.comp ((fst item L).fst'.prod (snd item L)))
  exact mapWithInput (f := fun (p : ChoicePath.Query × CNF Nat) r => r.filter (ChoicePath.live p.1))
    (snd Q C) (row.comp ((fst I R).fst'.prod (snd I R)))

theorem run_poly : ComputableInPolyTime (fun p : ChoicePath.Query × CNF Nat =>
    run p.1.1 p.1.2 p.2) I (encOption encBool) := by
  have blocked := BinaryAffine.blocked_poly.comp (fst Q C)
  have choice := ChoiceHelly.run_poly.comp ((fst Q C).fst'.prod trim_poly)
  exact blocked.ite (const (some true)) choice

end CanonicalResidual.SemanticSupport.PinnedChoices

/-! Charge the base table once per round, each filtered choice problem, and each feedback step. -/
namespace CanonicalResidual.SemanticSupport.ChoiceLearning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth
open Unate (flip)

set_option maxHeartbeats 700000

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encPair C C
private abbrev O := encOption encBool

theorem context_poly : ComputableInPolyTime context C K :=
  BinaryAffine.setup_poly.snd'.prod ChoicePath.remaining_poly

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem useful_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => useful p.1 p.2)
    (encPair K R) encBool := by
  let q := fst K R
  let pins := (map flip_poly).comp (snd K R)
  have input := q.fst'.prod pins
  have novel := bool_not.comp (BinaryAffine.blocked_poly.comp input)
  have query := PinnedChoices.run_poly.comp (input.prod q.snd')
  exact bool_and' novel (beq query (const (some true)))

theorem fresh_poly : ComputableInPolyTime fresh C C := by
  have candidates : ComputableInPolyTime (fun f : CNF Nat =>
      (ConsequenceClosure.shortWords (BinaryAffine.boundary f) 2).dedup) C C :=
    AutarkyProfile.uniqueRows_poly.comp ((ConsequenceClosure.shortWords_poly L 2).comp BinaryAffine.boundary_poly)
  let input := encPair K C
  have scan := filterWithInput (test := fun (p : (CNF Nat × CNF Nat) × CNF Nat) r => useful p.1 r) (snd K C)
    (useful_poly.comp ((fst input R).fst'.prod (snd input R)))
  apply (scan.comp (context_poly.prod candidates)).of_enc_eq
  intro f
  unfold fresh
  rfl

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) C C := by
  let prior := fst C C
  let result := snd C C
  have same := beq result prior
  have add := listAppend' prior (fresh_poly.comp prior)
  have select : ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
      if p.2 == p.1 then p.1 ++ fresh p.1 else p.2) K C := same.ite add result
  have input : ComputableInPolyTime (fun f : CNF Nat => (f,PairLearning.advance k f)) C K :=
    id'.prod (PairLearning.advance_poly k)
  apply (select.comp input).of_enc_eq
  intro f
  unfold advance
  rfl

theorem saturate_poly (k : Nat) : ComputableInPolyTime (saturate k) C C := by
  have run := (iterate_spec SignedLearning.fuel_poly (SignedLearning.initial_poly k) (advance_poly k)
    (fun f _ g => SignedSaturation.StateBound f g ∧ g.Nodup) (SignedLearning.initial_bound k)
    (fun _ _ _ _ h => advance_bound k h)
    (size := SignedSaturation.bitBudget) SignedSaturation.bitBudget_poly
    (fun _ _ _ _ h => SignedSaturation.state_bits h.1)).1
  exact run.of_enc_eq (fun _ => rfl)

private def answer (ctx : CNF Nat × CNF Nat) : Option Bool := (PinnedChoices.run ctx.1 [] ctx.2).map (! ·)

def solve (k : Nat) (f : CNF Nat) : Option Bool := answer (context (saturate k f))

theorem solve_sound {k : Nat} {f : CNF Nat} {b : Bool} (hit : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  let g := saturate k f
  change answer (context g) = some b at hit
  cases result : PinnedChoices.run (context g).1 [] (context g).2 with
  | none => simp [answer,result] at hit
  | some raw =>
    have emptyScope : ([] : Clause Nat) ⊆ BinaryAffine.boundary g := List.nil_subset _
    have sound : raw = true ↔ ¬ g.Satisfiable := by
      simpa [CNF.Satisfiable,Clause.eval_nil] using (refute_exact emptyScope result)
    have same : b = !raw := by
      simpa [answer,result] using hit.symm
    rw [same,Bool.not_eq_true',Bool.eq_false_iff]
    exact (not_congr sound).trans (not_not.trans (saturate_sat k f))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O := by
  have layout := ((fst C C).prod (const (encOut := R) ([] : Clause Nat))).prod (snd C C)
  have run := PinnedChoices.run_poly.comp layout
  have invert := bool_not.comp (snd K encBool)
  have out := optionMapWithInput (f := fun (_ : CNF Nat × CNF Nat) b => !b) run invert
  exact (out.comp (context_poly.comp (saturate_poly k))).of_enc_eq (fun _ => rfl)

def prepareThree (k : Nat) (f : CNF Nat) : CNF Nat := if PairLearning.widthCheck f then saturate k f else [[]]

theorem prepareThree_poly (k : Nat) : ComputableInPolyTime (prepareThree k) C C :=
  (PairLearning.widthCheck_poly.ite (saturate_poly k) (const ([[]] : CNF Nat))).of_enc_eq (fun _ => rfl)

def Fixed (k : Nat) (f : CNF Nat) : Prop :=
  (∀ r ∈ f, r.length ≤ 3) ∧ f.Nodup ∧ advance k f = f

theorem prepareThree_fixed (k : Nat) (f : CNF Nat) : Fixed k (prepareThree k f) := by
  unfold prepareThree
  split
  · rename_i good
    exact ⟨saturate_width k (by decide : 2 ≤ 3) ((PairLearning.widthCheck_iff f).mp good),
      (iterate_bound k (SignedLearning.fuel f) f).2,saturate_fixed k f⟩
  · exact ⟨by simp,by simp,rfl⟩

theorem prepareThree_exact (k : Nat) (f : CNF Nat) : (prepareThree k f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (prepareThree k f).Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← PairLearning.widthCheck_iff]
  by_cases good : PairLearning.widthCheck f = true
  · simpa [prepareThree,good] using saturate_sat k f
  · simp [prepareThree,good,CNF.Satisfiable,CNF.eval_cons]

def FixedThreeSAT (k : Nat) : Set (CNF Nat) := {f | Fixed k f ∧ f.Satisfiable}

theorem fixedThreeSAT_hard (k : Nat) : NPHard C (FixedThreeSAT k) := by
  apply ThreeSAT_npHard.trans ⟨prepareThree k,prepareThree_poly k,?_⟩
  intro f
  change f ∈ ThreeSAT ↔ Fixed k (prepareThree k f) ∧ (prepareThree k f).Satisfiable
  rw [and_iff_right (prepareThree_fixed k f)]
  exact (prepareThree_exact k f).symm

theorem P_eq_NP_of_fixed_solver (k : Nat) (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C encBool)
    (correct : ∀ f, Fixed k f → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ prepareThree k)
    (native.comp (prepareThree_poly k))
    (fun f => (correct _ (prepareThree_fixed k f)).trans (prepareThree_exact k f)) enc

end CanonicalResidual.SemanticSupport.ChoiceLearning
