import ResidualSemanticSupportPairLearning
import ResidualSemanticSupportBinaryQuotientNative
import ResidualPhaseBinaryAffineNative

/-! Compute one feasibility table per round and reuse it for every clause-pair test. -/
namespace CanonicalResidual.SemanticSupport.PairLearning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.BinaryAffine (blocked_poly boundary_poly setup_poly)
open ProjectionWidth.Unate (flip)

set_option maxHeartbeats 700000

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev TableTarget := encPair C R
private abbrev WithRight := encPair TableTarget R
private abbrev PairArgs := encPair WithRight R
private abbrev Context := encPair C C
private abbrev Query := encPair Context R

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem pairTest_poly : ComputableInPolyTime
    (fun x : ((CNF Nat × Clause Nat) × Clause Nat) × Clause Nat => pairTest x.1.1.1 x.2 x.1.2 x.1.1.2)
    PairArgs encBool := by
  let picked := encPair WithRight L
  let entry := fst picked L
  let query := entry.fst'.fst'
  let negated := (map flip_poly).comp query.snd'
  let pins := cons' entry.snd' (cons' (snd picked L) negated)
  have test := blocked_poly.comp (query.fst'.prod pins)
  have inner : ComputableInPolyTime (fun x : ((CNF Nat × Clause Nat) × Clause Nat) × Literal Nat =>
      x.1.2.all (fun m => ProjectionWidth.BinaryAffine.blocked x.1.1.1 (x.2 :: m :: x.1.1.2.map flip)))
      picked encBool := allWithInput
        (test := fun (x : ((CNF Nat × Clause Nat) × Clause Nat) × Literal Nat) m =>
          ProjectionWidth.BinaryAffine.blocked x.1.1.1 (x.2 :: m :: x.1.1.2.map flip))
        (fst WithRight L).snd' test
  have address := (fst PairArgs L).fst'.prod (snd PairArgs L)
  exact allWithInput (test := fun (x : ((CNF Nat × Clause Nat) × Clause Nat) × Clause Nat) l =>
    x.1.2.all fun m => ProjectionWidth.BinaryAffine.blocked x.1.1.1 (l :: m :: x.1.1.2.map flip))
    (snd WithRight R) (inner.comp address)

private theorem useful_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => useful p.1 p.2)
    Query encBool := by
  let context := fst Context R
  let target := snd Context R
  let withFirst := encPair Query R
  let entry := fst withFirst R
  let original := entry.fst'
  let table := original.fst'.snd'
  let wanted := original.snd'
  let address := ((table.prod wanted).prod (snd withFirst R)).prod entry.snd'
  have viaPair : ComputableInPolyTime (fun p : ((CNF Nat × CNF Nat) × Clause Nat) × Clause Nat =>
      p.1.1.1.any fun q => pairTest p.1.1.2 p.2 q p.1.2) withFirst encBool :=
    anyWithInput (test := fun (p : ((CNF Nat × CNF Nat) × Clause Nat) × Clause Nat) q =>
      pairTest p.1.1.2 p.2 q p.1.2) (fst Query R).fst'.fst' (pairTest_poly.comp address)
  have somePair := anyWithInput (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) left =>
    p.1.1.any fun q => pairTest p.1.2 left q p.2) context.fst' viaPair
  have novel := bool_not.comp (blocked_poly.comp (context.snd'.prod ((map flip_poly).comp target)))
  exact bool_and' novel somePair

theorem fresh_poly : ComputableInPolyTime fresh C C := by
  have candidates : ComputableInPolyTime (fun f : CNF Nat =>
      (ConsequenceClosure.shortWords (ProjectionWidth.BinaryAffine.boundary f) 2).dedup) C C :=
    AutarkyProfile.uniqueRows_poly.comp ((ConsequenceClosure.shortWords_poly L 2).comp boundary_poly)
  let input := encPair Context C
  have scan := filterWithInput (test := fun (p : (CNF Nat × CNF Nat) × CNF Nat) r => useful p.1 r) (snd Context C)
    (useful_poly.comp ((fst input R).fst'.prod (snd input R)))
  apply (scan.comp (setup_poly.prod candidates)).of_enc_eq
  intro f
  unfold fresh
  rfl

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) C C := by
  let prior := fst C C
  let result := snd C C
  have test := beq result prior
  have keep := listAppend' prior (fresh_poly.comp prior)
  have select : ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
      if p.2 == p.1 then p.1 ++ fresh p.1 else p.2) (encPair C C) C := test.ite keep result
  have package : ComputableInPolyTime (fun f : CNF Nat => (f,BinaryQuotient.advance k f)) C (encPair C C) :=
    id'.prod (BinaryQuotient.advance_poly k)
  apply (select.comp package).of_enc_eq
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

private def finish (f : CNF Nat) : Option Bool :=
  if (SignedSaturation.wideRows f).length ≤ 2 then some (TwoSAT.solve (ProjectionWidth.BinaryAffine.binaryCore f))
  else none

def solve (k : Nat) (f : CNF Nat) : Option Bool := finish (saturate k f)

theorem solve_sound {k : Nat} {f : CNF Nat} {b : Bool} (result : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  let g := saturate k f
  change finish g = some b at result
  unfold finish at result
  split at result
  next few =>
    have noNew := ((fixed_characterization k g).mp (saturate_fixed k f)).2
    have sat := sat_of_at_most_two_wide noNew few
    rw [← Option.some.inj result,TwoSAT.solve_eq_true_iff,
      and_iff_right (ProjectionWidth.BinaryAffine.binaryCore_width g)]
    exact sat.trans (saturate_sat k f)
  next => simp at result

theorem solve_returns_at_most_two {k : Nat} {f : CNF Nat}
    (few : (SignedSaturation.wideRows (saturate k f)).length ≤ 2) : (solve k f).isSome = true := by
  simp [solve,finish,few]

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C (encOption encBool) := by
  have wide : ComputableInPolyTime SignedSaturation.wideRows C C := by
    change ComputableInPolyTime (List.filter (fun r : Clause Nat => decide (2 < r.length))) (encList R) (encList R)
    exact filter (unary_lt' (const 2) (length_list L))
  have guard := unary_le' ((length_list R).comp wide) (const 2)
  have answer := (optionSome encBool).comp
    (TwoSAT.computableInPolyTime_solve.comp ProjectionWidth.BinaryAffine.binaryCore_poly)
  have finishPoly : ComputableInPolyTime finish C (encOption encBool) := by
    apply (guard.ite answer (const none)).of_enc_eq
    intro f
    simp only [finish,decide_eq_true_eq,Function.comp_apply]
  exact finishPoly.comp (saturate_poly k)

def widthCheck (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def prepareThree (k : Nat) (f : CNF Nat) : CNF Nat := if widthCheck f then saturate k f else [[]]

theorem widthCheck_poly : ComputableInPolyTime widthCheck C encBool :=
  allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))

theorem prepareThree_poly (k : Nat) : ComputableInPolyTime (prepareThree k) C C := by
  exact (widthCheck_poly.ite (saturate_poly k) (const ([[]] : CNF Nat))).of_enc_eq (fun _ => rfl)

def Fixed (k : Nat) (f : CNF Nat) : Prop :=
  (∀ r ∈ f, r.length ≤ 3) ∧ f.Nodup ∧ advance k f = f

theorem prepareThree_fixed (k : Nat) (f : CNF Nat) : Fixed k (prepareThree k f) := by
  unfold prepareThree
  split
  · rename_i good
    exact ⟨saturate_width k (by decide : 2 ≤ 3) ((widthCheck_iff f).mp good),
      (iterate_bound k (SignedLearning.fuel f) f).2,saturate_fixed k f⟩
  · exact ⟨by simp,by simp,rfl⟩

theorem prepareThree_exact (k : Nat) (f : CNF Nat) : (prepareThree k f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (prepareThree k f).Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases good : widthCheck f = true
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

end CanonicalResidual.SemanticSupport.PairLearning
