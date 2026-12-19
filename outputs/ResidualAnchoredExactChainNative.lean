import ResidualLinearRingSingleton
import ResidualAnchoredExactChain

namespace CanonicalResidual.LinearTwoPinMinimum.RingLift.Singleton

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences (wideRows)
open SevenBinary (firstUnit)

set_option maxHeartbeats 1400000

theorem post_unit_fixed {f : CNF Nat} (shape : TripleRows f) :
    ClauseMinimum.stage ((input f).restrictList (allPins f)) = (input f).restrictList (allPins f) := by
  rw [restrict_all]
  exact cofactor_stage_fixed shape

theorem post_unit_normalize_fixed {f : CNF Nat} (shape : TripleRows f) :
    ClauseMinimum.normalize ((input f).restrictList (allPins f)) = (input f).restrictList (allPins f) := by
  rw [ClauseMinimum.normalize_iterate,restrict_all]
  have every (k : Nat) : ClauseMinimum.stage^[k] (cofactor f) = cofactor f := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,cofactor_stage_fixed shape]
  exact every _

theorem once_declines {f : CNF Nat} (shape : TripleRows f) (nonempty : f ≠ []) :
    AnchoredChain.resolveAfterUnit (input f,pins) = none := by
  have first : firstUnit ((input f).restrictList pins) = some [(fresh f,true)] := by
    rw [restrict_two]
    rfl
  have narrowNo : ClauseMinimum.narrow (cofactor f) = false := by
    apply Bool.eq_false_iff.mpr
    intro good
    obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    have occurs : payloadRow r 0 ∈ cofactor (r::rs) :=
      List.mem_append_right _ (source_payload (by simp))
    have small := (ClauseMinimum.narrow_exact _).mp good _ occurs
    rw [payload_width_of_rows shape (source_payload (by simp : (r::rs)[0]? = some r))] at small
    omega
  change ((firstUnit ((input f).restrictList pins)).elim none
    (fun r => ClauseMinimum.resolveOnce (((input f).restrictList pins).restrictList [r.headD (0,false)]))) = none
  rw [first]
  change ClauseMinimum.resolveOnce ((input f).restrictList (allPins f)) = none
  rw [restrict_all]
  simp [ClauseMinimum.resolveOnce,cofactor_stage_fixed shape,narrowNo]

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

theorem input_poly : ComputableInPolyTime input C C := by
  let n : ComputableInPolyTime period C U :=
    unary_mul' (const 2) (unary_add' (length_list R) (const 2))
  have z : ComputableInPolyTime fresh C N :=
    binary_add' (binary_pair' (const (encOut := N) 0) (unary_to_binary.comp n)) (const 2)
  have pins : ComputableInPolyTime anchor C R :=
    cons' (const ((0,true) : Literal Nat) (encOut := L))
      (cons' (const ((1,true) : Literal Nat) (encOut := L)) (cons' (z.prod (const true)) (const [])))
  exact cons' pins lift_poly

abbrev AnchoredInput := {g : CNF Nat // ∃ f, TripleRows f ∧ g = input f}

def encInput : AnchoredInput ↪ List Bool := (Function.Embedding.subtype _).trans C

def PinnedSAT : Set AnchoredInput := {g | (g.val.restrictList pins).Satisfiable}

private def front (f : CNF Nat) : AnchoredInput :=
  ⟨input (SupportBlindReduction.reduceThreeSAT f),_,(SupportBlindReduction.reduceThreeSAT_shape f).1,rfl⟩

private theorem front_poly : ComputableInPolyTime front C encInput :=
  (input_poly.comp SupportBlindReduction.reduceThreeSAT_poly).of_enc_eq (fun _ => rfl)

private theorem front_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ front f ∈ PinnedSAT := by
  change f ∈ ThreeSAT ↔ ((input (SupportBlindReduction.reduceThreeSAT f)).restrictList pins).Satisfiable
  rw [pinned_iff]
  exact (SupportBlindReduction.reduceThreeSAT_correct f).trans
    (and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f))

private theorem input_value_poly : ComputableInPolyTime Subtype.val encInput C := by
  obtain ⟨d,e,code⟩ := (id' : ComputableInPolyTime id C C).exists_degree
  exact (code.restrict _).computableInPolyTime

theorem anchored_complete : NPComplete encInput PinnedSAT := by
  have forward : PolyTimeReducible C encInput ThreeSAT PinnedSAT :=
    ⟨front,front_poly,front_exact⟩
  have back : PolyTimeReducible encInput C PinnedSAT ThreeSAT := by
    refine ⟨fun g => g.val.restrictList pins,restrict_pins_poly.comp input_value_poly,?_⟩
    intro g
    obtain ⟨f,shape,eq⟩ := g.property
    change (g.val.restrictList pins).Satisfiable ↔
      (∀ r ∈ g.val.restrictList pins,r.length ≤ 3) ∧ (g.val.restrictList pins).Satisfiable
    rw [eq,restrict_two]
    apply (and_iff_right _).symm
    intro r hr
    rcases List.mem_cons.mp hr with rfl | used
    · simp
    · rcases List.mem_append.mp used with low | high
      · rw [binary_width low]
        decide
      · exact (payload_width_of_rows shape high).le
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans forward⟩

theorem P_eq_NP_of_pinned_solver (solve : AnchoredInput → Bool)
    (time : ComputableInPolyTime solve encInput encBool)
    (correct : ∀ g, solve g = true ↔ g ∈ PinnedSAT)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solve ∘ front) (time.comp front_poly) _ enc
  intro f
  exact (correct (front f)).trans (front_exact f).symm

end CanonicalResidual.LinearTwoPinMinimum.RingLift.Singleton

namespace CanonicalResidual.LinearTwoPinMinimum.ExactChain

open Cslib.Logic.PL Finset
open RingLift (binaryPart cofactor payload payloadRow)

abbrev hardInput (n : Nat) := RingLift.Singleton.input (source n)
abbrev frame (n : Nat) := binaryPart (source n)
abbrev wide (n : Nat) := payload (source n)

theorem hard_input_linear (n : Nat) : HornPair.LinearThree (hardInput n) :=
  RingLift.Singleton.input_linear (source_shape n)

theorem hard_input_sat (n : Nat) : (hardInput n).Satisfiable :=
  RingLift.Singleton.input_sat (source_shape n)

theorem hard_pins_unsat (n : Nat) : ¬ ((hardInput n).restrictList RingLift.pins).Satisfiable :=
  fun sat => source_unsat n ((RingLift.Singleton.pinned_iff _).mp sat)

theorem every_short_selection_open {n : Nat} {g : CNF Nat} (subset : g ⊆ wide n)
    (few : g.length < 2*n+8) : (frame n ++ g).Satisfiable :=
  RingLift.source_subset_lifts _ (source_subsets_open (RingLift.decoded_subset subset)
    (by simpa only [CNF.relabel,List.length_map,size] using few))

theorem least_joint_width (n : Nat) :
    IsLeast {k : Nat | ∃ g : CNF Nat,g ⊆ wide n ∧ g.length = k ∧ ¬ (frame n ++ g).Satisfiable}
      (2*n+8) := by
  have count : (wide n).length = 2*n+8 := by simp [RingLift.payload,source_length]
  refine ⟨⟨wide n,(fun _ h => h),count,fun h => source_unsat n ((RingLift.cofactor_sat _).mp h)⟩,?_⟩
  rintro _ ⟨g,apart,rfl,impossible⟩
  exact Nat.le_of_not_gt fun less => impossible (every_short_selection_open apart less)

theorem no_wide_row_shrinks {n : Nat} {r q : Clause Nat} (used : r ∈ wide n) (short : q.length ≤ 2) :
    ¬ SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum.Equivalent (frame n) r q :=
  RingLift.cofactor_no_binary_equivalent (source_shape n) used short

theorem hard_once_declines (n : Nat) : AnchoredChain.resolveAfterUnit (hardInput n,RingLift.pins) = none :=
  RingLift.Singleton.once_declines (source_shape n) (by
    intro empty
    have count := source_length n
    rw [empty,List.length_nil] at count
    omega)

end CanonicalResidual.LinearTwoPinMinimum.ExactChain
