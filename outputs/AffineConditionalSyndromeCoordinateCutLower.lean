import AffineConditionalSyndromeCoordinateComponents
import AffineConditionalSyndromeTagged

namespace BooleanWitnessAlgebra.Conditional.Syndrome.CoordinateComponents

open Cslib Cslib.BitString

set_option maxHeartbeats 2500000

/-- The prefix table calculated with the full unprocessed suffix available to each span test. -/
def prefixTable (target : Bits) (states : Options) (suffix : Blocks) : Blocks → Options
  | [] => states
  | block :: rest => prefixTable target (advance target states block (rest ++ suffix)) suffix rest

theorem successful_prefix_bound {cap : Nat} {target : Bits} {states : Options} {first suffix : Blocks}
    {bit : Bool} (nonempty : first ≠ []) (hit : runFrom cap target states (first ++ suffix) = some bit) :
    (prefixTable target states suffix first).length ≤ cap := by
  induction first generalizing states with
  | nil => exact (nonempty rfl).elim
  | cons b rest ih =>
    cases next : limit cap target states b (rest ++ suffix) with
    | none => simp [runFrom,next] at hit
    | some kept =>
      obtain ⟨computed,size⟩ := limit_some next
      have further : runFrom cap target kept (rest ++ suffix) = some bit := by
        change (limit cap target states b (rest ++ suffix)).bind
          (fun ws => runFrom cap target ws (rest ++ suffix)) = some bit at hit
        simpa only [next,Option.bind_some] using hit
      change (prefixTable target (advance target states b (rest ++ suffix)) suffix rest).length ≤ cap
      rw [← computed]
      cases rest with
      | nil => exact size
      | cons d ds => exact ih (by simp) further

private theorem word_double {m : Nat} (w : Word m) : w + w = 0 := by
  funext i
  change w i + w i = (0 : Bool)
  cases w i <;> rfl

theorem prefix_survives {target w : Bits} {initial : Options} {first suffix : Blocks}
    {x y : Word target.length} (used : w ∈ initial) (width : w.length = target.length)
    (picked : x ∈ choices target.length first) (tail : y ∈ choices target.length suffix)
    (solution : (ofList target.length w + x) + y = ofList target.length target) :
    List.ofFn (ofList target.length w + x) ∈ prefixTable target initial suffix first := by
  induction first generalizing initial w x with
  | nil =>
    have zero : x = 0 := picked
    simpa only [prefixTable,zero,add_zero,ofFn_ofList width] using used
  | cons block rest ih =>
    obtain ⟨a,ha,p,hp,rfl⟩ := picked
    let next := listXor target.length [w,a]
    have exactNext : ofList target.length next = ofList target.length w + ofList target.length a :=
      ofList_listXor_pair ..
    have final : (ofList target.length next + p) + y = ofList target.length target := by
      simpa only [exactNext,add_assoc] using solution
    have continuation : p+y ∈ choices target.length (rest ++ suffix) :=
      (Occurrence.choices_append ..).mpr ⟨p,hp,y,tail,rfl⟩
    have check : ofList target.length next + ofList target.length target = p+y := by
      calc
        _ = (ofList target.length next + ofList target.length next) + (p+y) := by
          rw [← final]
          abel
        _ = _ := by rw [word_double,zero_add]
    have member : next ∈ advance target initial block (rest ++ suffix) := by
      apply advance_spec.mpr
      refine ⟨⟨a,ha,w,used,rfl⟩,?_⟩
      rw [check]
      exact choices_span continuation
    simpa only [prefixTable,exactNext,add_assoc] using
      ih member (length_listXor ..) hp final

/-- A cut with many distinct prefix sums that occur in complete solutions forces an explicit table
to retain all those sums, even when the suffix span check runs before the capacity test. -/
theorem cut_solution_lower {cap : Nat} {target : Bits} {first suffix : Blocks}
    (nonempty : first ≠ []) {K : Type} [Fintype K] (code : K → Word target.length)
    (unique : Function.Injective code)
    (picked : ∀ k, code k ∈ choices target.length first)
    (extension : ∀ k, ∃ y ∈ choices target.length suffix,code k + y = ofList target.length target)
    {bit : Bool} (hit : run cap target (first ++ suffix) = some bit) :
    Fintype.card K ≤ cap := by
  classical
  let states := prefixTable target [zeroWord target] suffix first
  have seen (k : K) : List.ofFn (code k) ∈ states := by
    obtain ⟨y,hy,solved⟩ := extension k
    simpa only [read_zero,zero_add] using
      prefix_survives (List.mem_singleton.mpr rfl : zeroWord target ∈ [zeroWord target])
        (by simp [zeroWord]) (picked k) hy (by simpa only [read_zero,zero_add] using solved)
  let points (k : K) : ↥states.toFinset := ⟨List.ofFn (code k),List.mem_toFinset.mpr (seen k)⟩
  have inj : Function.Injective points := by
    intro a b eq
    exact unique (List.ofFn_injective (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective points inj
  rw [Fintype.card_coe] at bound
  exact bound.trans ((List.toFinset_card_le _).trans (successful_prefix_bound nonempty hit))

end BooleanWitnessAlgebra.Conditional.Syndrome.CoordinateComponents

