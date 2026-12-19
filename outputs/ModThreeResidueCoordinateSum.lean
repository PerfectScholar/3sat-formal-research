import ModThreeResidueDenseExact
import ModThreePairMasksContract
import ResidualScopeGuardStarTriangleFreePacketMasks

/-! The Gaussian coordinates preserve the all-ones direction of the positive
exact-one board. Boolean pins and signed aliases have an exact defect in
that direction. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.CoordinateSum

open Cslib.Logic.PL
open Signatures (advance emitted normal normal_length prepare prepare_exact signature_exact trace trace_length)
open CoordinateMasks (active coordinates)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods
open Counting.Differences (basis basis_width basis_value)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxHeartbeats 1700000
set_option maxRecDepth 21000

private theorem dot_ones (cs : List F) :
    dot cs (List.replicate cs.length 1) = cs.sum := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ,dot,ih]

private theorem dot_zeros (cs : List F) :
    dot cs (List.replicate cs.length 0) = 0 := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ,dot,ih]

private theorem sum_head_tail (r : Row) :
    lead r + r.coeffs.tail.sum = r.coeffs.sum := by
  cases h : r.coeffs <;> simp [lead,h]

private theorem sum_zip_combine {xs ys : List F} (same : xs.length = ys.length) (c d : F) :
    ((xs.zip ys).map (combine c d)).sum = c * xs.sum - d * ys.sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at same
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,combine,ih same]
      ring

private theorem zero_tail {r : Row} (zero : r.coeffs.sum = 0) :
    r.coeffs.tail.sum = -lead r := by
  have h := sum_head_tail r
  rw [zero] at h
  linear_combination h

theorem step_zero_sum {n : Nat} {sys : System} (width : Width (n+1) sys)
    (zero : ∀ r ∈ sys,r.coeffs.sum = 0) :
    ∀ r ∈ step sys,r.coeffs.sum = 0 := by
  cases pick : pivotOf sys with
  | none =>
    intro r hr
    have pick' := pick
    unfold pivotOf at pick'
    simp only [step,pick'] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have noHead : lead e = 0 := by
      simpa using List.find?_eq_none.mp pick' e he
    simpa [drop,noHead] using zero_tail (zero e he)
  | some p =>
    intro r hr
    have pick' := pick
    unfold pivotOf at pick'
    simp only [step,pick'] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have hp : p ∈ sys := List.mem_of_find?_eq_some pick
    have same : e.coeffs.tail.length = p.coeffs.tail.length := by
      simp [List.length_tail,width e he,width p hp]
    simp only [clear,sum_zip_combine same,zero_tail (zero e he),zero_tail (zero p hp)]
    ring

private theorem advance_length {n : Nat} {sys : System} {e : Row}
    (width : Width (n+1) sys) (len : e.coeffs.length = n+1) :
    (advance (pivotOf sys) e).coeffs.length = n := by
  cases pick : pivotOf sys with
  | none => simp [advance,drop,List.length_tail,len]
  | some p =>
    have hp : p ∈ sys := List.mem_of_find?_eq_some pick
    simp [advance,substitute,List.length_zip,List.length_tail,len,width p hp]

private theorem advance_sum {n : Nat} {sys : System} {e : Row}
    (width : Width (n+1) sys) (len : e.coeffs.length = n+1)
    (zero : ∀ r ∈ sys,r.coeffs.sum = 0) :
    emitted (pivotOf sys) e + (advance (pivotOf sys) e).coeffs.sum = e.coeffs.sum := by
  cases pick : pivotOf sys with
  | none => simpa [emitted,advance,drop] using sum_head_tail e
  | some p =>
    have hp : p ∈ sys := List.mem_of_find?_eq_some pick
    have same : e.coeffs.tail.length = p.coeffs.tail.length := by
      simp [List.length_tail,len,width p hp]
    have cancel : (lead e / lead p) * lead p = lead e := div_mul_cancel₀ _ (pivot_lead pick)
    simp only [emitted,advance,Option.elim_some,substitute,zero_add,sum_zip_combine same,
      one_mul,zero_tail (zero p hp),mul_neg,sub_neg_eq_add,cancel]
    rw [add_comm]
    exact sum_head_tail e

theorem normal_sum {n : Nat} {sys : System} {e : Row}
    (width : Width n sys) (len : e.coeffs.length = n)
    (zero : ∀ r ∈ sys,r.coeffs.sum = 0) :
    (normal (trace n sys) e).coeffs.sum = e.coeffs.sum := by
  induction n generalizing sys e with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero len
    simp [trace,normal,empty]
  | succ n ih =>
    simp only [trace,normal,List.sum_cons]
    rw [ih (width_step width) (advance_length width len) (step_zero_sum width zero)]
    exact advance_sum width len zero

private theorem counts_width (ts : List Barrier.Triple) :
    Width (Counting.compile ts).width (Counting.compile ts).rows := by
  intro r hr
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
  simp [Counting.compile]

theorem counts_sum (ts : List Barrier.Triple) :
    ∀ r ∈ (Counting.compile ts).rows,r.coeffs.sum = 0 := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have equation := Counting.dot_row ts ht (fun _ => 1)
  have oneMap : (Counting.columns ts).map (fun _ => (1 : F)) =
      List.replicate (((Counting.columns ts).map (Counting.coefficient t)).length) 1 := by
    simp
  rw [oneMap,dot_ones] at equation
  exact equation.trans (show (1 + 1 + 1 : F) = 0 by decide +kernel)

private theorem basis_sum {n i : Nat} (fits : i < n) : (basis n i).coeffs.sum = 1 := by
  have fits' : i < (List.replicate n (1 : F)).length := by simpa using fits
  have eval := basis_value (List.replicate n (1 : F)) i fits'
  simp only [List.length_replicate,List.getElem_replicate] at eval
  have seq : List.replicate n (1 : F) = List.replicate (basis n i).coeffs.length 1 := by
    rw [basis_width]
  change dot (basis n i).coeffs (List.replicate n 1) - 0 = 1 at eval
  rw [seq,dot_ones,sub_zero] at eval
  exact eval

theorem board_coordinate_sum (f : CNF Nat) {r : Row}
    (used : r ∈ coordinates (Packet.board f).width
      (trace (Packet.board f).width (Packet.board f).rows)) :
    r.coeffs.sum = 1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  have width : Width (Packet.board f).width (Packet.board f).rows :=
    counts_width (Packet.triples f)
  rw [signature_exact,normal_sum width (basis_width _ _) (counts_sum (Packet.triples f))]
  exact basis_sum (List.mem_range.mp hi)

theorem prepared_board_coordinate_sum {f : CNF Nat} {ps : Signatures.Trace}
    (ready : prepare (Packet.board f) = some ps)
    {r : Row} (used : r ∈ coordinates (Packet.board f).width ps) :
    r.coeffs.sum = 1 := by
  have width : Width (Packet.board f).width (Packet.board f).rows :=
    counts_width (Packet.triples f)
  rw [prepare_exact _ width] at ready
  split at ready
  · exact board_coordinate_sum f ((Option.some.inj ready).symm ▸ used)
  · contradiction

private theorem sum_set (xs : List F) {j : Nat} (fit : j < xs.length) (c : F) :
    (xs.set j c).sum = xs.sum - xs.getD j 0 + c := by
  induction xs generalizing j with
  | nil => simp at fit
  | cons x xs ih =>
    cases j with
    | zero => simp [add_comm]
    | succ j =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at fit
      simp only [List.set_cons_succ,List.sum_cons,List.getD_cons_succ,ih fit]
      ring

theorem atom_sum {q : ResidueReadouts.Input} {j : Nat} (fit : j < DenseCode.count q)
    {p : ResiduePairs.Entry} (scope : p.1 < q.1.length) :
    (DenseCode.atom q j p).coeffs.sum = 0 := by
  have eq := DenseCode.dot_word scope (fun _ => true)
  have oneSeed : seed (DenseCode.width q) (fun _ => true) =
      List.replicate (DenseCode.word q p.1).length 1 := by
    simp [seed,Function.comp_def,bit,DenseCode.word_width]
  rw [oneSeed,dot_ones] at eq
  have bound : j < (DenseCode.word q p.1).length := by
    rw [DenseCode.word_width]
    exact DenseCode.pivot_in_width fit
  change ((DenseCode.word q p.1).set j 1).sum = 0
  rw [sum_set _ bound,DenseCode.word_pivot_zero fit,eq,sub_zero]
  decide +kernel

private theorem filter_nonzero_sum (xs : List F) : (xs.filter (· != 0)).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = 0 <;> simp [h,ih]

theorem board_dense_support_incompatible (f : CNF Nat) {r : Row}
    (used : r ∈ coordinates (Packet.board f).width
      (trace (Packet.board f).width (Packet.board f).rows))
    {q : ResidueReadouts.Input} (good : DenseCode.Supported q) {s : Row}
    (target : s ∈ DenseCode.dense q) :
    ¬ (r.coeffs.filter (· != 0)).Perm (s.coeffs.filter (· != 0)) := by
  obtain ⟨j,fit,h⟩ := DenseCode.dense_member.mp target
  have scope := good.2 _ (DenseCode.job_mem fit)
  have empty : s.coeffs.sum = 0 := by
    rcases h with rfl | rfl
    · exact atom_sum fit scope.1
    · exact atom_sum fit scope.2.1
  intro perm
  have sum := perm.sum_eq
  rw [filter_nonzero_sum,filter_nonzero_sum,board_coordinate_sum f used,empty] at sum
  exact (by decide +kernel : (1 : F) ≠ 0) sum

private theorem seed_constant (n : Nat) (b : Bool) :
    seed n (fun _ => b) = List.replicate n (bit b) := by
  simp [seed,Function.comp_def]

private theorem sum_values {r : Row} {n : Nat} (width : r.coeffs.length = n) :
    r.coeffs.sum = value r (seed n (fun _ => true)) - value r (seed n (fun _ => false)) := by
  rw [← width,seed_constant,seed_constant]
  change _ = dot r.coeffs (List.replicate r.coeffs.length 1) - r.rhs -
    (dot r.coeffs (List.replicate r.coeffs.length 0) - r.rhs)
  rw [dot_ones,dot_zeros]
  ring

private theorem seed_value {r : Row} {n : Nat} (width : r.coeffs.length = n) (a : Nat → Bool) :
    value r (seed n a) = ((active r.coeffs 0).map (fun p => p.1 * bit (a p.2))).sum - r.rhs := by
  rw [CoordinateMasks.value_active]
  congr 1
  refine congrArg List.sum (List.map_congr_left ?_)
  intro p hp
  rw [bit_at a (active_lt width hp)]

/-- Change in the reading's slope when every surviving Boolean coordinate is
flipped together, relative to the original slope of one. -/
def correction (d : Backbone.Datum) : F :=
  if d.1.isSome then -1 else if d.2.2 then 0 else 1

private theorem reading_correction (d : Backbone.Datum) :
    bit (d.1.getD (d.2.eval (fun _ => true))) -
      bit (d.1.getD (d.2.eval (fun _ => false))) - 1 = correction d := by
  rcases d with ⟨pin,i,sgn⟩
  cases pin with
  | none =>
    cases sgn <;> simp [correction,Literal.eval,bit]
    decide +kernel
  | some pin => cases pin <;> cases sgn <;> simp [correction,bit]

private theorem sum_map_difference {α : Type} (xs : List α) (f g : α → F) :
    (xs.map (fun x => f x - g x)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem collapse_sum {r : Row} {n : Nat} (width : r.coeffs.length = n)
    (o : GuardImplicationTable.Oracle) :
    let t := Backbone.entries (o,List.range n)
    (Contract.collapse n t r).coeffs.sum = r.coeffs.sum +
      ((active r.coeffs 0).map (fun p => p.1 * correction (Backbone.lookup (t,p.2)))).sum := by
  dsimp only
  let t := Backbone.entries (o,List.range n)
  have fitted : (Contract.collapse n t r).coeffs.length = n := by simp [Contract.collapse]
  have high : value (Contract.collapse n t r) (seed n (fun _ => true)) =
      value r (seed n (Backbone.restore t (fun _ => true))) :=
    Contract.collapse_value o _ width
  have low : value (Contract.collapse n t r) (seed n (fun _ => false)) =
      value r (seed n (Backbone.restore t (fun _ => false))) :=
    Contract.collapse_value o _ width
  have split :
      ((active r.coeffs 0).map (fun p => p.1 * correction (Backbone.lookup (t,p.2)))).sum =
        ((active r.coeffs 0).map (fun p => p.1 * bit (Backbone.restore t (fun _ => true) p.2))).sum -
        ((active r.coeffs 0).map (fun p => p.1 * bit (Backbone.restore t (fun _ => false) p.2))).sum -
        ((active r.coeffs 0).map (fun p => p.1 * bit true)).sum := by
    rw [← sum_map_difference,← sum_map_difference]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro p _
    rw [← reading_correction]
    simp only [Backbone.restore]
    change p.1 * (_ - _ - 1) = _ - _ - p.1 * 1
    ring
  have allOff : ((active r.coeffs 0).map (fun p => p.1 * bit false)).sum = 0 := by
    simp [bit]
  change (Contract.collapse n t r).coeffs.sum = _
  rw [sum_values fitted,high,low,sum_values width,split]
  simp only [seed_value width,allOff]
  ring

theorem zero_sum_requires_signed_change {r : Row} {n : Nat} (width : r.coeffs.length = n)
    (o : GuardImplicationTable.Oracle) (original : r.coeffs.sum = 1)
    (result : (Contract.collapse n (Backbone.entries (o,List.range n)) r).coeffs.sum = 0) :
    ∃ p ∈ active r.coeffs 0,
      let d := Backbone.lookup (Backbone.entries (o,List.range n),p.2)
      d.1.isSome = true ∨ d.2.2 = false := by
  by_contra missing
  push Not at missing
  have termZero : ∀ p ∈ active r.coeffs 0,
      p.1 * correction (Backbone.lookup (Backbone.entries (o,List.range n),p.2)) = 0 := by
    intro p hp
    specialize missing p hp
    have noPin : (Backbone.lookup (Backbone.entries (o,List.range n),p.2)).1.isSome = false := by
      cases h : (Backbone.lookup (Backbone.entries (o,List.range n),p.2)).1.isSome <;> simp_all
    have sign : (Backbone.lookup (Backbone.entries (o,List.range n),p.2)).2.2 = true := by
      cases h : (Backbone.lookup (Backbone.entries (o,List.range n),p.2)).2.2 <;> simp_all
    simp [correction,noPin,sign]
  have allZero : ((active r.coeffs 0).map (fun p =>
      p.1 * correction (Backbone.lookup (Backbone.entries (o,List.range n),p.2)))).sum = 0 :=
    List.sum_eq_zero fun z hz => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      exact termZero p hp
  have exactSum := collapse_sum width o
  dsimp only at exactSum
  rw [result,original,allZero,add_zero] at exactSum
  exact (by decide +kernel : (0 : F) ≠ 1) exactSum

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.CoordinateSum
