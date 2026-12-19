import ResidualConditionalHornGroupedAffineQuotientRecursionShared
import ResidualAffineBoundarySyndrome
import ResidualConditionalHornGroupedAffineQuotientRecursionBounds

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts parts_cover parts_apart Apart)
open SemanticSupport.SignedSaturation (wideRows)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

abbrev Parts := List Rows

theorem part_row {f g : Rows} (piece : g ∈ parts f) {r : Row} (used : r ∈ g) : r ∈ f :=
  (parts_cover f).mem_iff.mp (List.mem_flatten.mpr ⟨g,piece,used⟩)

theorem part_width {f g : Rows} (width : WidthThree f) (piece : g ∈ parts f) : WidthThree g :=
  fun _ used => width _ (part_row piece used)

theorem part_names {f g : Rows} (piece : g ∈ parts f) : g.vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,row,b,lit⟩ := CNF.mem_vars.mp used
  exact CNF.mem_vars.mpr ⟨r,part_row piece row,b,lit⟩

private theorem sat_flatten_of_apart {bs : Parts} (apart : Apart bs)
    (localModels : ∀ g ∈ bs,g.Satisfiable) : CNF.Satisfiable bs.flatten := by
  classical
  induction bs with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons g gs ih =>
    obtain ⟨left,headModel⟩ := localModels g List.mem_cons_self
    have sep := List.pairwise_cons.mp apart
    obtain ⟨right,tailModel⟩ := ih sep.2 (fun q h => localModels q (List.mem_cons_of_mem _ h))
    let joined (v : Nat) := if v ∈ g.vars then left v else right v
    refine ⟨joined,?_⟩
    rw [List.flatten_cons,CNF.eval_append,Bool.and_eq_true]
    refine ⟨(CNF.eval_congr (fun _ used => ite_eq_left used)).trans headModel,?_⟩
    apply (CNF.eval_congr (τ := right) (fun v hv => ?_)).trans tailModel
    obtain ⟨r,listed,bit,used⟩ := CNF.mem_vars.mp hv
    obtain ⟨q,onTail,inQ⟩ := List.mem_flatten.mp listed
    have outside : v ∉ g.vars := fun inside =>
      (List.disjoint_left.mp (sep.1 q onTail)) inside (CNF.mem_vars.mpr ⟨r,inQ,bit,used⟩)
    exact ite_eq_right outside

theorem parts_sat (f : Rows) : f.Satisfiable ↔ ∀ g ∈ parts f,g.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩ g used
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r
      (part_row used hr))⟩
  · intro models
    obtain ⟨a,model⟩ := sat_flatten_of_apart (parts_apart f) models
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r
      ((parts_cover f).mem_iff.mpr hr))⟩

private theorem lengths_flatten (bs : Parts) :
    bs.flatten.length = (bs.map List.length).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.flatten_cons,List.length_append,List.map_cons,List.sum_cons,ih]

theorem parts_rows_sum (f : Rows) :
    ((parts f).map List.length).sum = f.length :=
  (lengths_flatten _).symm.trans (parts_cover f).length_eq

private theorem rank_flatten (bs : Parts) :
    rank bs.flatten = (bs.map rank).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have append : rank (b ++ bs.flatten) = rank b + rank bs.flatten := by
      unfold rank wideRows
      rw [List.filter_append,List.length_append]
    exact append.trans (congrArg (rank b + ·) ih)

theorem parts_rank_sum (f : Rows) : ((parts f).map rank).sum = rank f := by
  rw [← rank_flatten]
  exact ((parts_cover f).filter _).length_eq

theorem part_rank_le {f g : Rows} (seen : g ∈ parts f) : rank g ≤ rank f := by
  rw [← parts_rank_sum f]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) (rank g) (List.mem_map_of_mem seen)

def collect (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some false) then some false
  else if answers.all (fun b => b == some true) then some true else none

private theorem collect_exact {ps : Parts} {visit : Rows → Option Bool}
    (correct : ∀ p ∈ ps, ∀ b, visit p = some b → (b = true ↔ p.Satisfiable))
    {b : Bool} (answer : collect (ps.map visit) = some b) :
    b = true ↔ ∀ p ∈ ps,p.Satisfiable := by
  unfold collect at answer
  split at answer
  next failure =>
    obtain rfl := (Option.some.inj answer).symm
    refine iff_of_false Bool.false_ne_true ?_
    intro yes
    obtain ⟨p,seen,refuted⟩ := List.mem_map.mp (List.contains_iff_mem.mp failure)
    exact Bool.false_ne_true ((correct p seen false refuted).mpr (yes p seen))
  next =>
    split at answer
    next allYes =>
      obtain rfl := (Option.some.inj answer).symm
      refine ⟨fun _ p seen => ?_,fun _ => rfl⟩
      exact (correct p seen true (beq_iff_eq.mp (List.all_eq_true.mp allYes _ (List.mem_map_of_mem seen)))).mp rfl
    · contradiction

private theorem collect_total {ps : Parts} {visit : Rows → Option Bool}
    (ready : ∀ p ∈ ps,(visit p).isSome = true) : (collect (ps.map visit)).isSome = true := by
  unfold collect
  split
  · rfl
  next noFailure =>
    have allYes : (ps.map visit).all (fun b => b == some true) = true := by
      apply List.all_eq_true.mpr
      intro r used
      obtain ⟨p,seen,rfl⟩ := List.mem_map.mp used
      have yes := ready p seen
      cases hit : visit p with
      | none => simp [hit] at yes
      | some b =>
        cases b
        · exact (noFailure (List.contains_iff_mem.mpr
            (List.mem_map.mpr ⟨p,seen,hit⟩))).elim
        · rfl
    rw [ite_eq_left allYes]
    rfl

def splitStage (ask : Rows → Option Bool) (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then
    collect ((parts f).map (Shared.attemptWith ask))
  else none

private theorem splitStage_width {ask : Rows → Option Bool} {f : Rows} {b : Bool}
    (hit : splitStage ask f = some b) : WidthThree f := by
  unfold splitStage at hit
  split at hit
  next valid => exact fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
  · contradiction

theorem splitStage_sound {ask : Rows → Option Bool} (safe : Sound ask) : Sound (splitStage ask) := by
  intro f b hit
  have width := splitStage_width hit
  have valid : f.all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr))
  rw [splitStage,ite_eq_left valid] at hit
  refine (collect_exact (ps := parts f) (visit := Shared.attemptWith ask) ?_ hit).trans (parts_sat f).symm
  intro g chosen answer outcome
  rw [Shared.attempt_eq] at outcome
  exact (HeadCover.attemptWith_exact safe outcome).trans (and_iff_right (part_width width chosen))

theorem splitStage_exact {ask : Rows → Option Bool} (safe : Sound ask) {f : Rows} {b : Bool}
    (hit : splitStage ask f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (splitStage_sound safe hit).trans (and_iff_right (splitStage_width hit)).symm

def run : Nat → Rows → Option Bool
  | 0 => splitStage (fun _ => none)
  | n+1 => splitStage (run n)

attribute [local irreducible] splitStage in
theorem run_sound (n : Nat) : Sound (run n) := by
  induction n with
  | zero =>
    change Sound (splitStage (fun _ => none))
    exact splitStage_sound (fun {_ _} hit => by contradiction)
  | succ n ih =>
    change Sound (splitStage (run n))
    exact splitStage_sound ih

theorem run_exact {n : Nat} {f : Rows} {b : Bool} (hit : run n f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases n with
  | zero => exact splitStage_exact (fun {_ _} no => by contradiction) hit
  | succ n => exact splitStage_exact (run_sound n) hit

private theorem inspect_total_from_child {ask : Rows → Option Bool} {f : Rows} {h : Row}
    (ready : (ask (rewritten f h)).isSome = true) :
    (inspectWith ask (AffineCertificate.extract f) (branchRows f h)).isSome = true := by
  let p := summary (AffineCertificate.extract f) (branchRows f h)
  have childReady : (ask p.2).isSome = true := by
    unfold rewritten at ready
    exact ready
  change ((inspectBoard p).orElse (fun _ => ask p.2)).isSome = true
  cases inspectBoard p
  · exact childReady
  · rfl

/-- Deciding all selected rewritten children is sufficient for the split stage to return an answer. -/
theorem splitStage_total_of_children {ask : Rows → Option Bool} {f : Rows}
    (width : WidthThree f)
    (ready : ∀ g ∈ parts f, ∀ h ∈ selected g, (ask (rewritten g h)).isSome = true) :
    (splitStage ask f).isSome = true := by
  rw [splitStage,ite_eq_left (List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr)))]
  apply collect_total
  intro g chosen
  rw [Shared.attempt_eq]
  apply HeadCover.attemptWith_total (part_width width chosen)
  intro _ h selectedHere
  exact inspect_total_from_child (ready g chosen h selectedHere)

theorem run_total_by_parts {n : Nat} {f : Rows} (width : WidthThree f)
    (bound : ∀ g ∈ parts f, rank g ≤ n) : (run n f).isSome = true := by
  induction n generalizing f with
  | zero =>
    change (splitStage (fun _ => none) f).isSome = true
    rw [splitStage,ite_eq_left (List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr)))]
    apply collect_total
    intro g chosen
    have empty : selected g = [] := List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero ((child_count (part_width width chosen)).trans (bound g chosen)))
    rw [Shared.attempt_eq]
    apply HeadCover.attemptWith_total (part_width width chosen)
    intro _ h selectedHere
    rw [empty] at selectedHere
    contradiction
  | succ n ih =>
    change (splitStage (run n) f).isSome = true
    rw [splitStage,ite_eq_left (List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr)))]
    apply collect_total
    intro g chosen
    have localWidth := part_width width chosen
    rw [Shared.attempt_eq]
    apply HeadCover.attemptWith_total localWidth
    intro _ h selectedHere
    apply inspect_total_from_child
    have descend := Nat.le_of_lt_succ ((child_rank_lt localWidth selectedHere).trans_le (bound g chosen))
    exact ih (child_width localWidth h) (fun _ piece => (part_rank_le piece).trans descend)

theorem run_total {n : Nat} {f : Rows} (width : WidthThree f) (bound : rank f ≤ n) :
    (run n f).isSome = true :=
  run_total_by_parts width (fun _ piece => (part_rank_le piece).trans bound)

def requests (f : Rows) : List Rows :=
  if TwoSAT.solve (frame f) then [] else keys (classify (agenda f (selected f)))

def splitRequests (f : Rows) : List Rows := (parts f).flatMap requests

private theorem batch_agrees {ask other : Rows → Option Bool} {jobs : Jobs}
    (onKeys : ∀ board ∈ keys jobs,ask board = other board) : batch ask jobs = batch other jobs := by
  have same : answerTable ask jobs = answerTable other jobs := by
    unfold answerTable
    apply List.map_congr_left
    intro key chosen
    exact congrArg (fun b => (key,b)) (onKeys key chosen)
  exact congrArg (fun book => jobs.map (replay book)) same

theorem attempt_agrees {ask other : Rows → Option Bool} {f : Rows}
    (onRequests : ∀ board ∈ requests f,ask board = other board) :
    Shared.attemptWith ask f = Shared.attemptWith other f := by
  by_cases width : f.all (fun r => decide (r.length ≤ 3)) = true
  · simp only [Shared.attemptWith,width,ite_true,Shared.start]
    change (if TwoSAT.solve (frame f) then some true else conclude (scan ask (agenda f (selected f)))) =
      (if TwoSAT.solve (frame f) then some true else conclude (scan other (agenda f (selected f))))
    split
    · rfl
    next no =>
      have miss : TwoSAT.solve (frame f) = false := Bool.eq_false_iff.mpr no
      have agrees : ∀ r ∈ keys (classify (agenda f (selected f))), ask r = other r := by
        simpa only [requests,miss,Bool.false_eq_true,ite_false] using onRequests
      exact congrArg conclude (batch_agrees agrees)
  · simp [Shared.attemptWith,width]

theorem splitStage_agrees {ask other : Rows → Option Bool} {f : Rows}
    (onRequests : ∀ board ∈ splitRequests f,ask board = other board) :
    splitStage ask f = splitStage other f := by
  unfold splitStage
  split
  · apply congrArg collect
    apply List.map_congr_left
    intro g chosen
    exact attempt_agrees (fun board used => onRequests board (List.mem_flatMap.mpr ⟨g,chosen,used⟩))
  · rfl

theorem request_count {f : Rows} (width : WidthThree f) : (requests f).length ≤ rank f := by
  unfold requests
  split
  · exact Nat.zero_le _
  · let p := agenda f (selected f)
    calc
      (keys (classify p)).length ≤ (pending (classify p)).length := (List.dedup_sublist _).length_le
      _ ≤ (classify p).length := by unfold pending; rw [List.length_map]; exact List.length_filter_le ..
      _ = (selected f).length := by simp [classify,p,agenda]
      _ ≤ rank f := child_count width

theorem split_request_count {f : Rows} (width : WidthThree f) : (splitRequests f).length ≤ rank f := by
  unfold splitRequests
  rw [List.length_flatMap,← parts_rank_sum f]
  exact List.sum_le_sum (fun g hg => request_count (f := g) (part_width width hg))

def solve (f : Rows) : Bool := (run (rank f) f).getD false

attribute [local irreducible] run rank in
theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := by
  unfold solve
  cases hit : run (rank f) f with
  | none =>
    refine iff_of_false Bool.false_ne_true ?_
    intro valid
    have nonempty := run_total valid.1 (Nat.le_refl _)
    simp [hit] at nonempty
  | some b => exact run_exact hit

theorem solve_eq (f : Rows) : solve f = Shared.solve f :=
  Bool.eq_iff_iff.mpr ((solve_exact f).trans (Shared.solve_exact f).symm)

#print axioms parts_sat
#print axioms parts_rows_sum
#print axioms parts_rank_sum
#print axioms part_names
#print axioms splitStage_exact
#print axioms splitStage_total_of_children
#print axioms run_total_by_parts
#print axioms run_total
#print axioms splitStage_agrees
#print axioms split_request_count
#print axioms solve_exact
#print axioms solve_eq

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components
