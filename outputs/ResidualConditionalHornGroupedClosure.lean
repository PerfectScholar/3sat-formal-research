import ResidualConditionalHornGroupedCofactors

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 4100000

def prepare (f : Rows) : Plan :=
  let ls := layouts f
  let keys := heads ls
  let seed := binary f
  (seed,keys.map (group f ls),(seed ++ keys).dedup)

def initial (p : Plan) : Rows := p.2.2.filter p.1.contains

def marked (p : Plan) (facts : Rows) : Rows :=
  (p.2.1.filter (fun g => rejects g facts)).map Prod.fst

def accepts (facts fresh : Rows) (r : Row) : Bool := facts.contains r || fresh.contains r

def step (p : Plan) (facts : Rows) : Rows :=
  let fresh := marked p facts
  p.2.2.filter (accepts facts fresh)

def after (p : Plan) (k : Nat) : Rows := (step p)^[k] (initial p)

theorem after_succ (p : Plan) (k : Nat) : after p (k+1) = step p (after p k) :=
  Function.iterate_succ_apply' ..

theorem after_sublist (p : Plan) (k : Nat) : (after p k).Sublist p.2.2 := by
  cases k with
  | zero => exact List.filter_sublist
  | succ k => rw [after_succ]; exact List.filter_sublist

private theorem step_retains {p : Plan} {old : Rows} (inside : old.Sublist p.2.2) :
    old.Sublist (step p old) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨old,inside,(List.filter_eq_self.mpr ?_).symm⟩
  intro r hr
  simp [accepts,hr]

private theorem unfixed_length (p : Plan) (i : Nat)
    (different : step p (after p i) ≠ after p i) : i ≤ (after p i).length := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have before : step p (after p i) ≠ after p i := by
      intro same
      apply different
      rw [after_succ,same,same]
    have growth := step_retains (after_sublist p i)
    have moved : (after p i).length < (step p (after p i)).length :=
      Nat.lt_of_not_ge (fun le => before (growth.eq_of_length_le le).symm)
    rw [after_succ]
    exact Nat.lt_of_le_of_lt (ih before) moved

def close (p : Plan) : Rows := after p p.2.2.length

theorem close_fixed (p : Plan) : step p (close p) = close p := by
  by_contra different
  have used := unfixed_length p p.2.2.length different
  have room : (step p (close p)).length ≤ p.2.2.length := List.length_filter_le ..
  exact different ((step_retains (after_sublist p p.2.2.length)).eq_of_length_le (room.trans used)).symm

theorem preparation_count (f : Rows) :
    (prepare f).2.1.length ≤ 6*f.length ∧ (prepare f).2.2.length ≤ 7*f.length := by
  have arranged : (layouts f).length ≤ f.length*6 := by
    apply List.length_flatMap_le
    intro r _
    unfold arrangements
    split <;> simp
  have headSmall : (heads (layouts f)).length ≤ f.length*6 := by
    have short := (List.dedup_sublist ((layouts f).map (fun r => r.take 2))).length_le
    rw [List.length_map] at short
    exact short.trans arranged
  have seeds : (binary f).length ≤ f.length := List.length_filter_le ..
  have catalogue := (List.dedup_sublist (binary f ++ heads (layouts f))).length_le
  rw [List.length_append] at catalogue
  constructor
  · simpa [prepare,Nat.mul_comm] using headSmall
  · change (binary f ++ heads (layouts f)).dedup.length ≤ _
    omega

private theorem target_width {f : Rows} {r : Row} (target : r ∈ (prepare f).2.2) : r.length ≤ 2 := by
  rcases List.mem_append.mp (List.mem_dedup.mp target) with old | key
  · exact of_decide_eq_true (List.mem_filter.mp old).2
  · exact head_width key

theorem after_width (f : Rows) (n : Nat) : ∀ r ∈ after (prepare f) n,r.length ≤ 2 :=
  fun _ used => target_width ((after_sublist _ n).subset used)

theorem after_sound {f : Rows} {a : Nat → Bool} (model : f.eval a = true) (n : Nat) :
    (after (prepare f) n).eval a = true := by
  induction n with
  | zero =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have inside := List.contains_iff_mem.mp (List.mem_filter.mp used).2
    exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp inside).1
  | succ n ih =>
    rw [after_succ]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp used).2 with seen | inferred
    · exact (CNF.eval_eq_true_iff ..).mp ih _ (List.contains_iff_mem.mp seen)
    · obtain ⟨g,entry,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp inferred)
      obtain ⟨listed,test⟩ := List.mem_filter.mp entry
      obtain ⟨h,_seen,rfl⟩ := List.mem_map.mp listed
      exact group_rejects_sound test model ih (after_width f n)

theorem seed_in_close {f : Rows} {r : Row} (used : r ∈ binary f) : r ∈ close (prepare f) := by
  have start : r ∈ initial (prepare f) :=
    List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_append_left _ used),
      List.contains_iff_mem.mpr used⟩
  have stays (i : Nat) : r ∈ after (prepare f) i := by
    induction i with
    | zero => exact start
    | succ i ih => rw [after_succ]; exact (step_retains (after_sublist _ i)).subset ih
  exact stays _

theorem close_promotes {f : Rows} {h : Row} (offered : h ∈ heads (layouts f))
    (no : rejects (group f (layouts f) h) (close (prepare f)) = true) :
    h ∈ close (prepare f) := by
  rw [← close_fixed (prepare f)]
  apply List.mem_filter.mpr
  refine ⟨List.mem_dedup.mpr (List.mem_append_right _ offered),Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
  apply List.contains_iff_mem.mpr
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map_of_mem offered,no⟩,rfl⟩

theorem reduced_exact (f : Rows) (a : Nat → Bool) :
    (FusionClosure.reduced f (close (prepare f))).eval a = true ↔ f.eval a = true :=
  FusionClosure.reduced_exact (fun model => after_sound model _)

def attempt (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then finish f (close (prepare f)) else none

theorem attempt_exact {f : Rows} {b : Bool} (answer : attempt f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold attempt at answer
  split at answer
  next valid =>
    have width : WidthThree f := fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
    change b = true ↔ WidthThree f ∧ f.Satisfiable
    rw [and_iff_right width]
    unfold finish at answer
    split at answer
    · exact (TwoTerminal.finishBinary_sound answer).trans (exists_congr (reduced_exact f))
    next no =>
      obtain rfl := (Option.some.inj answer).symm
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,model⟩
      exact no ((TwoSAT.solve_eq_true_iff _).mpr ⟨after_width f _,⟨a,after_sound model _⟩⟩)
  · contradiction

def solve (f : Rows) : Option Bool := (attempt f).orElse (fun _ => FusionClosure.solve f)

theorem solve_exact {f : Rows} {b : Bool} (answer : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases now : attempt f with
  | none => exact FusionClosure.solve_exact (by simpa [solve,now] using answer)
  | some c => exact attempt_exact (now.trans (by simpa [solve,now] using answer))

#print axioms preparation_count
#print axioms close_fixed
#print axioms after_sound
#print axioms close_promotes
#print axioms reduced_exact
#print axioms attempt_exact
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped
