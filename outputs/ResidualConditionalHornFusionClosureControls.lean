import ResidualConditionalHornFusionClosureDecision

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 23500
set_option maxHeartbeats 5800000

def left (i : Nat) : Lit := (2*i,true)
def right (i : Nat) : Lit := (2*i+1,true)
def head (i : Nat) : Row := [left i,right i]
def layer (i : Nat) : Rows :=
  [head (i+1) ++ [flip (left i)],head (i+1) ++ [flip (right i)]]

def terminal (n : Nat) (deny : Bool) : Rows :=
  if deny then [[flip (left n)],[flip (right n)]] else []

def cascade (n : Nat) (deny : Bool) : Rows :=
  [head 0] ++ (List.range n).flatMap layer ++ terminal n deny

private theorem terminal_short {n : Nat} {deny : Bool} {r : Row} (seen : r ∈ terminal n deny) :
    r.length ≤ 2 := by
  cases deny
  · simp [terminal] at seen
  · simp only [terminal,ite_true,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl <;> simp

private theorem layer_short3 {i : Nat} {r : Row} (used : r ∈ layer i) : r.length ≤ 3 := by
  simp only [layer,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact le_rfl

theorem cascade_width (n : Nat) (deny : Bool) : WidthThree (cascade n deny) := by
  intro r used
  rcases List.mem_append.mp used with base | last
  · rcases List.mem_append.mp base with first | nested
    · obtain rfl := List.mem_singleton.mp first
      exact by decide
    · obtain ⟨_,_,details⟩ := List.mem_flatMap.mp nested
      exact layer_short3 details
  · exact (terminal_short last).trans (by decide)

private theorem flip_flip (l : Lit) : flip (flip l) = l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem cascade_rule {n i : Nat} (deny : Bool) (hi : i < n) :
    (head i,head (i+1)) ∈ extract (cascade n deny) := by
  have hit (r : Row) (row : r ∈ layer i) : r ∈ cascade n deny :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,row⟩))
  have found := offered
    (a := left (i+1)) (b := right (i+1)) (x := flip (left i)) (y := flip (right i))
    (f := cascade n deny) (hit _ (by simp [layer,head])) (hit _ (by simp [layer,head]))
  simpa [head,flip_flip] using found

theorem cascade_heads (n : Nat) (deny : Bool) :
    ∀ i ≤ n,head i ∈ close (prepare (cascade n deny)) := by
  intro i hi
  induction i with
  | zero =>
    have source : head 0 ∈ cascade n deny :=
      List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    exact seed_in_close (List.mem_filter.mpr ⟨source,by decide⟩)
  | succ i ih =>
    exact close_fires (cascade_rule deny (by omega)) (ih (by omega))

theorem cascade_is_covered (n : Nat) (deny : Bool) :
    ∀ r ∈ cascade n deny,2 < r.length → ∃ q ∈ close (prepare (cascade n deny)),q ⊆ r := by
  intro r used wide
  rcases List.mem_append.mp used with base | last
  · rcases List.mem_append.mp base with first | nested
    · obtain rfl := List.mem_singleton.mp first
      simp [head] at wide
    · obtain ⟨i,hi,layerHit⟩ := List.mem_flatMap.mp nested
      refine ⟨head (i+1),cascade_heads n deny _ (by have := List.mem_range.mp hi; omega),?_⟩
      simp only [layer,List.mem_cons,List.not_mem_nil,or_false] at layerHit
      rcases layerHit with rfl | rfl <;> exact fun _ hl => List.mem_append_left _ hl
  · exact (Nat.not_lt_of_ge (terminal_short last) wide).elim

theorem cascade_total (n : Nat) (deny : Bool) : (attempt (cascade n deny)).isSome = true :=
  attempt_total_of_covered (cascade_width n deny) (cascade_is_covered n deny)

private theorem cascade_sat (n : Nat) : (cascade n false).Satisfiable := by
  use fun _ => true
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with base | last
  · rcases List.mem_append.mp base with start | nested
    · obtain rfl := List.mem_singleton.mp start
      simp [head,left,Clause.eval_cons,Literal.eval]
    · obtain ⟨i,_,member⟩ := List.mem_flatMap.mp nested
      simp only [layer,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl <;> simp [head,left,Clause.eval_cons,Literal.eval]
  · exact (List.not_mem_nil last).elim

private theorem cascade_unsat (n : Nat) : ¬ (cascade n true).Satisfiable := by
  rintro ⟨a,model⟩
  have original := (CNF.eval_eq_true_iff ..).mp model
  have learnt := (CNF.eval_eq_true_iff ..).mp (after_sound model (prepare (cascade n true)).2.2.length)
  have relates := learnt _ (cascade_heads n true n le_rfl)
  have leftUsed : [flip (left n)] ∈ cascade n true :=
    List.mem_append_right _ (by simp [terminal])
  have rightUsed : [flip (right n)] ∈ cascade n true :=
    List.mem_append_right _ (by simp [terminal])
  have aLeft : a (2*n) = false := by
    simpa [flip,left,Clause.eval_cons,Clause.eval_nil,Literal.eval] using original _ leftUsed
  have aRight : a (2*n+1) = false := by
    simpa [flip,right,Clause.eval_cons,Clause.eval_nil,Literal.eval] using original _ rightUsed
  simp [head,left,right,Clause.eval_cons,Clause.eval_nil,Literal.eval,aLeft,aRight] at relates

theorem cascades_decided (n : Nat) (deny : Bool) : attempt (cascade n deny) = some (!deny) := by
  have total := cascade_total n deny
  cases hit : attempt (cascade n deny) with
  | none => simp [hit] at total
  | some b =>
    have law := attempt_exact hit
    cases deny
    · have yes : cascade n false ∈ ThreeSAT := ⟨cascade_width n false,cascade_sat n⟩
      exact congrArg some (law.mpr yes)
    · have no : ¬ cascade n true ∈ ThreeSAT := fun x => cascade_unsat n x.2
      exact congrArg some (Bool.eq_false_of_not_eq_true (fun yes => no (law.mp yes)))

theorem second_round_matters :
    PairedLadder.Fuse.refute (cascade 2 true) = none ∧
      TwoSAT.solve (after (prepare (cascade 2 true)) 1) = true ∧
      TwoSAT.solve (after (prepare (cascade 2 true)) 2) = false ∧
      attempt (cascade 2 true) = some false :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,cascades_decided 2 true⟩

def permuted : Rows :=
  [[(1,true),(0,true)],[(0,false),(3,true),(2,true)],[(2,true),(1,false),(3,true)],
    [(2,false)],[(3,false)]]

theorem permuted_recognition :
    PairedLadder.Fuse.refute permuted = none ∧ attempt permuted = some false :=
  ⟨by decide +kernel,by decide +kernel⟩

def threeAlternatives : Rows :=
  [[(0,true),(1,true),(2,false)],[(0,true),(1,true),(3,false)],
    [(0,true),(1,true),(4,false)],[(2,true),(3,true),(4,true)],[(0,false)],[(1,false)]]

theorem three_alternatives_escape :
    ¬ threeAlternatives.Satisfiable ∧ attempt threeAlternatives = none := by
  refine ⟨?_,by decide +kernel⟩
  rintro ⟨a,h⟩
  simp only [threeAlternatives,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Literal.eval,Bool.and_eq_true,Bool.and_true,Bool.or_false,Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨first,second,third,cover,off0,off1⟩ := h
  simp [off0,off1] at first second third
  simp [first,second,third] at cover

#print axioms three_alternatives_escape
#print axioms cascade_width
#print axioms cascade_heads
#print axioms cascade_is_covered
#print axioms cascade_total
#print axioms cascades_decided
#print axioms second_round_matters
#print axioms permuted_recognition

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Controls
