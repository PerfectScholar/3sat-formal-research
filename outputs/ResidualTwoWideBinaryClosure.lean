import ResidualTwoClauseBinaryConsequencesNative
import ResidualImplicationSyndromeScaffoldModNineSignedTriples

/-! Reuse the same wide rows and signed short-clause catalog while adding
two-wide consequences back to the binary frame. -/
namespace CanonicalResidual.TwoWideBinaryClosure

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width falsifiable falsifiable_exact)
open TwoClauseConsequences (wideRows candidates candidates_exact learns learns_exact)
namespace Prior
export CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples
  (decideCNF decideCNF_exact)
end Prior

set_option maxHeartbeats 1750000
set_option maxRecDepth 14500

abbrev Problem := CNF Nat × CNF Nat × CNF Nat
abbrev Work := Bool × CNF Nat

def prepare (f : CNF Nat) : Problem := (base f,wideRows f,candidates f)

theorem catalog_size (f : CNF Nat) : (prepare f).2.2.length =
    1 + (f.numVars + f.numVars) + (f.numVars + f.numVars)^2 := by
  change (ConsequenceClosure.shortWords (GuardImplicationTable.vertices f) 2).length = _
  rw [ConsequenceClosure.length_shortWords_succ _ 1,ConsequenceClosure.length_shortWords_succ _ 0]
  simp only [ConsequenceClosure.shortWords,List.length_singleton,GuardImplicationTable.vertices_size]
  ring

def frame (p : Problem) (learned : CNF Nat) : CNF Nat := p.1 ++ learned

def step (p : Problem) (learned : CNF Nat) : CNF Nat :=
  let o := GuardImplicationTable.build (frame p learned)
  p.2.2.filter fun q => learned.contains q || learns o p.2.1 q

theorem step_sublist (p : Problem) (learned : CNF Nat) : (step p learned).Sublist p.2.2 :=
  List.filter_sublist

theorem step_keeps {p : Problem} {learned : CNF Nat} (scope : learned.Sublist p.2.2) :
    learned.Sublist (step p learned) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨learned,scope,(List.filter_eq_self.mpr ?_).symm⟩
  intro q h
  simp [h]

theorem binary_frame {f : CNF Nat} {learned : CNF Nat} (scope : learned.Sublist (prepare f).2.2) :
    ∀ q ∈ frame (prepare f) learned,q.length ≤ 2 := by
  intro q h
  rcases List.mem_append.mp h with first | later
  · exact base_width f q first
  · exact (candidates_exact.mp (scope.subset later)).1

theorem step_model {f : CNF Nat} {learned : CNF Nat} (scope : learned.Sublist (prepare f).2.2)
    (a : Nat → Bool) : (f ++ step (prepare f) learned).eval a = (f ++ learned).eval a := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q used
    apply (CNF.eval_eq_true_iff ..).mp h
    exact (List.mem_append.mp used).elim (List.mem_append_left _) (fun old =>
      List.mem_append_right _ ((step_keeps scope).subset old))
  · intro h
    have ⟨original,old⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans h)
    have frameHolds : (frame (prepare f) learned).eval a = true := by
      rw [frame,CNF.eval_append,Bool.and_eq_true]
      exact ⟨(CNF.eval_eq_true_iff ..).mpr fun r used =>
        (CNF.eval_eq_true_iff ..).mp original r (List.mem_filter.mp used).1,old⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases List.mem_append.mp used with source | new
    · exact (CNF.eval_eq_true_iff ..).mp original r source
    · have report := (List.mem_filter.mp new).2
      rcases Bool.or_eq_true_iff.mp report with kept | inferred
      · exact (CNF.eval_eq_true_iff ..).mp old r (List.contains_iff_mem.mp kept)
      · obtain ⟨_,x,hx,y,hy,rule⟩ := (learns_exact (binary_frame scope) _ r).mp inferred
        have xtrue := (CNF.eval_eq_true_iff ..).mp original x (List.mem_filter.mp hx).1
        have ytrue := (CNF.eval_eq_true_iff ..).mp original y (List.mem_filter.mp hy).1
        exact rule a (by simp [TwoClauseConsequences.full,CNF.eval_append,CNF.eval_cons,
          CNF.eval_nil,frameHolds,xtrue,ytrue])

def atRound (p : Problem) (i : Nat) : CNF Nat := (step p)^[i] []

theorem atRound_succ (p : Problem) (i : Nat) : atRound p (i+1) = step p (atRound p i) :=
  Function.iterate_succ_apply' ..

theorem atRound_sublist (p : Problem) (i : Nat) : (atRound p i).Sublist p.2.2 := by
  cases i
  · exact List.nil_sublist _
  · rw [atRound_succ]
    exact step_sublist ..

theorem atRound_eval (f : CNF Nat) (i : Nat) (a : Nat → Bool) :
    (f ++ atRound (prepare f) i).eval a = f.eval a := by
  induction i with
  | zero => simp [atRound]
  | succ i ih => rw [atRound_succ,step_model (atRound_sublist _ _),ih]

private theorem length_of_unfixed (p : Problem) (i : Nat)
    (h : step p (atRound p i) ≠ atRound p i) : i ≤ (atRound p i).length := by
  induction i with
  | zero => simp
  | succ i ih =>
    have different : step p (atRound p i) ≠ atRound p i := by
      intro eq
      apply h
      rw [atRound_succ,eq,eq]
    have grow := step_keeps (atRound_sublist p i)
    have gain : (atRound p i).length < (step p (atRound p i)).length :=
      Nat.lt_of_not_ge (fun le => different (grow.eq_of_length_le le).symm)
    rw [atRound_succ]
    exact Nat.lt_of_le_of_lt (ih different) gain

theorem atRound_fixed (p : Problem) :
    step p (atRound p p.2.2.length) = atRound p p.2.2.length := by
  by_contra different
  have full := length_of_unfixed p p.2.2.length different
  have room := (step_sublist p (atRound p p.2.2.length)).length_le
  exact different ((step_keeps (atRound_sublist p p.2.2.length)).eq_of_length_le (room.trans full)).symm

def tick (p : Problem) (w : Work) : Work :=
  if w.1 then w else let next := step p w.2; (next == w.2,next)

def Valid (p : Problem) (w : Work) : Prop :=
  w.2.Sublist p.2.2 ∧ (w.1 = true → step p w.2 = w.2)

theorem tick_spec {p : Problem} {w : Work} (h : Valid p w) :
    Valid p (tick p w) ∧ (tick p w).2 = step p w.2 := by
  by_cases done : w.1 = true
  · simpa [tick,done] using And.intro h (h.2 done).symm
  · simp only [tick,ite_eq_right done]
    refine ⟨⟨step_sublist ..,?_⟩,trivial⟩
    intro equal
    have eq := beq_iff_eq.mp equal
    exact congrArg (step p) eq

private theorem iterate_spec (p : Problem) (i : Nat) :
    let w := (tick p)^[i] (false,[])
    Valid p w ∧ w.2 = atRound p i := by
  induction i with
  | zero => exact ⟨⟨List.nil_sublist _,by simp⟩,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',atRound_succ]
    exact ⟨(tick_spec ih.1).1,(tick_spec ih.1).2.trans (congrArg (step p) ih.2)⟩

def close (p : Problem) : CNF Nat := ((tick p)^[p.2.2.length] (false,[])).2

theorem close_eq (p : Problem) : close p = atRound p p.2.2.length :=
  (iterate_spec p p.2.2.length).2

theorem close_fixed (p : Problem) : step p (close p) = close p := by
  rw [close_eq]
  exact atRound_fixed p

theorem close_sublist (p : Problem) : (close p).Sublist p.2.2 := by
  rw [close_eq]
  exact atRound_sublist ..

def LocallyClosed (p : Problem) (learned : CNF Nat) : Prop :=
  ∀ q ∈ p.2.2,∀ r ∈ p.2.1,∀ s ∈ p.2.1,
    (∀ a,(TwoClauseConsequences.full (frame p learned,r,s)).eval a = true → q.eval a = true) →
      ∀ a,(frame p learned).eval a = true → q.eval a = true

theorem close_locallyClosed (f : CNF Nat) : LocallyClosed (prepare f) (close (prepare f)) := by
  intro q hq r hr s hs consequence a model
  by_cases yes : q.eval a = true
  · exact yes
  · let learned := close (prepare f)
    have width := binary_frame (close_sublist (prepare f))
    have hit := (learns_exact width _ q).mpr
      ⟨⟨a,model,Bool.eq_false_iff.mpr yes⟩,r,hr,s,hs,consequence⟩
    have kept : q ∈ step (prepare f) learned := List.mem_filter.mpr ⟨hq,Bool.or_eq_true_iff.mpr (.inr hit)⟩
    rw [show step (prepare f) learned = learned from close_fixed (prepare f)] at kept
    exact (CNF.eval_eq_true_iff ..).mp model q (List.mem_append_right _ kept)

theorem close_least_frame {f : CNF Nat} {other : CNF Nat} (closed : LocallyClosed (prepare f) other)
    (a : Nat → Bool) (model : (frame (prepare f) other).eval a = true) :
    (frame (prepare f) (close (prepare f))).eval a = true := by
  have every (i : Nat) (b : Nat → Bool) (holds : (frame (prepare f) other).eval b = true) :
      (frame (prepare f) (atRound (prepare f) i)).eval b = true := by
    induction i generalizing b with
    | zero =>
      have left := (Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans holds)).1
      simpa [frame,atRound] using left
    | succ i ih =>
      rw [atRound_succ]
      apply (CNF.eval_eq_true_iff ..).mpr
      intro q present
      rcases List.mem_append.mp present with baseRow | extended
      · exact (CNF.eval_eq_true_iff ..).mp holds q (List.mem_append_left _ baseRow)
      · have ⟨offered,test⟩ := List.mem_filter.mp extended
        rcases Bool.or_eq_true_iff.mp test with kept | inferred
        · exact (CNF.eval_eq_true_iff ..).mp (ih b holds) q (List.mem_append_right _ (List.contains_iff_mem.mp kept))
        · have width := binary_frame (atRound_sublist (prepare f) i)
          obtain ⟨_,r,hr,s,hs,rule⟩ := (learns_exact width _ q).mp inferred
          apply closed q offered r hr s hs ?_ b holds
          intro c hc
          have parts : (frame (prepare f) other).eval c = true ∧ r.eval c = true ∧ s.eval c = true := by
            simpa [TwoClauseConsequences.full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true] using hc
          exact rule c (by simp [TwoClauseConsequences.full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,
            ih c parts.1,parts.2.1,parts.2.2])
  rw [close_eq]
  exact every _ a model

def closedFormula (f : CNF Nat) : CNF Nat := f ++ close (prepare f)

theorem closedFormula_eval (f : CNF Nat) (a : Nat → Bool) : (closedFormula f).eval a = f.eval a := by
  rw [closedFormula,close_eq,atRound_eval]

theorem closedFormula_exact (f : CNF Nat) : (closedFormula f).Satisfiable ↔ f.Satisfiable := by
  simp only [CNF.Satisfiable,closedFormula_eval]

def certify (p : Problem) (learned : CNF Nat) : Option Bool :=
  let o := GuardImplicationTable.build (frame p learned)
  if o.1 then some false else
    if p.2.1.all (fun r => !falsifiable o r) then some true else none

theorem certify_exact {f : CNF Nat} {learned : CNF Nat} {b : Bool}
    (within : learned.Sublist (prepare f).2.2)
    (hit : certify (prepare f) learned = some b) :
    b = true ↔ (f ++ learned).Satisfiable := by
  let w := frame (prepare f) learned
  have width := binary_frame within
  have sat : (w ++ wideRows f).Satisfiable ↔ (f ++ learned).Satisfiable := by
    apply exists_congr
    intro a
    simp only [CNF.eval_eq_true_iff,List.mem_append,w,frame,prepare,base,wideRows,List.mem_filter]
    constructor
    · intro all q source
      rcases source with original | later
      · by_cases thin : q.length ≤ 2
        · exact all q (.inl (.inl ⟨original,decide_eq_true thin⟩))
        · exact all q (.inr ⟨original,decide_eq_true (Nat.lt_of_not_ge thin)⟩)
      · exact all q (.inl (.inr later))
    · intro all q source
      rcases source with (⟨original,_⟩ | new) | ⟨original,_⟩
      · exact all q (.inl original)
      · exact all q (.inr new)
      · exact all q (.inl original)
  change (if (GuardImplicationTable.build w).1 then some false else
    if (wideRows f).all (fun r => !falsifiable (GuardImplicationTable.build w) r) then some true else none) =
      some b at hit
  split at hit
  · rename_i dead
    have no : ¬ w.Satisfiable := (GuardImplicationTable.conflict_exact width).mp dead
    have eq : false = b := Option.some.inj hit
    subst b
    exact iff_of_false Bool.false_ne_true (fun h => by
      obtain ⟨a,model⟩ := sat.mpr h
      exact no ⟨a,(Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)).1⟩)
  · rename_i alive
    split at hit
    · rename_i all
      have eq : true = b := Option.some.inj hit
      subst b
      refine iff_of_true rfl (sat.mp ?_)
      have real : w.Satisfiable := by
        by_contra no
        exact alive ((GuardImplicationTable.conflict_exact width).mpr no)
      obtain ⟨a,model⟩ := real
      refine ⟨a,?_⟩
      rw [CNF.eval_append,Bool.and_eq_true]
      refine ⟨model,?_⟩
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      by_cases yes : r.eval a = true
      · exact yes
      · have bad := (falsifiable_exact width r).mpr ⟨a,model,Bool.eq_false_iff.mpr yes⟩
        have good := List.all_eq_true.mp all r hr
        change falsifiable (GuardImplicationTable.build w) r = true at bad
        simp [bad] at good
    · simp at hit

def finish (k cap : Nat) (p : Problem) (f learned : CNF Nat) : Option Bool :=
  (certify p learned).orElse fun _ => Prior.decideCNF k cap (f ++ learned)

def tryClosed (k cap : Nat) (f : CNF Nat) : Option Bool :=
  let p := prepare f
  finish k cap p f (close p)

theorem tryClosed_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryClosed k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases result : certify (prepare f) (close (prepare f)) with
  | none =>
    have yes : Prior.decideCNF k cap (closedFormula f) = some b := by
      simpa [tryClosed,finish,result,closedFormula] using hit
    exact (Prior.decideCNF_exact yes).trans (closedFormula_exact f)
  | some x =>
    have eq : x = b := by simpa [tryClosed,finish,result] using hit
    subst b
    exact (certify_exact (close_sublist _) result).trans (closedFormula_exact f)

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryClosed k cap f).orElse fun _ => Prior.decideCNF k cap f

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases result : tryClosed k cap f with
  | none => exact Prior.decideCNF_exact (by simpa [decideCNF,result] using hit)
  | some x =>
    have eq : x = b := by simpa [decideCNF,result] using hit
    subst b
    exact tryClosed_exact result

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool} (old : Prior.decideCNF k cap f = some b) :
    decideCNF k cap f = some b := by
  cases result : tryClosed k cap f with
  | none => simpa [decideCNF,result] using old
  | some x =>
    have eq : x = b := Bool.eq_iff_iff.mpr ((tryClosed_exact result).trans (Prior.decideCNF_exact old).symm)
    simp [decideCNF,result,eq]

end CanonicalResidual.TwoWideBinaryClosure
