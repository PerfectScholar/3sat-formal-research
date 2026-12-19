import ResidualWidePairConditionalCapacity

/-! Iterate short capacity consequences over the original catalogue. Only
binary-feasible, as-yet unrecorded denials receive prepared formulas. -/
namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (denial denial_exact)
open CachedDenials (keys viable)

set_option maxHeartbeats 1750000
set_option maxRecDepth 18000

abbrev Problem := CNF Nat × CNF Nat
abbrev Work := Bool × CNF Nat

def prepare (f : CNF Nat) : Problem := (f,keys f)

def augmented (p : Problem) (old : CNF Nat) : CNF Nat := p.1 ++ old

def pending (p : Problem) (old : CNF Nat) : CNF Nat := p.2.filter fun q => !old.contains q

def queries (p : Problem) (old : CNF Nat) : Jobs :=
  let f := augmented p old
  let o := GuardImplicationTable.build (base f)
  (pending p old).map (stage f o)

def accepts (no : List (CNF Nat)) (j : Job) : Bool := j.2.any no.contains

def fresh (p : Problem) (old : CNF Nat) : CNF Nat :=
  let js := queries p old
  let no := negative js
  (js.filter (accepts no)).map Prod.fst

def step (p : Problem) (old : CNF Nat) : CNF Nat :=
  let gained := fresh p old
  p.2.filter fun q => old.contains q || gained.contains q

theorem fresh_exact {p : Problem} {old : CNF Nat} {q : Clause Nat} : q ∈ fresh p old ↔
    q ∈ p.2 ∧ q ∉ old ∧ viable (GuardImplicationTable.build (base (augmented p old))) q = true ∧
      refutes (residual (augmented p old) q) = true := by
  let f := augmented p old
  let o := GuardImplicationTable.build (base f)
  have memQuery {j : Job} : j ∈ queries p old ↔
      ∃ r ∈ pending p old,stage f o r = j := List.mem_map
  have pendingExact : q ∈ pending p old ↔ q ∈ p.2 ∧ q ∉ old := by
    rw [pending,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
    exact and_congr_right fun _ => not_congr List.contains_iff_mem
  have tested : q ∈ fresh p old ↔ q ∈ pending p old ∧
      accepts (negative (queries p old)) (stage f o q) = true := by
    constructor
    · intro found
      obtain ⟨j,filtered,eq⟩ := List.mem_map.mp found
      have ⟨known,test⟩ := List.mem_filter.mp filtered
      obtain ⟨r,hr,rfl⟩ := memQuery.mp known
      change r = q at eq
      subst r
      exact ⟨hr,test⟩
    · rintro ⟨known,test⟩
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨memQuery.mpr ⟨q,known,rfl⟩,test⟩)
  rw [tested]
  change (q ∈ pending p old ∧ accepts (negative (queries p old)) (stage f o q) = true) ↔
    q ∈ p.2 ∧ q ∉ old ∧ viable o q = true ∧ refutes (residual f q) = true
  cases live : viable o q with
  | false => simp [stage,live,accepts]
  | true =>
    constructor
    · rintro ⟨listed,test⟩
      have stored : residual f q ∈ negative (queries p old) := by
        simpa [stage,live,accepts,List.contains_iff_mem] using test
      exact ⟨(pendingExact.mp listed).1,(pendingExact.mp listed).2,rfl,(negative_exact.mp stored).2⟩
    · rintro ⟨used,notOld,_,negativeResult⟩
      have listed := pendingExact.mpr ⟨used,notOld⟩
      have localHit : stage f o q ∈ queries p old := memQuery.mpr ⟨q,listed,rfl⟩
      have stored : residual f q ∈ negative (queries p old) := negative_exact.mpr
        ⟨⟨stage f o q,localHit,by simp [stage,live]⟩,negativeResult⟩
      exact ⟨listed,by simpa [stage,live,accepts,List.contains_iff_mem] using stored⟩

theorem step_exact {p : Problem} {old : CNF Nat} {q : Clause Nat} : q ∈ step p old ↔
    q ∈ p.2 ∧ (q ∈ old ∨ viable (GuardImplicationTable.build (base (augmented p old))) q = true ∧
      refutes (residual (augmented p old) q) = true) := by
  simp only [step,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,fresh_exact]
  tauto

theorem step_sublist (p : Problem) (old : CNF Nat) : (step p old).Sublist p.2 := List.filter_sublist

theorem keeps {p : Problem} {old : CNF Nat} (inside : old.Sublist p.2) : old.Sublist (step p old) := by
  refine List.sublist_filter_iff.mpr ⟨old,inside,(List.filter_eq_self.mpr ?_).symm⟩
  intro q h
  simp [h]

private theorem assign_tracks (a : Nat → Bool) (ps : Clause Nat) (fits : ∀ l ∈ ps,a l.1 = l.2) :
    CNF.applyAssignList ps a = a := by
  induction ps with
  | nil => rfl
  | cons l rest ih =>
    rw [CNF.applyAssignList_cons,ih (fun q h => fits q (List.mem_cons_of_mem _ h)),
      ← fits l List.mem_cons_self,Function.update_eq_self]

theorem residual_sound {f : CNF Nat} {q : Clause Nat} (deny : refutes (residual f q) = true)
    {a : Nat → Bool} (model : f.eval a = true) : q.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro fails
  have fits := (denial_exact a q).mpr fails
  apply refutes_sound deny
  apply (unitPrep_exact _).mpr
  refine ⟨a,?_⟩
  rwa [CNF.eval_restrictList,assign_tracks a _ fits]

theorem step_eval {p : Problem} {old : CNF Nat} (inside : old.Sublist p.2) (a : Nat → Bool) :
    (augmented p (step p old)).eval a = (augmented p old).eval a := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    apply (CNF.eval_eq_true_iff ..).mp model
    exact (List.mem_append.mp used).elim (List.mem_append_left _) (fun listed =>
      List.mem_append_right _ ((keeps inside).subset listed))
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases List.mem_append.mp used with original | marked
    · exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_left _ original)
    · rcases (step_exact.mp marked).2 with original | learned
      · exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_right _ original)
      · exact residual_sound learned.2 model

def atRound (p : Problem) (i : Nat) : CNF Nat := (step p)^[i] []

theorem atRound_succ (p : Problem) (i : Nat) : atRound p (i+1) = step p (atRound p i) :=
  Function.iterate_succ_apply' ..

theorem atRound_sublist (p : Problem) (i : Nat) : (atRound p i).Sublist p.2 := by
  cases i with
  | zero => exact List.nil_sublist _
  | succ i => rw [atRound_succ]; exact step_sublist ..

theorem atRound_eval (p : Problem) (i : Nat) (a : Nat → Bool) : (augmented p (atRound p i)).eval a = p.1.eval a := by
  induction i with
  | zero => simp [atRound,augmented]
  | succ i ih => rw [atRound_succ,step_eval (atRound_sublist _ _),ih]

private theorem length_of_unfixed (p : Problem) (i : Nat)
    (diff : step p (atRound p i) ≠ atRound p i) : i ≤ (atRound p i).length := by
  induction i with
  | zero => simp
  | succ i ih =>
    have earlier : step p (atRound p i) ≠ atRound p i := by
      intro same
      apply diff
      rw [atRound_succ,same,same]
    have inc := keeps (atRound_sublist p i)
    have gained : (atRound p i).length < (step p (atRound p i)).length :=
      Nat.lt_of_not_ge (fun le => earlier (inc.eq_of_length_le le).symm)
    rw [atRound_succ]
    exact Nat.lt_of_le_of_lt (ih earlier) gained

theorem atRound_fixed (p : Problem) : step p (atRound p p.2.length) = atRound p p.2.length := by
  by_contra diff
  have full := length_of_unfixed p p.2.length diff
  have room := (step_sublist p (atRound p p.2.length)).length_le
  exact diff ((keeps (atRound_sublist p p.2.length)).eq_of_length_le (room.trans full)).symm

def tick (p : Problem) (w : Work) : Work :=
  if w.1 then w else let next := step p w.2; (next == w.2,next)

def Valid (p : Problem) (w : Work) : Prop :=
  w.2.Sublist p.2 ∧ (w.1 = true → step p w.2 = w.2)

theorem tick_spec {p : Problem} {w : Work} (h : Valid p w) :
    Valid p (tick p w) ∧ (tick p w).2 = step p w.2 := by
  by_cases done : w.1 = true
  · simpa [tick,done] using And.intro h (h.2 done).symm
  · simp only [tick,ite_eq_right done]
    refine ⟨⟨step_sublist ..,?_⟩,trivial⟩
    intro equal
    exact congrArg (step p) (beq_iff_eq.mp equal)

theorem iterate_spec (p : Problem) (i : Nat) :
    let w := (tick p)^[i] (false,[])
    Valid p w ∧ w.2 = atRound p i := by
  induction i with
  | zero => exact ⟨⟨List.nil_sublist _,by simp⟩,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',atRound_succ]
    exact ⟨(tick_spec ih.1).1,(tick_spec ih.1).2.trans (congrArg (step p) ih.2)⟩

def close (p : Problem) : CNF Nat := ((tick p)^[p.2.length] (false,[])).2

theorem close_eq (p : Problem) : close p = atRound p p.2.length := (iterate_spec p p.2.length).2

theorem close_fixed (p : Problem) : step p (close p) = close p := by
  rw [close_eq]
  exact atRound_fixed p

theorem close_sublist (p : Problem) : (close p).Sublist p.2 := by
  rw [close_eq]
  exact atRound_sublist ..

theorem fixed_has_no_fresh (p : Problem) : fresh p (close p) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q found
  have ⟨scope,new_,viable_,refuted⟩ := fresh_exact.mp found
  have hit := step_exact.mpr ⟨scope,.inr ⟨viable_,refuted⟩⟩
  exact new_ (close_fixed p ▸ hit)

def closedFormula (f : CNF Nat) : CNF Nat := augmented (prepare f) (close (prepare f))

theorem closedFormula_model (f : CNF Nat) (a : Nat → Bool) : (closedFormula f).eval a = f.eval a := by
  unfold closedFormula
  rw [close_eq,atRound_eval]
  rfl

def tryClosed (k cap : Nat) (f : CNF Nat) : Option Bool := afterLearn k cap (closedFormula f)

theorem tryClosed_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (h : tryClosed k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  simpa [CNF.Satisfiable,closedFormula_model] using afterLearn_exact h

def older (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (afterLearn k cap (ConditionalCapacity.enrich f)).orElse fun _ => CachedDenials.afterInspect k cap f

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (Capacity.inspect f).orElse fun _ =>
    (tryClosed k cap f).orElse fun _ => older k cap f

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases direct : Capacity.inspect f with
  | some v =>
    have eq : v = b := by simpa [decideCNF,direct] using hit
    exact Capacity.inspect_exact (eq ▸ direct)
  | none =>
    cases closed : tryClosed k cap f with
    | some v =>
      have eq : v = b := by simpa [decideCNF,direct,closed] using hit
      exact tryClosed_exact (eq ▸ closed)
    | none => exact ConditionalCapacity.decideCNF_exact (by
        simpa [ConditionalCapacity.decideCNF,direct,decideCNF,closed,older] using hit)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (prior : ConditionalCapacity.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases direct : Capacity.inspect f with
  | some v => simpa [ConditionalCapacity.decideCNF,direct,decideCNF] using prior
  | none =>
    cases closed : tryClosed k cap f with
    | none => simpa [ConditionalCapacity.decideCNF,direct,decideCNF,closed,older] using prior
    | some v =>
      have eq := Bool.eq_iff_iff.mpr ((tryClosed_exact closed).trans (ConditionalCapacity.decideCNF_exact prior).symm)
      simp [decideCNF,direct,closed,eq]

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback
