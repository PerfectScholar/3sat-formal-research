import ResidualGuardedParityDelayedSyndromeCNFFrontier
import SignedPropagationSubstitution

/-! A signed witness can satisfy every clause incident to one variable without constraining the residue. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness

open Cslib.Logic.PL
open Cofactor (Assignment)
open SignedPropagationSubstitution (Substitution signedValue tautology)

abbrev Target := Nat × Bool

def substitute (x : Nat) (t : Target) : Substitution Nat :=
  fun v => if v = x then t else (v,false)

def touches (x : Nat) (row : Clause Nat) : Bool := row.any fun l => l.1 == x

theorem touches_iff {x : Nat} {row : Clause Nat} :
    touches x row = true ↔ ∃ l ∈ row, l.1 = x := by
  simp only [touches,List.any_eq_true,beq_iff_eq]

def checked (f : CNF Nat) (x : Nat) (t : Target) : Bool :=
  f.all fun row => !touches x row || tautology (row.map (SignedPropagationSubstitution.rename (substitute x t)))

theorem checked_iff {f : CNF Nat} {x : Nat} {t : Target} :
    checked f x t = true ↔ ∀ row ∈ f, touches x row = true →
      tautology (row.map (SignedPropagationSubstitution.rename (substitute x t))) = true := by
  simp only [checked,List.all_eq_true]
  constructor
  · intro all row hr h
    simpa only [h,Bool.not_true,Bool.false_or] using all row hr
  · intro all row hr
    cases h : touches x row
    · simp
    · simpa only [h,Bool.not_true,Bool.false_or] using all row hr h

theorem checked_subset {f g : CNF Nat} {x : Nat} {t : Target} (subset : g ⊆ f)
    (ok : checked f x t = true) : checked g x t = true :=
  checked_iff.mpr fun row hr h => checked_iff.mp ok row (subset hr) h

def drop (f : CNF Nat) (x : Nat) : CNF Nat := f.filter fun row => !touches x row

theorem drop_sublist (f : CNF Nat) (x : Nat) : (drop f x).Sublist f := List.filter_sublist

theorem drop_omits (f : CNF Nat) (x : Nat) : x ∉ (drop f x).vars := by
  intro seen
  obtain ⟨row,hr,b,lit⟩ := CNF.mem_vars.mp seen
  have yes : touches x row = true := touches_iff.mpr ⟨(x,b),lit,rfl⟩
  have off := (List.mem_filter.mp hr).2
  simp only [yes,Bool.not_true,Bool.false_eq_true] at off

private theorem restore_else {x v : Nat} (away : v ≠ x) (t : Target) (a : Assignment) :
    SignedPropagationSubstitution.restore (substitute x t) a v = a v := by
  simp [substitute,SignedPropagationSubstitution.restore,signedValue,away]

theorem drop_extend {f : CNF Nat} {x : Nat} {t : Target} (ok : checked f x t = true)
    (a : Assignment) (model : (drop f x).eval a = true) :
    f.eval (SignedPropagationSubstitution.restore (substitute x t) a) = true ∧
      ∀ v ∈ (drop f x).vars, SignedPropagationSubstitution.restore (substitute x t) a v = a v := by
  have keep (v : Nat) (hv : v ∈ (drop f x).vars) :
      SignedPropagationSubstitution.restore (substitute x t) a v = a v := by
    apply restore_else
    intro same
    subst v
    exact drop_omits f x hv
  refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,keep⟩
  intro row hr
  rw [← SignedPropagationSubstitution.eval_rename_clause]
  cases h : touches x row with
  | true =>
    exact SignedPropagationSubstitution.tautology_true _ a (checked_iff.mp ok row hr h)
  | false =>
    have held : row.eval a = true := (CNF.eval_eq_true_iff ..).mp model row
      (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
    have same : row.map (SignedPropagationSubstitution.rename (substitute x t)) = row := by
      refine (List.map_congr_left ?_).trans (List.map_id row)
      intro l hl
      have away : l.1 ≠ x := fun eq => by
        have yes : touches x row = true := touches_iff.mpr ⟨l,hl,eq⟩
        rw [h] at yes
        cases yes
      cases l
      simp [SignedPropagationSubstitution.rename,substitute,signedValue,away]
    rwa [same]

def targets (names : List Nat) : List Target := names.flatMap fun v => [(v,false),(v,true)]

def find (names : List Nat) (f : CNF Nat) (x : Nat) : Option Target :=
  (targets names).find? (checked f x)

def pruneAt (names : List Nat) (f : CNF Nat) (x : Nat) : CNF Nat :=
  if (find names f x).isSome then drop f x else f

theorem pruneAt_sublist (names : List Nat) (f : CNF Nat) (x : Nat) :
    (pruneAt names f x).Sublist f := by
  unfold pruneAt
  split
  · exact drop_sublist ..
  · exact List.Sublist.refl _

private theorem pruneAt_extends (names : List Nat) (f : CNF Nat) (x : Nat) (a : Assignment)
    (model : (pruneAt names f x).eval a = true) :
    ∃ b : Assignment, f.eval b = true ∧ ∀ v ∈ (pruneAt names f x).vars, b v = a v := by
  cases found : find names f x with
  | none =>
    have kept : pruneAt names f x = f := by simp [pruneAt,found]
    rw [kept] at model ⊢
    exact ⟨a,model,fun _ _ => rfl⟩
  | some t =>
    have ok : checked f x t = true := List.find?_some found
    have pruned : pruneAt names f x = drop f x := by simp [pruneAt,found]
    rw [pruned] at model ⊢
    exact ⟨_,drop_extend ok a model⟩

def sweep (f : CNF Nat) : CNF Nat :=
  let names := f.vars.dedup
  names.foldl (pruneAt names) f

private theorem fold_sublist (names todo : List Nat) (g : CNF Nat) :
    (todo.foldl (pruneAt names) g).Sublist g := by
  induction todo generalizing g with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    exact (ih (pruneAt names g x)).trans (pruneAt_sublist names g x)

theorem sweep_sublist (f : CNF Nat) : (sweep f).Sublist f := fold_sublist ..

private theorem vars_subset {f g : CNF Nat} (h : g ⊆ f) : g.vars ⊆ f.vars := by
  intro v hv
  obtain ⟨c,hc,b,literal⟩ := CNF.mem_vars.mp hv
  exact CNF.mem_vars.mpr ⟨c,h hc,b,literal⟩

theorem sweep_extends (f : CNF Nat) (a : Assignment) (model : (sweep f).eval a = true) :
    ∃ b : Assignment, f.eval b = true ∧ ∀ v ∈ (sweep f).vars, b v = a v := by
  let names := f.vars.dedup
  have extendsFold (todo : List Nat) (g : CNF Nat) (ok : (todo.foldl (pruneAt names) g).eval a = true) :
      ∃ b : Assignment, g.eval b = true ∧ ∀ v ∈ (todo.foldl (pruneAt names) g).vars, b v = a v := by
    induction todo generalizing g with
    | nil => exact ⟨a,ok,fun _ _ => rfl⟩
    | cons x xs ih =>
      obtain ⟨mid,valid,agrees⟩ := ih (pruneAt names g x) ok
      obtain ⟨last,full,fixed⟩ := pruneAt_extends names g x mid valid
      exact ⟨last,full,fun v hv => (fixed v (vars_subset (fold_sublist ..).subset hv)).trans (agrees v hv)⟩
  exact extendsFold names f model

theorem sweep_sat (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,model,_⟩ := sweep_extends f a ok
    exact ⟨b,model⟩
  · rintro ⟨a,ok⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp ok r ((sweep_sublist f).subset hr))⟩

private theorem pruneAt_drops {names : List Nat} {g : CNF Nat} {x : Nat} {t : Target}
    (target : t.1 ∈ names) (ok : checked g x t = true) : pruneAt names g x = drop g x := by
  have member : t ∈ targets names := by
    apply List.mem_flatMap.mpr
    refine ⟨t.1,target,?_⟩
    rcases t with ⟨v,b⟩
    cases b <;> simp
  cases h : find names g x with
  | none => exact False.elim ((List.find?_eq_none.mp h t member) ok)
  | some _ => simp [pruneAt,h]

theorem sweep_eliminates {f : CNF Nat} {x : Nat} {t : Target}
    (used : x ∈ f.vars) (target : t.1 ∈ f.vars) (ok : checked f x t = true) :
    x ∉ (sweep f).vars := by
  let names := f.vars.dedup
  have go (todo : List Nat) (g : CNF Nat) (sub : g.Sublist f) (seen : x ∈ todo) :
      x ∉ (todo.foldl (pruneAt names) g).vars := by
    induction todo generalizing g with
    | nil => cases seen
    | cons v rest ih =>
      rcases List.mem_cons.mp seen with rfl | later
      · have removed := pruneAt_drops (names := names) (by simpa [names] using target)
          (checked_subset sub.subset ok)
        intro back
        have after : x ∈ (pruneAt names g x).vars := vars_subset (fold_sublist ..).subset back
        rw [removed] at after
        exact drop_omits g x after
      · exact ih (pruneAt names g v) ((pruneAt_sublist ..).trans sub) later
  exact go names f (List.Sublist.refl _) (by simpa [names] using used)

theorem sweep_empty_of_cover (f : CNF Nat)
    (covers : ∀ row ∈ f, ∃ l ∈ row, ∃ t : Target, t.1 ∈ f.vars ∧ checked f l.1 t = true) :
    sweep f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row hr
  have original := (sweep_sublist f).subset hr
  obtain ⟨l,hl,t,target,ok⟩ := covers row original
  have used : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨row,original,l.2,hl⟩
  exact sweep_eliminates used target ok (CNF.mem_vars.mpr ⟨row,hr,l.2,hl⟩)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness.sweep_extends
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness.sweep_empty_of_cover
