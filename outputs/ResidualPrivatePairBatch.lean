import ResidualSinglePairPivotNative
import ResidualPrivatePairComponent

/-! Discover a private pair schedule once and contract it without further candidate scans. -/
namespace CanonicalResidual.PrivatePairBatch

open Cslib.Logic.PL
open SinglePairPivot (rowCount eligible eligible_iff)

def Sparse (f : CNF Nat) (v : Nat) : Prop := ∀ b, rowCount f (v,b) ≤ 1

def candidate (f : CNF Nat) (v : Nat) : Bool :=
  decide (rowCount f (v,false) ≤ 1) && decide (rowCount f (v,true) ≤ 1)

def schedule (f : CNF Nat) : List Nat := f.distinctVars.filter (candidate f)

theorem candidate_exact (f : CNF Nat) (v : Nat) : candidate f v = true ↔ Sparse f v := by
  simp only [candidate,Sparse,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h b => match b with | false => h.1 | true => h.2,fun h => ⟨h false,h true⟩⟩

theorem schedule_exact (f : CNF Nat) (v : Nat) : v ∈ schedule f ↔ v ∈ f.vars ∧ Sparse f v := by
  simp only [schedule,List.mem_filter,CNF.mem_distinctVars,candidate_exact]

theorem schedule_nodup (f : CNF Nat) : (schedule f).Nodup := (CNF.nodup_distinctVars f).filter _

private theorem isEligible {f : CNF Nat} {v : Nat} (sparse : Sparse f v) : eligible (f,v) = true :=
  (eligible_iff _).mpr fun b => (SinglePairPivot.phase_le_rowCount (f,v) b).trans (sparse (!b))

def step (f : CNF Nat) (v : Nat) : CNF Nat :=
  if eligible (f,v) then BoundedPivot.output (f,v) else f

def process (f : CNF Nat) (vs : List Nat) : CNF Nat := vs.foldl step f

def project (f : CNF Nat) : CNF Nat := process f (schedule f)

theorem step_rowCount (f : CNF Nat) (v : Nat) (l : Literal Nat) : rowCount (step f v) l ≤ rowCount f l := by
  cases h : eligible (f,v)
  · simp [step,h]
  · simpa [step,h] using SinglePairPivot.output_rowCount (f,v) h l

theorem process_rowCount (f : CNF Nat) (vs : List Nat) (l : Literal Nat) :
    rowCount (process f vs) l ≤ rowCount f l := by
  induction vs generalizing f with
  | nil => exact le_rfl
  | cons v rest ih => exact (ih (step f v)).trans (step_rowCount f v l)

private theorem step_scope (f : CNF Nat) (v : Nat) : (step f v).vars ⊆ f.vars := by
  cases h : eligible (f,v)
  · simp [step,h]
  · simp only [step,h,ite_true]
    intro x hx
    obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hx
    obtain ⟨c,hc,inC⟩ := List.mem_flatten.mp
      (BoundedPivot.output_literals (p := (f,v)) (List.mem_flatten.mpr ⟨r,hr,used⟩))
    exact CNF.mem_vars.mpr ⟨c,hc,b,inC⟩

theorem process_scope (f : CNF Nat) (vs : List Nat) : (process f vs).vars ⊆ f.vars := by
  induction vs generalizing f with
  | nil => exact List.Subset.refl _
  | cons v rest ih => exact fun _ h => step_scope f v (ih (step f v) h)

theorem process_removes {f : CNF Nat} {vs : List Nat} (chosen : ∀ v ∈ vs, Sparse f v) :
    ∀ u ∈ vs, u ∉ (process f vs).vars := by
  induction vs generalizing f with
  | nil => simp
  | cons v rest ih =>
    intro u hu
    have h := isEligible (chosen v List.mem_cons_self)
    have next (w : Nat) (hw : w ∈ rest) : Sparse (step f v) w := fun b =>
      (step_rowCount f v (w,b)).trans (chosen w (List.mem_cons_of_mem _ hw) b)
    rcases List.mem_cons.mp hu with same | later
    · subst u
      have gone : v ∉ (step f v).vars := by simpa [step,h] using SinglePairPivot.output_eliminates (f,v) h
      exact fun remains => gone (process_scope (step f v) rest remains)
    · exact ih next u later

theorem process_exact {f : CNF Nat} {vs : List Nat} (chosen : ∀ v ∈ vs, Sparse f v)
    (a : Nat → Bool) : (process f vs).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v, v ∉ vs → b v = a v) ∧ f.eval b = true := by
  induction vs generalizing f with
  | nil =>
    constructor
    · intro good
      exact ⟨a,fun _ _ => rfl,good⟩
    · rintro ⟨b,agrees,model⟩
      have eq : b = a := funext (fun v => agrees v (by simp))
      simpa [process,eq] using model
  | cons v rest ih =>
    have h := isEligible (chosen v List.mem_cons_self)
    have next (w : Nat) (hw : w ∈ rest) : Sparse (step f v) w := fun b =>
      (step_rowCount f v (w,b)).trans (chosen w (List.mem_cons_of_mem _ hw) b)
    have exactStep (x : Nat → Bool) : (step f v).eval x = true ↔
        ∃ bit : Bool, f.eval (Function.update x v bit) = true := by
      simpa [step,h] using BoundedPivot.output_exact (f,v) x
    change (process (step f v) rest).eval a = true ↔ _
    rw [ih next]
    constructor
    · rintro ⟨b,agrees,model⟩
      obtain ⟨bit,extended⟩ := (exactStep b).mp model
      refine ⟨Function.update b v bit,fun x hx => ?_,extended⟩
      have outside : x ≠ v ∧ x ∉ rest := by simpa using hx
      rw [Function.update_of_ne outside.1]
      exact agrees x outside.2
    · rintro ⟨b,agrees,model⟩
      let c := Function.update b v (a v)
      refine ⟨c,fun x hx => ?_,(exactStep c).mpr ⟨b v,?_⟩⟩
      · by_cases same : x = v
        · subst x
          simp [c]
        · change Function.update b v (a v) x = _
          rw [Function.update_of_ne same]
          exact agrees x (by simp [same,hx])
      · simpa [c,Function.update_idem,Function.update_eq_self] using model

theorem project_exact (f : CNF Nat) (a : Nat → Bool) : (project f).eval a = true ↔
    ∃ b : Nat → Bool, (∀ v, v ∉ schedule f → b v = a v) ∧ f.eval b = true :=
  process_exact (fun v hv => ((schedule_exact f v).mp hv).2) a

theorem process_perm {f : CNF Nat} {xs ys : List Nat} (order : xs.Perm ys)
    (sparse : ∀ v ∈ xs, Sparse f v) (a : Nat → Bool) :
    (process f xs).eval a = (process f ys).eval a := by
  have also (v : Nat) (hv : v ∈ ys) := sparse v (order.mem_iff.mpr hv)
  apply Bool.eq_iff_iff.mpr
  rw [process_exact sparse,process_exact also]
  simp only [order.mem_iff]

theorem process_component {V E O : Type} [Fintype V] [Fintype E]
    {pos neg : E → V} (connected : PrivatePairComponent.Connected pos neg)
    {rows : V → Clause (O ⊕ E)} {boundary : V → Clause O}
    (format : PrivatePairComponent.ClauseFormat pos neg rows boundary)
    (label : (O ⊕ E) ↪ Nat) {f : CNF Nat} {vs : List Nat}
    (shape : ∀ r, r ∈ f ↔ ∃ v, r = (rows v).relabel label)
    (hidden : ∀ n, n ∈ vs ↔ ∃ e, label (Sum.inr e) = n)
    (sparse : ∀ n ∈ vs, Sparse f n) (a : Nat → Bool) :
    (process f vs).eval a = true ↔
      (∃ v, (boundary v).eval (fun o => a (label (Sum.inl o))) = true) ∨ Fintype.card V ≤ Fintype.card E := by
  classical
  rw [process_exact sparse,← PrivatePairComponent.clauses_projection connected format]
  constructor
  · rintro ⟨b,agrees,input⟩
    let bits (e : E) := b (label (Sum.inr e))
    have combine : b ∘ label = Sum.elim (fun o => a (label (Sum.inl o))) bits := by
      funext n
      cases n with
      | inl o =>
        apply agrees
        intro selected
        obtain ⟨e,eq⟩ := (hidden _).mp selected
        exact Sum.inr_ne_inl (label.injective eq)
      | inr e => rfl
    refine ⟨bits,fun v => ?_⟩
    have used := (shape ((rows v).relabel label)).mpr ⟨v,rfl⟩
    have value := (CNF.eval_eq_true_iff ..).mp input _ used
    rwa [Clause.eval_relabel,combine] at value
  · rintro ⟨bits,passes⟩
    let b (n : Nat) := if h : ∃ e, label (Sum.inr e) = n then bits (Classical.choose h) else a n
    have outside (n : Nat) (off : n ∉ vs) : b n = a n := by
      have absent : ¬ ∃ e, label (Sum.inr e) = n := fun present => off ((hidden n).mpr present)
      simp only [b,dite_eq_right absent]
    have combine : b ∘ label = Sum.elim (fun o => a (label (Sum.inl o))) bits := by
      funext n
      cases n with
      | inl o =>
        apply outside
        intro selected
        obtain ⟨e,eq⟩ := (hidden _).mp selected
        exact Sum.inr_ne_inl (label.injective eq)
      | inr e =>
        have hit : ∃ w, label (Sum.inr w) = label (Sum.inr e) := ⟨e,rfl⟩
        have eq : Classical.choose hit = e := Sum.inr.inj (label.injective (Classical.choose_spec hit))
        simp only [Function.comp_apply,b,dite_eq_left hit,eq,Sum.elim_inr]
    refine ⟨b,outside,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
    obtain ⟨v,rfl⟩ := (shape r).mp hr
    rw [Clause.eval_relabel,combine]
    exact passes v

theorem project_removes (f : CNF Nat) {v : Nat} (selected : v ∈ schedule f) : v ∉ (project f).vars :=
  process_removes (fun v hv => ((schedule_exact f v).mp hv).2) v selected

theorem project_sat (f : CNF Nat) : (project f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,holds⟩ := (project_exact f a).mp yes
    exact ⟨b,holds⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(project_exact f a).mpr ⟨a,fun _ _ => rfl,yes⟩⟩

end CanonicalResidual.PrivatePairBatch
