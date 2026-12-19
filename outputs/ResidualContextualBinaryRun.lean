import ResidualContextualBinaryPivot

namespace CanonicalResidual.ContextualBinaryPivot

open Cslib.Logic.PL
open BoundedPivot (Input)

def applyPivot (p : Input) : CNF Nat := (summary p).elim p.1 (output p)

def pick (f : CNF Nat) : Option Nat := f.distinctVars.find? fun v => (summary (f,v)).isSome

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => applyPivot (f,v))

def close (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem pick_spec {f : CNF Nat} {v : Nat} (h : pick f = some v) :
    v ∈ f.vars ∧ ∃ g, summary (f,v) = some g := by
  have present := CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some h)
  have yes := List.find?_some (p := fun v => (summary (f,v)).isSome) h
  cases result : summary (f,v) with
  | none => simp [result] at yes
  | some g => exact ⟨present,g,rfl⟩

theorem step_cases (f : CNF Nat) : (pick f = none ∧ step f = f) ∨
    ∃ v g, v ∈ f.vars ∧ summary (f,v) = some g ∧ step f = output (f,v) g := by
  cases found : pick f with
  | none => exact Or.inl ⟨rfl,by simp [step,found]⟩
  | some v =>
    obtain ⟨present,g,checked⟩ := pick_spec found
    exact Or.inr ⟨v,g,present,checked,by simp [step,applyPivot,found,checked]⟩

private theorem vars_of_literals {f g : CNF Nat} (labels : ∀ l ∈ g.flatten, l ∈ f.flatten) : g.vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp hv
  obtain ⟨s,hs,used⟩ := List.mem_flatten.mp (labels (v,b) (List.mem_flatten.mpr ⟨r,hr,seen⟩))
  exact CNF.mem_vars.mpr ⟨s,hs,b,used⟩

theorem step_vars (f : CNF Nat) : (step f).vars ⊆ f.vars := by
  rcases step_cases f with ⟨_,fixed⟩ | ⟨v,g,_,checked,next⟩
  · rw [fixed]
  · rw [next]
    exact vars_of_literals (fun _ seen => (output_literals checked seen).1)

theorem step_decreases {f : CNF Nat} (h : pick f ≠ none) : (step f).distinctVars.length < f.distinctVars.length := by
  rcases step_cases f with ⟨stop,_⟩ | ⟨v,g,used,checked,next⟩
  · exact (h stop).elim
  rw [CNF.length_distinctVars,CNF.length_distinctVars]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => List.mem_toFinset.mpr (step_vars f (List.mem_toFinset.mp hu)),?_⟩
  intro eq
  have still : v ∈ (step f).vars := List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr used)
  rw [next] at still
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp still
  exact (output_literals checked (List.mem_flatten.mpr ⟨r,hr,hb⟩)).2 rfl

theorem step_exact (f : CNF Nat) (a : Nat → Bool) : (step f).eval a = true ↔ ∃ b : Nat → Bool,
    (∀ v ∈ (step f).vars, b v = a v) ∧ f.eval b = true := by
  rcases step_cases f with ⟨_,fixed⟩ | ⟨v,g,_,checked,next⟩
  · rw [fixed]
    exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,fun ⟨_,agree,model⟩ => (CNF.eval_congr agree).symm.trans model⟩
  rw [next]
  constructor
  · intro good
    obtain ⟨b,model⟩ := (output_exact checked a).mp good
    refine ⟨Function.update a v b,fun w hw => ?_,model⟩
    obtain ⟨r,hr,sign,seen⟩ := CNF.mem_vars.mp hw
    exact Function.update_of_ne (output_literals checked (List.mem_flatten.mpr ⟨r,hr,seen⟩)).2 _ _
  · rintro ⟨b,agree,model⟩
    exact (CNF.eval_congr agree).symm.trans ((output_exact checked b).mpr
      ⟨b v,by simpa only [Function.update_eq_self] using model⟩)

theorem rounds_exact (f : CNF Nat) (k : Nat) (a : Nat → Bool) :
    (step^[k] f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∈ (step^[k] f).vars, b v = a v) ∧ f.eval b = true := by
  induction k generalizing a with
  | zero => exact ⟨fun m => ⟨a,fun _ _ => rfl,m⟩,fun ⟨_,same,m⟩ => (CNF.eval_congr same).symm.trans m⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro model
      obtain ⟨b,agree,hb⟩ := (step_exact _ a).mp model
      obtain ⟨c,old,hc⟩ := (ih b).mp hb
      exact ⟨c,fun v hv => (old v (step_vars _ hv)).trans (agree v hv),hc⟩
    · rintro ⟨b,agree,model⟩
      exact (step_exact _ a).mpr ⟨b,agree,(ih b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,ok⟩ := (rounds_exact f _ a).mp model
    exact ⟨b,ok⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(rounds_exact f _ a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

private theorem fixed_after (n : Nat) (f : CNF Nat) (enough : f.distinctVars.length ≤ n) : pick (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    change pick f = none
    by_contra yes
    have := step_decreases yes
    omega
  | succ n ih =>
    by_cases stop : pick f = none
    · rw [Function.iterate_fixed (show step f = f by simp [step,stop])]
      exact stop
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have := step_decreases stop; omega)

theorem close_fixed (f : CNF Nat) : pick (close f) = none := fixed_after _ _ le_rfl

theorem rounds_shape (f : CNF Nat) (k : Nat) :
    let q := step^[k] f
    q.flatten ⊆ f.flatten ∧ (q.filter (fun r => !short r)).Sublist (f.filter (fun r => !short r)) ∧
      q.length ≤ f.length + (1 + f.flatten.length + f.flatten.length ^ 2) := by
  induction k with
  | zero => exact ⟨fun _ h => h,List.Sublist.refl _,Nat.le_add_right ..⟩
  | succ k ih =>
    change _ ∧ _ ∧ _ at ih
    rw [Function.iterate_succ_apply']
    rcases step_cases (step^[k] f) with ⟨_,fixed⟩ | ⟨v,g,_,checked,next⟩
    · simpa only [fixed] using ih
    rw [next]
    refine ⟨fun _ h => ih.1 (output_literals checked h).1,(output_long checked).trans ih.2.1,?_⟩
    have history : (remaining (step^[k] f,v)).Sublist ((step^[k] f).filter (fun r => !short r)) :=
      (List.filter_sublist : (BoundedPivot.outsideRows (step^[k] f,v)).Sublist (step^[k] f)).filter _
    have retained := history.length_le.trans (ih.2.1.length_le.trans (List.length_filter_le ..))
    exact (List.length_append ..).le.trans (Nat.add_le_add retained (summary_count checked ih.1))

end CanonicalResidual.ContextualBinaryPivot

#print axioms CanonicalResidual.ContextualBinaryPivot.rounds_exact
#print axioms CanonicalResidual.ContextualBinaryPivot.rounds_shape
