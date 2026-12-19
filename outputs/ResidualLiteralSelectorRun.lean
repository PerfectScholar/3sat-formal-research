import ResidualLiteralSelector

namespace CanonicalResidual.LiteralSelector

open Cslib.Logic.PL Cslib.Complexity
open BoundedPivot (Input)
open WidthThreeProjection (short)

def alternatives (f : CNF Nat) : List (Literal Nat) := ConsequenceClosure.signedNames f.distinctVars

def pickSelector (p : Input) : Option (Literal Nat) := (alternatives p.1).find? (accepts p)

def pick (f : CNF Nat) : Option Nat :=
  if f.all short then f.distinctVars.find? (fun v => (pickSelector (f,v)).isSome) else none

def rewriteAt (p : Input) : CNF Nat := (pickSelector p).elim p.1 (output p)

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => rewriteAt (f,v))

def close (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem selectors_count (f : CNF Nat) : (alternatives f).length = 2*f.distinctVars.length := by
  have count (vs : List Nat) : (ConsequenceClosure.signedNames vs).length = 2*vs.length := by
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      simp only [ConsequenceClosure.signedNames,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
      omega
  exact count _

theorem pickSelector_spec {p : Input} {s : Literal Nat} (found : pickSelector p = some s) :
    s.1 ∈ p.1.vars ∧ accepts p s = true := by
  obtain ⟨v,b⟩ := s
  exact ⟨CNF.mem_distinctVars.mp (ConsequenceClosure.signedNames_mem.mp (List.mem_of_find?_eq_some found)),
    List.find?_some found⟩

theorem pick_spec {f : CNF Nat} {v : Nat} (found : pick f = some v) :
    (∀ r ∈ f, r.length ≤ 3) ∧ v ∈ f.vars ∧ ∃ s, pickSelector (f,v) = some s := by
  unfold pick at found
  split at found
  · rename_i wide
    have test := List.find?_some (p := fun u : Nat => (pickSelector (f,u)).isSome) found
    exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp wide r hr),
      CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some found),Option.isSome_iff_exists.mp test⟩
  · contradiction

theorem step_cases (f : CNF Nat) : (pick f = none ∧ step f = f) ∨
    ∃ v s, (∀ r ∈ f, r.length ≤ 3) ∧ v ∈ f.vars ∧ s.1 ∈ f.vars ∧ accepts (f,v) s = true ∧
      step f = output (f,v) s := by
  cases found : pick f with
  | none => exact Or.inl ⟨rfl,by simp [step,found]⟩
  | some v =>
    obtain ⟨wide,used,s,hs⟩ := pick_spec found
    obtain ⟨seen,ok⟩ := pickSelector_spec hs
    exact Or.inr ⟨v,s,wide,used,seen,ok,by simp [step,found,rewriteAt,hs]⟩

private theorem unique_names {p : Input} {s : Literal Nat} (ok : accepts p s = true) : s.1 ≠ p.2 :=
  bne_iff_ne.mp (Bool.and_eq_true_iff.mp ok).1

theorem output_width {p : Input} {s : Literal Nat} (width : ∀ r ∈ p.1, r.length ≤ 3) :
    ∀ r ∈ output p s, r.length ≤ 3 := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  exact (List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using width old used)

theorem step_width (f : CNF Nat) : (∀ r ∈ step f, r.length ≤ 3) ↔ ∀ r ∈ f, r.length ≤ 3 := by
  rcases step_cases f with ⟨_,stay⟩ | ⟨v,s,wide,_,_,_,next⟩
  · rw [stay]
  · exact ⟨fun _ => wide,fun h => next.symm ▸ output_width h⟩

theorem step_names (f : CNF Nat) : (step f).vars ⊆ f.vars := by
  intro w used
  rcases step_cases f with ⟨_,stay⟩ | ⟨v,s,_,_,known,ok,next⟩
  · rwa [stay] at used
  · exact ((output_name (unique_names ok) (next ▸ used)).1).elim id (fun same => same.symm ▸ known)

theorem step_decreases {f : CNF Nat} (h : pick f ≠ none) : (step f).distinctVars.length < f.distinctVars.length := by
  rcases step_cases f with ⟨none,_⟩ | ⟨v,s,_,used,_,ok,next⟩
  · exact (h none).elim
  rw [CNF.length_distinctVars,CNF.length_distinctVars]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hv => List.mem_toFinset.mpr (step_names f (List.mem_toFinset.mp hv)),?_⟩
  intro eq
  have old : v ∈ (step f).vars := List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr used)
  exact (output_name (unique_names ok) (next ▸ old)).2 rfl

theorem step_exact (f : CNF Nat) (a : Nat → Bool) : (step f).eval a = true ↔ ∃ b : Nat → Bool,
    (∀ v ∈ (step f).vars, b v = a v) ∧ f.eval b = true := by
  rcases step_cases f with ⟨_,stay⟩ | ⟨v,s,wide,_,_,ok,next⟩
  · rw [stay]
    exact ⟨fun good => ⟨a,fun _ _ => rfl,good⟩,fun ⟨_,same,good⟩ => (CNF.eval_congr same).symm.trans good⟩
  rw [next]
  constructor
  · intro good
    obtain ⟨b,model⟩ := (output_exact wide ok a).mp good
    exact ⟨Function.update a v b,fun w hw => Function.update_of_ne (output_name (unique_names ok) hw).2 _ _,model⟩
  · rintro ⟨b,same,model⟩
    exact (CNF.eval_congr same).symm.trans ((output_exact wide ok b).mpr
      ⟨b v,by simpa only [Function.update_eq_self] using model⟩)

theorem rounds_exact (f : CNF Nat) (n : Nat) (a : Nat → Bool) :
    (step^[n] f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∈ (step^[n] f).vars, b v = a v) ∧ f.eval b = true := by
  induction n generalizing a with
  | zero => exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,fun ⟨_,same,model⟩ => (CNF.eval_congr same).symm.trans model⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro model
      obtain ⟨b,same,yes⟩ := (step_exact _ a).mp model
      obtain ⟨c,prior,old⟩ := (ih b).mp yes
      exact ⟨c,fun v hv => (prior v (step_names _ hv)).trans (same v hv),old⟩
    · rintro ⟨b,same,model⟩
      exact (step_exact _ a).mpr ⟨b,same,(ih b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem close_memThreeSAT (f : CNF Nat) : close f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have width (n : Nat) : (∀ r ∈ step^[n] f, r.length ≤ 3) ↔ ∀ r ∈ f, r.length ≤ 3 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_width,ih]
  refine and_congr (width _) ?_
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,good⟩ := (rounds_exact f _ a).mp h
    exact ⟨b,good⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(rounds_exact f _ a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

theorem rounds_shape (f : CNF Nat) (n : Nat) : let g := step^[n] f
    g.length ≤ f.length ∧ (g.map List.length).sum ≤ (f.map List.length).sum ∧ g.vars ⊆ f.vars := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,fun _ h => h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := step^[n] f
    refine ⟨?_,?_,fun _ used => ih.2.2 (step_names g used)⟩
    all_goals
      rcases step_cases g with ⟨_,stay⟩ | ⟨v,s,_,_,_,_,next⟩
    · exact stay.symm ▸ ih.1
    · exact next.symm ▸ (output_shape (p := (g,v)) (s := s)).1.trans ih.1
    · exact stay.symm ▸ ih.2.1
    · exact next.symm ▸ (output_shape (p := (g,v)) (s := s)).2.trans ih.2.1

private theorem fixed_after (f : CNF Nat) (n : Nat) (enough : f.distinctVars.length ≤ n) : pick (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    change pick f = none
    by_contra h
    have := step_decreases h
    omega
  | succ n ih =>
    by_cases h : pick f = none
    · rw [Function.iterate_fixed (show step f = f by simp [step,h])]
      exact h
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have := step_decreases h; omega)

theorem close_fixed (f : CNF Nat) : pick (close f) = none := fixed_after _ _ le_rfl

end CanonicalResidual.LiteralSelector

#print axioms CanonicalResidual.LiteralSelector.close_memThreeSAT
#print axioms CanonicalResidual.LiteralSelector.rounds_shape
