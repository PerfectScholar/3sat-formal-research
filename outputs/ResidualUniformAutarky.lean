import AutarkyPrune
import ResidualPureSweepNative

/-! Executable greatest uniform autarkies and saturation by both signs. -/
namespace CanonicalResidual.UniformAutarky

open Cslib.Logic.PL Cslib.Complexity AutarkyWidth

def touches (allowed : List Nat) (r : Clause Nat) : Bool :=
  r.any fun l => allowed.contains l.1

theorem touches_iff (allowed : List Nat) (r : Clause Nat) :
    touches allowed r = true ↔ ∃ l ∈ r, l.1 ∈ allowed.toFinset := by
  simp [touches,List.any_eq_true]

def pays (allowed : List Nat) (b : Bool) (r : Clause Nat) : Bool :=
  r.any fun l => allowed.contains l.1 && (b == l.2)

theorem pays_iff (allowed : List Nat) (b : Bool) (r : Clause Nat) :
    pays allowed b r = true ↔ ∃ l ∈ r, l.1 ∈ allowed.toFinset ∧ b = l.2 := by
  simp [pays,List.any_eq_true]

def eligible (f : CNF Nat) (b : Bool) (allowed : List Nat) (v : Nat) : Bool :=
  f.all fun r => !CommonPivot.touches v r || pays allowed b r

def prune (f : CNF Nat) (b : Bool) (allowed : List Nat) : List Nat :=
  allowed.filter (eligible f b allowed)

private theorem eligible_iff (f : CNF Nat) (b : Bool) (allowed : List Nat) (v : Nat) :
    eligible f b allowed v = true ↔ ∀ r ∈ f, (∃ l ∈ r, l.1 = v) →
      ∃ l ∈ r, l.1 ∈ allowed.toFinset ∧ b = l.2 := by
  simp only [eligible,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,CommonPivot.touches_iff,pays_iff]
  classical
  exact forall_congr' fun r => imp_congr_right fun _ => by rw [or_iff_not_imp_left,not_not]

theorem prune_toFinset (f : CNF Nat) (b : Bool) (allowed : List Nat) :
    (prune f b allowed).toFinset = AutarkyWidth.prune f (fun _ => b) allowed.toFinset := by
  ext v
  simp only [prune,AutarkyWidth.prune,List.mem_toFinset,List.mem_filter,Finset.mem_filter,eligible_iff]

def greatest (f : CNF Nat) (b : Bool) : List Nat :=
  (prune f b)^[f.vars.length] f.vars

private theorem iterate_toFinset (f : CNF Nat) (b : Bool) (rounds : Nat) (allowed : List Nat) :
    ((prune f b)^[rounds] allowed).toFinset =
      pruneRounds f (fun _ => b) rounds allowed.toFinset := by
  induction rounds generalizing allowed with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,prune_toFinset]
    rfl

theorem greatest_sound (f : CNF Nat) (b : Bool) :
    Autarky f (greatest f b).toFinset (fun _ => b) := by
  unfold greatest
  rw [iterate_toFinset]
  exact rounds_enough _ _ _ _ (List.toFinset_card_le f.vars)

theorem greatest_within (f : CNF Nat) (b : Bool) :
    (greatest f b).toFinset ⊆ f.vars.toFinset := by
  unfold greatest
  rw [iterate_toFinset]
  exact rounds_subset _ _ _ _

theorem greatest_contains {f : CNF Nat} {b : Bool} {a : Finset Nat}
    (safe : Autarky f a (fun _ => b)) (subset : a ⊆ f.vars.toFinset) :
    a ⊆ (greatest f b).toFinset := by
  unfold greatest
  rw [iterate_toFinset]
  exact rounds_preserve safe subset _

theorem greatest_eq_existing (f : CNF Nat) (b : Bool) :
    (greatest f b).toFinset = AutarkyWidth.greatestAutarky f (fun _ => b) := by
  apply Finset.Subset.antisymm
  · exact AutarkyWidth.greatest_contains (greatest_sound f b) (greatest_within f b)
  · apply greatest_contains (AutarkyWidth.greatest_sound f _)
    exact rounds_subset _ _ _ _

def erase (allowed : List Nat) (f : CNF Nat) : CNF Nat :=
  f.filter fun r => !touches allowed r

theorem erase_sublist (allowed : List Nat) (f : CNF Nat) : (erase allowed f).Sublist f :=
  List.filter_sublist

theorem mem_erase {allowed : List Nat} {f : CNF Nat} {r : Clause Nat} :
    r ∈ erase allowed f ↔ r ∈ f ∧ ∀ l ∈ r, l.1 ∉ allowed.toFinset := by
  simp [erase,touches]

theorem erase_prescribed_sat {f : CNF Nat} {allowed : List Nat} {value : Nat → Bool}
    (safe : Autarky f allowed.toFinset value) : (erase allowed f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    let lift (v : Nat) := if v ∈ allowed.toFinset then value v else a v
    refine ⟨lift,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    apply (Clause.eval_eq_true_iff ..).mpr
    cases affected : touches allowed r with
    | true =>
      obtain ⟨l,hl,marked,hit⟩ := safe r hr ((touches_iff ..).mp affected)
      exact ⟨l,hl,by simpa only [lift,ite_eq_left marked] using hit⟩
    | false =>
      have rKept : r ∈ erase allowed f := List.mem_filter.mpr ⟨hr,by simp [affected]⟩
      obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r rKept)
      exact ⟨l,hl,by simpa only [lift,ite_eq_right ((mem_erase.mp rKept).2 l hl)] using ok⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (mem_erase.mp hr).1⟩

theorem erase_sat {f : CNF Nat} {allowed : List Nat} {b : Bool}
    (safe : Autarky f allowed.toFinset (fun _ => b)) : (erase allowed f).Satisfiable ↔ f.Satisfiable :=
  erase_prescribed_sat safe

def step (f : CNF Nat) (b : Bool) : CNF Nat := erase (greatest f b) f

theorem step_sat (f : CNF Nat) (b : Bool) : (step f b).Satisfiable ↔ f.Satisfiable :=
  erase_sat (greatest_sound f b)

theorem step_sublist (f : CNF Nat) (b : Bool) : (step f b).Sublist f :=
  erase_sublist _ _

theorem step_eq_iff_empty (f : CNF Nat) (b : Bool) :
    step f b = f ↔ (greatest f b).toFinset = ∅ := by
  constructor
  · intro stays
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp (greatest_within f b hv))
    have remains : r ∈ step f b := by rwa [stays]
    exact (mem_erase.mp remains).2 (v,s) hl hv
  · intro empty
    apply List.filter_eq_self.mpr
    intro r hr
    exact (List.mem_filter.mp (show r ∈ erase (greatest f b) f from
      mem_erase.mpr ⟨hr,by simp [empty]⟩)).2

def round (f : CNF Nat) : CNF Nat := step (step f true) false

theorem round_sublist (f : CNF Nat) : (round f).Sublist f :=
  (step_sublist _ _).trans (step_sublist _ _)

theorem round_eq_iff (f : CNF Nat) : round f = f ↔ step f true = f ∧ step f false = f := by
  constructor
  · intro same
    have bound := (step_sublist (step f true) false).length_le
    change (round f).length ≤ (step f true).length at bound
    rw [same] at bound
    have one := (step_sublist f true).eq_of_length (Nat.le_antisymm (step_sublist f true).length_le bound)
    exact ⟨one,by simpa only [round,one] using same⟩
  · rintro ⟨a,b⟩
    simp [round,a,b]

def prepare (f : CNF Nat) : CNF Nat := round^[f.length+1] f

private theorem iterate_fixed {f : CNF Nat} (same : round f = f) (n : Nat) : round^[n] f = f := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply',ih,same]

private theorem fixed_after (n : Nat) (f : CNF Nat) (enough : f.length < n) :
    round (round^[n] f) = round^[n] f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases done : round f = f
    · rwa [iterate_fixed done]
    · have shorter := lt_of_le_of_ne (round_sublist f).length_le
        (fun eq => done ((round_sublist f).eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem prepare_fixed (f : CNF Nat) :
    step (prepare f) true = prepare f ∧ step (prepare f) false = prepare f :=
  (round_eq_iff _).mp (fixed_after _ _ (Nat.lt_succ_self _))

theorem prepare_of_fixed {f : CNF Nat} (pos : step f true = f) (neg : step f false = f) :
    prepare f = f := iterate_fixed ((round_eq_iff _).mpr ⟨pos,neg⟩) _

theorem prepare_sublist (f : CNF Nat) : (prepare f).Sublist f := by
  have below (n : Nat) : (round^[n] f).Sublist f := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (round_sublist _).trans ih
  exact below _

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have same (n : Nat) : (round^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',round,step_sat,step_sat]
      exact ih
  exact same _

theorem prepared_both_signs (f : CNF Nat) : PureSweep.BothSigns (prepare f) := by
  classical
  let g := prepare f
  intro v occurs b
  by_contra absent
  have single : Autarky g {v} (fun _ => !b) := by
    intro r hr touch
    obtain ⟨⟨w,s⟩,used,atV⟩ := touch
    simp only [Finset.mem_singleton] at atV
    subst w
    have sign : s = !b := by
      by_cases h : s = b
      · exact (absent ⟨r,hr,by simpa [h] using used⟩).elim
      · cases b <;> cases s <;> simp_all
    exact ⟨(v,s),used,by simp,sign.symm⟩
  have inside : ({v} : Finset Nat) ⊆ g.vars.toFinset := by
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact List.mem_toFinset.mpr occurs
  have found := greatest_contains single inside (Finset.mem_singleton_self v)
  have fixed := prepare_fixed f
  have same : step g (!b) = g := by
    cases b
    · exact fixed.1
    · exact fixed.2
  rw [(step_eq_iff_empty ..).mp same] at found
  exact Finset.notMem_empty _ found

def decideWithUniform (k cap : Nat) (f : CNF Nat) : Bool :=
  if BinaryLookahead.widthTest f then BinaryLookahead.decideWithLookahead k cap (prepare f) else false

theorem decideWithUniform_correct (k cap : Nat) (f : CNF Nat) :
    decideWithUniform k cap f = true ↔ f ∈ ThreeSAT := by
  have width : BinaryLookahead.widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [BinaryLookahead.widthTest,List.all_eq_true]
  cases h : BinaryLookahead.widthTest f
  · have no : ¬(∀ r ∈ f, r.length ≤ 3) := by rw [← width,h]; decide
    simp [decideWithUniform,h,ThreeSAT,no]
  · have initial := width.mp h
    have rest : ∀ r ∈ prepare f, r.length ≤ 3 := fun r hr => initial r ((prepare_sublist f).subset hr)
    simp only [decideWithUniform,h,ite_true,BinaryLookahead.decideWithLookahead_correct]
    exact (and_iff_right rest).trans ((prepare_sat f).trans (and_iff_right initial).symm)

end CanonicalResidual.UniformAutarky

#print axioms CanonicalResidual.UniformAutarky.greatest_eq_existing
#print axioms CanonicalResidual.UniformAutarky.prepare_fixed
#print axioms CanonicalResidual.UniformAutarky.decideWithUniform_correct
