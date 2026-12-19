import ResidualResolution
import ResidualReciprocalAutarkyErase

/-! Recognize pivot projections that add no non-tautological rows. -/
namespace CanonicalResidual.SilentPivot

open Cslib.Logic.PL Finset
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 640000

def eraseName (v : Nat) (r : Clause Nat) : Clause Nat := r.filter fun l => l.1 != v

def onSide (v : Nat) (b : Bool) (r : Clause Nat) : Bool := r.contains (v,b) && !tautology r

def fragments (f : CNF Nat) (v : Nat) (b : Bool) : CNF Nat := (f.filter (onSide v b)).map (eraseName v)

def safe (f : CNF Nat) (v : Nat) : Bool :=
  let left := fragments f v true
  let right := fragments f v false
  left.all fun l => right.all fun r => tautology (l ++ r)

def candidates (f : CNF Nat) : List Nat := f.distinctVars.filter (safe f)

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (candidates f) f

def closure (f : CNF Nat) : CNF Nat := (step^[f.length]) f

theorem taut_iff (r : Clause Nat) : tautology r = true ↔ Tautological r.toFinset := by
  simp [tautology,Tautological,PropagationRepair.opposite]

theorem fragments_mem {f : CNF Nat} {v : Nat} {b : Bool} {r : Clause Nat} :
    r ∈ fragments f v b ↔ ∃ original ∈ f, (v,b) ∈ original ∧ tautology original = false ∧ eraseName v original = r := by
  simp [fragments,onSide,and_assoc]

private theorem stripped_finset (v : Nat) (r : Clause Nat) :
    (eraseName v r).toFinset = r.toFinset.filter (fun l => l.1 ≠ v) := by
  ext l
  simp [eraseName]

private theorem mem_encode {f : CNF Nat} {r : Row} :
    r ∈ encode f ↔ ∃ original ∈ f, tautology original = false ∧ original.toFinset = r := by
  simp only [encode,Finset.mem_filter,Finset.mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨⟨original,used,rfl⟩,no⟩
    exact ⟨original,used,Bool.eq_false_of_not_eq_true (fun h => no ((taut_iff original).mp h)),rfl⟩
  · rintro ⟨original,used,plain,rfl⟩
    exact ⟨⟨original,used,rfl⟩,fun h => Bool.false_ne_true (plain.symm.trans ((taut_iff original).mpr h))⟩

private theorem fragments_side {f : CNF Nat} {v : Nat} {b : Bool} {r : Row} :
    r ∈ side (encode f) v b ↔ ∃ t ∈ fragments f v b,t.toFinset = r := by
  constructor
  · rintro present
    obtain ⟨c,used,pos,_,rfl⟩ := mem_side.mp present
    obtain ⟨original,seen,no,rfl⟩ := mem_encode.mp used
    exact ⟨eraseName v original,fragments_mem.mpr ⟨original,seen,List.mem_toFinset.mp pos,no,rfl⟩,stripped_finset v original⟩
  · rintro ⟨t,seen,rfl⟩
    obtain ⟨r,used,pos,plain,rfl⟩ := fragments_mem.mp seen
    have neg : (v,!b) ∉ r.toFinset := by
      intro also
      have taut := (taut_iff r).mpr ⟨(v,b),List.mem_toFinset.mpr pos,also⟩
      exact Bool.false_ne_true (plain.symm.trans taut)
    exact mem_side.mpr ⟨r.toFinset,mem_encode.mpr ⟨r,used,plain,rfl⟩,
      List.mem_toFinset.mpr pos,neg,(stripped_finset v r).symm⟩

theorem safe_iff (f : CNF Nat) (v : Nat) : safe f v = true ↔ resolvents (encode f) v = ∅ := by
  simp only [safe,List.all_eq_true]
  constructor
  · intro every
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r used
    obtain ⟨⟨p,hp,q,hq,rfl⟩,plain⟩ := mem_resolvents.mp used
    obtain ⟨l,hl,rfl⟩ := fragments_side.mp hp
    obtain ⟨r,hr,rfl⟩ := fragments_side.mp hq
    exact plain (by simpa only [List.toFinset_append] using (taut_iff (l ++ r)).mp (every l hl r hr))
  · intro no l hl r hr
    apply (taut_iff _).mpr
    rw [List.toFinset_append]
    by_contra plain
    have used : l.toFinset ∪ r.toFinset ∈ resolvents (encode f) v :=
      mem_resolvents.mpr ⟨⟨_,fragments_side.mpr ⟨l,hl,rfl⟩,_,fragments_side.mpr ⟨r,hr,rfl⟩,rfl⟩,plain⟩
    rw [no] at used
    exact Finset.notMem_empty _ used

private theorem taut_semantic (r : Clause Nat) : tautology r = true ↔ ∀ a : Nat → Bool,r.eval a = true := by
  constructor
  · intro h a
    exact SignedPropagationSubstitution.tautology_true r a h
  · intro every
    by_contra no
    have nontaut : ¬ Tautological r.toFinset := fun ordered => no ((taut_iff r).mpr ordered)
    let a (v : Nat) : Bool := r.contains (v,false)
    obtain ⟨⟨v,b⟩,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp (every a)
    cases b
    · have yes' : r.contains (v,false) = false := yes
      exact Bool.false_ne_true (yes'.symm.trans (List.contains_iff_mem.mpr used))
    · have yes' : r.contains (v,false) = true := yes
      exact nontaut ⟨(v,true),List.mem_toFinset.mpr used,List.mem_toFinset.mpr (List.contains_iff_mem.mp yes')⟩

theorem safe_iff_exterior (f : CNF Nat) (v : Nat) : safe f v = true ↔
    ∀ a : Nat → Bool,(fragments f v true).eval a = true ∨ (fragments f v false).eval a = true := by
  simp only [safe,List.all_eq_true]
  constructor
  · intro every a
    by_cases yes : (fragments f v true).eval a = true
    · exact .inl yes
    · have failed : ∃ l ∈ fragments f v true,l.eval a ≠ true := by
        by_contra! contrary
        exact yes ((CNF.eval_eq_true_iff ..).mpr contrary)
      obtain ⟨l,hl,miss⟩ := failed
      apply Or.inr
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      have joined := (taut_semantic _).mp (every l hl r hr) a
      obtain ⟨t,used,phase⟩ := (Clause.eval_eq_true_iff ..).mp joined
      have inRight := (List.mem_append.mp used).resolve_left (fun inLeft =>
        miss ((Clause.eval_eq_true_iff ..).mpr ⟨t,inLeft,phase⟩))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨t,inRight,phase⟩
  · intro every l hl r hr
    apply (taut_semantic _).mpr
    intro a
    apply (Clause.eval_eq_true_iff ..).mpr
    rcases every a with left | right
    · obtain ⟨t,used,phase⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp left l hl)
      exact ⟨t,List.mem_append_left _ used,phase⟩
    · obtain ⟨t,used,phase⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp right r hr)
      exact ⟨t,List.mem_append_right _ used,phase⟩

theorem safe_restrict {g f : CNF Nat} (sub : g ⊆ f) {v : Nat} (h : safe f v = true) : safe g v = true := by
  have inside (b : Bool) : fragments g v b ⊆ fragments f v b := by
    intro r hr
    obtain ⟨old,used,literal,plain,same⟩ := fragments_mem.mp hr
    exact fragments_mem.mpr ⟨old,sub used,literal,plain,same⟩
  simp only [safe,List.all_eq_true] at h ⊢
  exact fun l hl r hr => h l (inside true hl) r (inside false hr)

private theorem avoids_iff {r : Clause Nat} {v : Nat} :
    (∀ l ∈ r,l.1 ≠ v) ↔ (v,true) ∉ r ∧ (v,false) ∉ r := by
  constructor
  · intro away
    exact ⟨fun h => away _ h rfl,fun h => away _ h rfl⟩
  · rintro ⟨pos,neg⟩ ⟨x,b⟩ used same
    change x = v at same
    subst x
    cases b
    · exact neg used
    · exact pos used

private theorem erase_single_encode (f : CNF Nat) (v : Nat) :
    encode (UniformAutarky.erase [v] f) = untouched (encode f) v := by
  ext r
  constructor
  · intro used
    obtain ⟨old,inside,plain,rfl⟩ := mem_encode.mp used
    obtain ⟨hr,away⟩ := UniformAutarky.mem_erase.mp inside
    have signs := avoids_iff.mp (by simpa using away)
    exact Finset.mem_filter.mpr ⟨mem_encode.mpr ⟨old,hr,plain,rfl⟩,by simpa using signs⟩
  · intro used
    obtain ⟨inside,signs⟩ := Finset.mem_filter.mp used
    obtain ⟨old,hr,plain,rfl⟩ := mem_encode.mp inside
    have away := avoids_iff.mpr (by simpa using signs)
    exact mem_encode.mpr ⟨old,UniformAutarky.mem_erase.mpr ⟨hr,by simpa using away⟩,plain,rfl⟩

theorem erase_single_exact {f : CNF Nat} {v : Nat} (h : safe f v = true) (a : Nat → Bool) :
    (UniformAutarky.erase [v] f).eval a = true ↔ ∃ b : Bool, f.eval (LocalWitnessRepair.overwrite a v b) = true := by
  have same : project (encode f) v = untouched (encode f) v := by simp [project,(safe_iff f v).mp h]
  rw [← holds_encode,erase_single_encode,← same,holds_project]
  exact exists_congr fun b => holds_encode f (LocalWitnessRepair.overwrite a v b)

private theorem erase_cons (v : Nat) (ds : List Nat) (f : CNF Nat) :
    UniformAutarky.erase (v::ds) f = UniformAutarky.erase ds (UniformAutarky.erase [v] f) := by
  unfold UniformAutarky.erase
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  simp [UniformAutarky.touches]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨l,hl,hit | hit⟩
    · exact .inr ⟨l,hl,hit⟩
    · exact .inl ⟨l,hl,hit⟩
  · rintro (⟨l,hl,hit⟩ | ⟨l,hl,hit⟩)
    · exact ⟨l,hl,.inr hit⟩
    · exact ⟨l,hl,.inl hit⟩

private theorem erase_none (f : CNF Nat) : UniformAutarky.erase [] f = f := by
  apply List.filter_eq_self.mpr
  intro r _
  have clean : UniformAutarky.touches [] r = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hit
    obtain ⟨l,_,impossible⟩ := (UniformAutarky.touches_iff ..).mp hit
    simp at impossible
  simp [clean]

private theorem erase_batch_lifts {f : CNF Nat} {ds : List Nat} (ready : ∀ v ∈ ds,safe f v = true)
    {a : Nat → Bool} (h : (UniformAutarky.erase ds f).eval a = true) :
    ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v ∉ ds,b v = a v := by
  induction ds generalizing f a with
  | nil => exact ⟨a,by simpa only [erase_none] using h,by simp⟩
  | cons v tail ih =>
    rw [erase_cons] at h
    have rest : ∀ w ∈ tail,safe (UniformAutarky.erase [v] f) w = true :=
      fun w hw => safe_restrict (UniformAutarky.erase_sublist [v] f).subset (ready w (List.mem_cons_of_mem _ hw))
    obtain ⟨b,body,agree⟩ := ih rest h
    obtain ⟨bit,model⟩ := (erase_single_exact (ready v List.mem_cons_self) b).mp body
    refine ⟨LocalWitnessRepair.overwrite b v bit,model,?_⟩
    intro w outside
    simp only [List.mem_cons,not_or] at outside
    simpa [LocalWitnessRepair.overwrite,outside.1] using agree w outside.2

theorem erase_agrees {f : CNF Nat} {ds : List Nat} {a b : Nat → Bool} (agree : ∀ v ∉ ds,b v = a v) :
    (UniformAutarky.erase ds f).eval b = (UniformAutarky.erase ds f).eval a := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨r,hr,bit,used⟩ := CNF.mem_vars.mp hv
  exact agree v (fun here => (UniformAutarky.mem_erase.mp hr).2 (v,bit) used (List.mem_toFinset.mpr here))

theorem batch_exact {f : CNF Nat} {ds : List Nat} (ready : ∀ v ∈ ds,safe f v = true) (a : Nat → Bool) :
    (UniformAutarky.erase ds f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∉ ds,b v = a v := by
  refine ⟨erase_batch_lifts ready,?_⟩
  rintro ⟨b,yes,agree⟩
  rw [← erase_agrees agree]
  exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp yes _ (UniformAutarky.mem_erase.mp hr).1)

theorem mem_candidates {f : CNF Nat} {v : Nat} : v ∈ candidates f ↔ v ∈ f.vars ∧ safe f v = true := by
  simp [candidates,CNF.mem_distinctVars]

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∉ candidates f,b v = a v :=
  batch_exact (fun _ h => (mem_candidates.mp h).2) a

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,model,_⟩ := (step_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(step_exact f a).mpr ⟨a,yes,by simp⟩⟩

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := UniformAutarky.erase_sublist _ _

theorem rounds_sublist (f : CNF Nat) (n : Nat) : ((step^[n]) f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist _).trans ih

theorem rounds_sat (f : CNF Nat) (n : Nat) : ((step^[n]) f).Satisfiable ↔ f.Satisfiable := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih

theorem closure_sat (f : CNF Nat) : (closure f).Satisfiable ↔ f.Satisfiable := rounds_sat f _

theorem step_drops {f : CNF Nat} (selected : candidates f ≠ []) : (step f).length < f.length := by
  apply lt_of_le_of_ne (step_sublist f).length_le
  intro sameSize
  have same := (step_sublist f).eq_of_length sameSize
  obtain ⟨v,chosen⟩ := List.exists_mem_of_ne_nil _ selected
  obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp (mem_candidates.mp chosen).1
  have kept : r ∈ step f := same.symm ▸ used
  exact ((UniformAutarky.mem_erase.mp kept).2 (v,b) hit) (List.mem_toFinset.mpr chosen)

theorem step_eq_iff (f : CNF Nat) : step f = f ↔ candidates f = [] := by
  constructor
  · intro h
    by_contra ne
    exact (Nat.lt_irrefl _) (h ▸ step_drops ne)
  · intro h
    simp only [step,h,erase_none]

theorem fixed_after (n : Nat) (f : CNF Nat) (bound : f.length ≤ n) : candidates ((step^[n]) f) = [] := by
  induction n generalizing f with
  | zero =>
    change candidates f = []
    by_contra ne
    have drop := step_drops ne
    omega
  | succ n ih =>
    by_cases none : candidates f = []
    · rw [Function.iterate_fixed ((step_eq_iff f).mpr none)]
      exact none
    · have drop := step_drops none
      rw [Function.iterate_succ_apply]
      exact ih (step f) (by omega)

theorem closure_fixed (f : CNF Nat) : step (closure f) = closure f :=
  (step_eq_iff _).mpr (fixed_after f.length f le_rfl)

theorem iterate_eq_closure (f : CNF Nat) {n : Nat} (enough : f.length ≤ n) : (step^[n]) f = closure f := by
  rw [← Nat.sub_add_cancel enough,Function.iterate_add_apply]
  exact Function.iterate_fixed (closure_fixed f) _

theorem any_round_contains_closure (f : CNF Nat) (n : Nat) : (closure f).Sublist ((step^[n]) f) := by
  let k := max f.length n
  have same := iterate_eq_closure f (n := k) (le_max_left _ _)
  have decompose : k - n + n = k := Nat.sub_add_cancel (le_max_right _ _)
  have contain := rounds_sublist ((step^[n]) f) (k-n)
  rw [← Function.iterate_add_apply,decompose,same] at contain
  exact contain

theorem rounds_exact (f : CNF Nat) (n : Nat) (a : Nat → Bool) :
    ((step^[n]) f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ ((step^[n]) f).vars,b v = a v := by
  constructor
  · intro yes
    induction n generalizing f a with
    | zero => exact ⟨a,yes,fun _ _ => rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply] at yes ⊢
      obtain ⟨b,model,agree⟩ := ih (step f) a yes
      obtain ⟨c,source,same⟩ := (step_exact f b).mp model
      refine ⟨c,source,fun v live => (same v ?_).trans (agree v live)⟩
      obtain ⟨r,hr,sign,hit⟩ := CNF.mem_vars.mp live
      exact fun used => (UniformAutarky.mem_erase.mp ((rounds_sublist (step f) n).subset hr)).2
        (v,sign) hit (List.mem_toFinset.mpr used)
  · rintro ⟨b,model,agree⟩
    have same : ((step^[n]) f).eval b = ((step^[n]) f).eval a := CNF.eval_congr agree
    rw [← same]
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model _ ((rounds_sublist f n).subset hr))

theorem closure_exact (f : CNF Nat) (a : Nat → Bool) :
    (closure f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ (closure f).vars,b v = a v :=
  rounds_exact f f.length a

theorem mem_encoded_row {f : CNF Nat} {r : Row} :
    r ∈ encode f ↔ ∃ original ∈ f, tautology original = false ∧ original.toFinset = r := mem_encode

theorem mem_encoded_side {f : CNF Nat} {v : Nat} {b : Bool} {r : Row} :
    r ∈ side (encode f) v b ↔ ∃ t ∈ fragments f v b,t.toFinset = r := fragments_side

theorem erase_single_encode_eq (f : CNF Nat) (v : Nat) :
    encode (UniformAutarky.erase [v] f) = untouched (encode f) v := erase_single_encode f v

theorem tautology_iff_eval (r : Clause Nat) : tautology r = true ↔ ∀ a : Nat → Bool,r.eval a = true := taut_semantic r

end CanonicalResidual.SilentPivot
