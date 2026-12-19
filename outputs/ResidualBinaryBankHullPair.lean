import ResidualBinaryBankHull

namespace CanonicalResidual.BinaryBankHull

open Cslib.Logic.PL
open Cslib.Complexity
open PairProjection (Input outsideRows localProjection)
open SignedPropagationSubstitution (tautology)

def unitCovers (f : CNF Nat) (r : Clause Nat) : Bool := r.any fun l => f.contains [l]

def keep (f : CNF Nat) (r : Clause Nat) : Bool :=
  !tautology r && (decide (r.length ≤ 1) || !unitCovers f r)

def compact (f : CNF Nat) : CNF Nat :=
  if f.contains [] then [[]] else f.filter (keep f)

private theorem unit_taut (l : Literal Nat) : tautology [l] = false := by
  apply Bool.eq_false_of_not_eq_true
  intro h
  have impossible := (SilentPivot.tautology_iff_eval [l]).mp h (fun _ => !l.2)
  cases l.2 <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at impossible

theorem keep_unit (f : CNF Nat) (l : Literal Nat) : keep f [l] = true := by
  simp [keep,unit_taut]

theorem compact_sublist (f : CNF Nat) : (compact f).Sublist f := by
  unfold compact
  split
  · rename_i present
    exact List.singleton_sublist.mpr (List.contains_iff_mem.mp present)
  · exact List.filter_sublist

theorem compact_eval (f : CNF Nat) (a : Nat → Bool) : (compact f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_,fun ok => (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp ok r ((compact_sublist f).subset hr)⟩
  unfold compact
  split
  · intro impossible
    simp [CNF.eval_cons,Clause.eval_nil] at impossible
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases h : keep f r
    · cases t : tautology r
      · have cover : unitCovers f r = true := by
          cases u : unitCovers f r
          · simp [keep,t,u] at h
          · rfl
        obtain ⟨l,hl,has⟩ := List.any_eq_true.mp cover
        have one : [l] ∈ f.filter (keep f) :=
          List.mem_filter.mpr ⟨List.contains_iff_mem.mp has,keep_unit f l⟩
        have lit := (CNF.eval_eq_true_iff ..).mp model [l] one
        obtain ⟨k,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp lit
        have same : k = l := by simpa using used
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,same ▸ yes⟩
      · exact (SilentPivot.tautology_iff_eval r).mp t a
    · exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mpr ⟨hr,h⟩)

def summary (fs : Banks) : Option (CNF Nat) :=
  if exactCheck fs then some (compact (hull fs)) else none

theorem summary_iff {fs : Banks} (small : fs.length ≤ 4)
    (width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) :
    (summary fs).isSome = true ↔ ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧
      ∀ a : Nat → Bool, GuardedCoreProjection.Projects g (names fs) a ↔ Models fs a := by
  rw [← exactCheck_iff_aux small width]
  cases h : exactCheck fs <;> simp [summary,h]

theorem summary_exact {fs : Banks} {g : CNF Nat} (small : fs.length ≤ 4)
    (width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) (found : summary fs = some g) :
    (∀ r ∈ g,r.length ≤ 2) ∧ (∀ a : Nat → Bool,g.eval a = true ↔ Models fs a) ∧
      g.length ≤ (catalogue fs).length := by
  unfold summary at found
  split at found
  · rename_i qualifies
    cases found
    have back := (JointPhaseCover.covers_spec _ _ small (hull_width fs)).mp qualifies
    have sub := compact_sublist (hull fs)
    exact ⟨fun r hr => hull_width fs r (sub.subset hr),
      fun a => by rw [compact_eval]; exact ⟨back a,hull_forward width⟩,
      sub.length_le.trans (List.length_filter_le ..)⟩
  · simp at found

theorem localBank_width {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3) {f : CNF Nat}
    (used : f ∈ JointPivot.pool p) : ∀ r ∈ f,r.length ≤ 2 := by
  simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> exact PairProjection.local_phase_binary p _ _ wide

def tryLocal (p : Input) : Option (CNF Nat) := (summary (JointPivot.pool p)).elim none (PairExactRow.accept p)

theorem tryLocal_exact {p : Input} {out : CNF Nat} (found : tryLocal p = some out)
    (wide : ∀ r ∈ p.1,r.length ≤ 3) (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  cases h : summary (JointPivot.pool p) with
  | none => simp [tryLocal,h] at found
  | some g =>
    have evidence := summary_exact (by rfl) (fun _ used => localBank_width wide used) h
    have accepted : PairExactRow.accept p g = some out := by simpa [tryLocal,h] using found
    have form : out = outsideRows p ++ g := by
      simp only [PairExactRow.accept] at accepted
      split at accepted
      · cases accepted; rfl
      · simp at accepted
    rw [form,← PairProjection.project_exact p a,PairProjection.project,CNF.eval_append,CNF.eval_append,
      Bool.and_eq_true,Bool.and_eq_true,evidence.2.1,Models,JointPivot.pool_eval]

def framed (p : Input) : Banks := (JointPivot.pool p).map (outsideRows p ++ ·)

theorem framed_width {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (outer : ∀ r ∈ outsideRows p,r.length ≤ 2) {f : CNF Nat} (used : f ∈ framed p) :
    ∀ r ∈ f,r.length ≤ 2 := by
  obtain ⟨bank,seen,rfl⟩ := List.mem_map.mp used
  exact fun r hr => (List.mem_append.mp hr).elim (outer r) (localBank_width wide seen r)

theorem framed_exact (p : Input) (a : Nat → Bool) :
    Models (framed p) a ↔ (PairProjection.project p).eval a = true := by
  have shared : Models (framed p) a ↔ (outsideRows p).eval a = true ∧ Models (JointPivot.pool p) a := by
    constructor
    · rintro ⟨f,used,yes⟩
      obtain ⟨g,seen,rfl⟩ := List.mem_map.mp used
      rw [CNF.eval_append,Bool.and_eq_true] at yes
      exact ⟨yes.1,g,seen,yes.2⟩
    · rintro ⟨outside,g,seen,yes⟩
      exact ⟨_,List.mem_map.mpr ⟨g,seen,rfl⟩,by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨outside,yes⟩⟩
  rw [PairProjection.project,CNF.eval_append,Bool.and_eq_true,shared,Models,JointPivot.pool_eval]

def tryFramed (p : Input) : Option (CNF Nat) :=
  if (outsideRows p).all (fun r => decide (r.length ≤ 2)) then summary (framed p) else none

theorem tryFramed_exact {p : Input} {out : CNF Nat} (found : tryFramed p = some out)
    (wide : ∀ r ∈ p.1,r.length ≤ 3) :
    (∀ r ∈ out,r.length ≤ 2) ∧ (∀ a : Nat → Bool,out.eval a = true ↔
      ∃ b : Nat → Bool, (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true) := by
  unfold tryFramed at found
  split at found
  · rename_i ready
    have outer : ∀ r ∈ outsideRows p,r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp ready r hr)
    have good := summary_exact (by simp [framed,JointPivot.pool]) (fun _ h => framed_width wide outer h) found
    exact ⟨good.1,fun a => (good.2.1 a).trans ((framed_exact p a).trans (PairProjection.project_exact p a))⟩
  · simp at found

def solveFramed (p : Input) : Option Bool := (tryFramed p).map TwoSAT.solve

theorem solveFramed_exact {p : Input} {answer : Bool} (found : solveFramed p = some answer)
    (wide : ∀ r ∈ p.1,r.length ≤ 3) : answer = true ↔ p.1.Satisfiable := by
  obtain ⟨out,summaryFound,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨fit,equiv⟩ := tryFramed_exact summaryFound wide
  rw [TwoSAT.solve_eq_true_iff _ ,and_iff_right fit]
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,good⟩ := (equiv a).mp model
    exact ⟨b,good⟩
  · rintro ⟨b,good⟩
    exact ⟨b,(equiv b).mpr ⟨b,fun _ _ _ => rfl,good⟩⟩

def pick (f : CNF Nat) : Option (Nat × Nat) :=
  (PairUniversalErase.pairs f).find? fun p => (tryLocal (f,p)).isSome

def step (f : CNF Nat) : CNF Nat :=
  (pick f).elim f fun p => (tryLocal (f,p)).elim f id

theorem step_sat (f : CNF Nat) (wide : ∀ r ∈ f,r.length ≤ 3) :
    (step f).Satisfiable ↔ f.Satisfiable := by
  cases found : pick f with
  | none => simp [step,found]
  | some p =>
    cases picked : tryLocal (f,p) with
    | none => simp [step,found,picked]
    | some out =>
      simp only [step,found,Option.elim_some,picked,id_eq]
      constructor
      · rintro ⟨a,model⟩
        obtain ⟨b,_,good⟩ := (tryLocal_exact picked wide a).mp model
        exact ⟨b,good⟩
      · rintro ⟨b,good⟩
        exact ⟨b,(tryLocal_exact picked wide b).mpr ⟨b,fun _ _ _ => rfl,good⟩⟩

end CanonicalResidual.BinaryBankHull
