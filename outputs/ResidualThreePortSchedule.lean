import ResidualThreePortProjection

namespace CanonicalResidual.ThreePortEdges

open Cslib.Logic.PL

def oldStopped (f : CNF Nat) : Bool :=
  (LowDegreeProjection.pick f).isNone && (LowDegreePair.first f).isNone

theorem oldStopped_iff (f : CNF Nat) : oldStopped f = true ↔
    LowDegreeProjection.pick f = none ∧ LowDegreePair.first f = none := by
  cases a : LowDegreeProjection.pick f <;> cases b : LowDegreePair.first f <;> simp [oldStopped,a,b]

def sharedStep (f : CNF Nat) : CNF Nat := (first f).elim f (replace f)

def step (f : CNF Nat) : CNF Nat := if oldStopped f then sharedStep f else LowDegreePair.step f

def prepare (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  by_cases stop : oldStopped f = true
  · cases h : first f with
    | none => simp [step,stop,sharedStep,h]
    | some o =>
      rw [step,ite_eq_left stop,sharedStep,h,Option.elim_some]
      constructor
      · rintro ⟨a,model⟩
        obtain ⟨b,_,source⟩ := (replace_exact h a).mp model
        exact ⟨b,source⟩
      · rintro ⟨a,model⟩
        exact ⟨a,(replace_exact h a).mpr ⟨a,fun _ _ => rfl,model⟩⟩
  · simpa only [step,ite_eq_right stop] using LowDegreePair.step_sat f

theorem step_vars (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  by_cases stop : oldStopped f = true
  · cases found : first f with
    | none => simpa [step,stop,sharedStep,found] using hv
    | some o => exact (replace_vars found (by simpa [step,stop,sharedStep,found] using hv)).1
  · exact LowDegreePair.step_vars f (by simpa only [step,ite_eq_right stop] using hv)

theorem step_shape (f : CNF Nat) : ∃ retained added : CNF Nat,
    step f = retained ++ added ∧ retained.Sublist f ∧ added.length ≤ 12 ∧ ∀ r ∈ added, r.length ≤ 2 := by
  by_cases stop : oldStopped f = true
  · cases found : first f with
    | none => exact ⟨f,[],by simp [step,stop,sharedStep,found],List.Sublist.refl _,by simp,by simp⟩
    | some o =>
      have info := first_spec found
      exact ⟨TwoTerminal.outsideRows f o.1,o.2,by simp [step,stop,sharedStep,found,replace],List.filter_sublist,
        info.2.2.1,fun r hr => (info.2.2.2.1 r hr).1⟩
  · obtain ⟨retained,added,eq,sub,cap,short⟩ := LowDegreePair.step_shape f
    exact ⟨retained,added,by simpa only [step,ite_eq_right stop] using eq,sub,cap.trans (by decide),short⟩

private theorem step_decreases {f : CNF Nat} (moving : ¬ (oldStopped f = true ∧ first f = none)) :
    (step f).numVars < f.numVars := by
  by_cases stop : oldStopped f = true
  · cases h : first f with
    | none => exact (moving ⟨stop,h⟩).elim
    | some o =>
      obtain ⟨len,active,_,_⟩ := first_spec h
      obtain ⟨v,inV⟩ := List.exists_mem_of_ne_nil o.1 (fun empty => by simp [empty] at len)
      have start : v ∈ f.distinctVars.toFinset := List.mem_toFinset.mpr (active inV)
      have no : v ∉ (step f).distinctVars.toFinset := by
        intro hv
        have member : v ∈ (replace f o).distinctVars := by simpa [step,stop,sharedStep,h] using List.mem_toFinset.mp hv
        exact (replace_vars h member).2 inV
      have sub : (step f).distinctVars.toFinset ⊆ f.distinctVars.toFinset :=
        fun _ h => List.mem_toFinset.mpr (step_vars f (List.mem_toFinset.mp h))
      have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => no (eq.symm ▸ start)⟩)
      simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using strict
  · cases single : LowDegreeProjection.pick f with
    | some v => simpa only [step,ite_eq_right stop,LowDegreePair.step,single] using LowDegreeProjection.step_decreases single
    | none =>
      cases pair : LowDegreePair.first f with
      | none => exact (stop ((oldStopped_iff f).mpr ⟨single,pair⟩)).elim
      | some o =>
        obtain ⟨ok,left,right⟩ := LowDegreePair.first_spec pair
        simpa [step,stop,LowDegreePair.step,single,LowDegreePair.pairStep,pair] using TwoTerminal.reduce_decreases ok left right

private theorem fixed_after (n : Nat) (f : CNF Nat) (enough : f.numVars ≤ n) :
    oldStopped (step^[n] f) = true ∧ first (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    by_contra bad
    have k := step_decreases (f := f) bad
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : oldStopped f = true ∧ first f = none
    · have self : step f = f := by simp [step,h.1,sharedStep,h.2]
      rw [self]
      have same (i : Nat) : step^[i] f = f := by
        induction i with
        | zero => rfl
        | succ i rec => rw [Function.iterate_succ_apply',rec,self]
      rwa [same n]
    · exact ih (step f) (by have k := step_decreases h; omega)

theorem prepare_fixed (f : CNF Nat) : oldStopped (prepare f) = true ∧ first (prepare f) = none :=
  fixed_after _ _ (by rw [CNF.length_distinctVars])

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have inv (n : Nat) (g : CNF Nat) : (step^[n] g).Satisfiable ↔ g.Satisfiable := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (step_sat _)
  exact inv _ _

theorem prepare_length (f : CNF Nat) : (prepare f).length ≤ f.length + 12 * f.numVars := by
  have stepBound (g : CNF Nat) : (step g).length ≤ g.length + 12 := by
    obtain ⟨retained,added,eq,sub,bound,_⟩ := step_shape g
    rw [eq,List.length_append]
    exact Nat.add_le_add sub.length_le bound
  have iter (n : Nat) : (step^[n] f).length ≤ f.length + 12 * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have next := (stepBound (step^[n] f)).trans (Nat.add_le_add_right ih 12)
      simpa [Nat.mul_succ,Nat.add_assoc] using next
  simpa only [prepare,CNF.length_distinctVars] using iter f.distinctVars.length

theorem prepare_binary_from_pair {f : CNF Nat}
    (width : ∀ r ∈ LowDegreePair.prepare f, r.length ≤ 2) : ∀ r ∈ prepare f, r.length ≤ 2 := by
  have stay (g : CNF Nat) (n : Nat) (binary : ∀ r ∈ g, r.length ≤ 2) : ∀ r ∈ step^[n] g, r.length ≤ 2 := by
    induction n with
    | zero => exact binary
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro r hr
      obtain ⟨retained,added,eq,sub,_,small⟩ := step_shape (step^[n] g)
      rw [eq] at hr
      exact (List.mem_append.mp hr).elim (fun h => ih r (sub.subset h)) (small r)
  have replay (n : Nat) (g : CNF Nat) (binary : ∀ r ∈ LowDegreePair.step^[n] g, r.length ≤ 2) :
      ∀ r ∈ step^[n] g, r.length ≤ 2 := by
    induction n generalizing g with
    | zero => exact binary
    | succ n ih =>
      by_cases stop : oldStopped g = true
      · obtain ⟨single,pair⟩ := (oldStopped_iff g).mp stop
        have same (i : Nat) : LowDegreePair.step^[i] g = g := by
          induction i with
          | zero => rfl
          | succ i rec => simp [Function.iterate_succ_apply',rec,LowDegreePair.step,single,LowDegreePair.pairStep,pair]
        rw [same] at binary
        exact stay g _ binary
      · rw [Function.iterate_succ_apply,step,ite_eq_right stop]
        rw [Function.iterate_succ_apply] at binary
        exact ih _ binary
  exact replay _ _ width

end CanonicalResidual.ThreePortEdges
