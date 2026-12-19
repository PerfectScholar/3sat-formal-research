import ResidualThreePortRelativeProjection

namespace CanonicalResidual.ThreePortRelative

open Cslib.Logic.PL
open ThreePortEdges (oldStopped oldStopped_iff)

def relativeStep (f : CNF Nat) : CNF Nat := (first f).elim f (replace f)

def step (f : CNF Nat) : CNF Nat := if oldStopped f then relativeStep f else LowDegreePair.step f

def prepare (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  by_cases stop : oldStopped f = true
  · cases h : first f with
    | none => simp [step,stop,relativeStep,h]
    | some o =>
      rw [step,ite_eq_left stop,relativeStep,h,Option.elim_some]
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
    | none => simpa [step,stop,relativeStep,found] using hv
    | some o => exact (replace_vars found (by simpa [step,stop,relativeStep,found] using hv)).1
  · exact LowDegreePair.step_vars f (by simpa only [step,ite_eq_right stop] using hv)

theorem step_shape (f : CNF Nat) : ∃ retained added : CNF Nat,
    step f = retained ++ added ∧ retained.Sublist f ∧ added.length ≤ 12 ∧ ∀ r ∈ added, r.length ≤ 2 := by
  by_cases stop : oldStopped f = true
  · cases found : first f with
    | none => exact ⟨f,[],by simp [step,stop,relativeStep,found],List.Sublist.refl _,by simp,by simp⟩
    | some o =>
      have info := first_spec found
      exact ⟨TwoTerminal.outsideRows f o.1,o.2,by simp [step,stop,relativeStep,found,replace],List.filter_sublist,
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
        have member : v ∈ (replace f o).distinctVars := by simpa [step,stop,relativeStep,h] using List.mem_toFinset.mp hv
        exact (replace_vars h member).2 inV
      have sub : (step f).distinctVars.toFinset ⊆ f.distinctVars.toFinset :=
        fun _ h => List.mem_toFinset.mpr (step_vars f (List.mem_toFinset.mp h))
      have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => no (eq.symm ▸ start)⟩)
      simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using strict
  · simpa only [step,ite_eq_right stop] using LowDegreePair.step_decreases (fun h => stop ((oldStopped_iff f).mpr h))

theorem prepare_fixed (f : CNF Nat) : oldStopped (prepare f) = true ∧ first (prepare f) = none := by
  have stable (n : Nat) (g : CNF Nat) (enough : g.numVars ≤ n) :
      oldStopped (step^[n] g) = true ∧ first (step^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      by_contra bad
      have k := step_decreases (f := g) bad
      omega
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      by_cases h : oldStopped g = true ∧ first g = none
      · have self : step g = g := by simp [step,h.1,relativeStep,h.2]
        have same (i : Nat) : step^[i] g = g := by
          induction i with
          | zero => rfl
          | succ i rec => rw [Function.iterate_succ_apply',rec,self]
        rwa [self,same n]
      · exact ih (step g) (by have k := step_decreases h; omega)
  exact stable _ _ (by rw [CNF.length_distinctVars])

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

end CanonicalResidual.ThreePortRelative
