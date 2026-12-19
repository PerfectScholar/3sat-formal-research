import ResidualNAEChainPotential

/-! Bound name growth and remember when the scan has reached a fixed point. -/
namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL

def namesBelow (f : CNF Nat) (N : Nat) : Prop := ∀ v ∈ f.vars, v < N

def nameFactor (m w : Nat) : Nat := w*m + 8*m + 8

private theorem sum_name_bound (xs : List Nat) (N : Nat) (bound : ∀ v ∈ xs, v < N) :
    xs.sum ≤ xs.length*N := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm (rest.length*N)]
    exact Nat.add_le_add (bound x List.mem_cons_self).le (ih fun v hv => bound v (List.mem_cons_of_mem _ hv))

private theorem dimension_bound {f : CNF Nat} {c : Candidate} (yes : valid (f,c) = true) : c.2 ≤ f.length := by
  obtain ⟨first,_,listed⟩ := List.mem_flatMap.mp (accepted_listed yes)
  obtain ⟨d,hd,same⟩ := List.mem_map.mp listed
  have bound : d < f.length+1 := List.mem_range.mp hd
  have eq : d = c.2 := congrArg Prod.snd same
  omega

theorem rewrite_names_below (f : CNF Nat) {m w N : Nat} (positive : 0 < N)
    (rows : f.length ≤ m) (width : ∀ r ∈ f, r.length ≤ w) (names : namesBelow f N) :
    namesBelow (rewrite f) (nameFactor m w*N) := by
  have enough : N ≤ nameFactor m w*N := by
    have one : 1 ≤ nameFactor m w := by unfold nameFactor; omega
    simpa using Nat.mul_le_mul_right N one
  intro v used
  cases h : locate f with
  | none => exact (names v (by simpa only [rewrite,h,Option.elim_none] using used)).trans_le enough
  | some c =>
    have yes := locate_valid h
    have inNew : v ∈ active (output (f,c)) := List.mem_toFinset.mpr
      (by simpa only [rewrite,h,Option.elim_some] using used)
    rcases Finset.mem_union.mp (output_names_subset yes inNew) with old | aux
    · exact (names v (List.mem_toFinset.mp old)).trans_le enough
    · have bound : c.2 ≤ m := (dimension_bound yes).trans rows
      have occurrences : f.vars.length ≤ w*m := (CNF.length_vars_le_mul_length width).trans
        (Nat.mul_le_mul_left w rows)
      have base : f.vars.sum ≤ w*m*N := (sum_name_bound _ _ names).trans
        (Nat.mul_le_mul_right N occurrences)
      have padding : 8*c.2+5 ≤ (8*m+8)*N := by
        have n : 1 ≤ N := positive
        have expand : 8*m+8 ≤ (8*m+8)*N := by simpa using Nat.mul_le_mul_left (8*m+8) n
        omega
      have fresh : v < f.vars.sum + 1 + (8*c.2+4) := (mem_helpers.mp aux).2
      calc
        v < f.vars.sum+(8*c.2+5) := by omega
        _ ≤ w*m*N+(8*m+8)*N := Nat.add_le_add base padding
        _ = nameFactor m w*N := by unfold nameFactor; ring

abbrev SweepState := Bool × CNF Nat

def advance (s : SweepState) : SweepState :=
  if s.1 then s else
    (locate s.2).elim (true,s.2) (fun c => (false,output (s.2,c)))

def finishedSound (s : SweepState) : Prop := s.1 = true → locate s.2 = none

theorem advance_sound {s : SweepState} (ok : finishedSound s) : finishedSound (advance s) := by
  rcases s with ⟨flag,f⟩
  cases flag
  · cases found : locate f <;> simp [finishedSound,advance,found]
  · simpa [advance] using ok

theorem advance_formula {s : SweepState} (ok : finishedSound s) : (advance s).2 = rewrite s.2 := by
  rcases s with ⟨flag,f⟩
  cases flag
  · cases found : locate f <;> simp [advance,rewrite,found]
  · simp [advance,rewrite,ok rfl]

theorem initial_sound (f : CNF Nat) : finishedSound (false,f) := by simp [finishedSound]

private theorem trace (f : CNF Nat) (n : Nat) :
    finishedSound (advance^[n] (false,f)) ∧ (advance^[n] (false,f)).2 = rewrite^[n] f := by
  induction n with
  | zero => exact ⟨initial_sound f,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨advance_sound ih.1,(advance_formula ih.1).trans (congrArg rewrite ih.2)⟩

def prepareState (f : CNF Nat) : SweepState := advance^[fuel f+1] (false,f)

def prepare (f : CNF Nat) : CNF Nat := (prepareState f).2

theorem prepare_done (f : CNF Nat) : (prepareState f).1 = true := by
  rw [prepareState,Function.iterate_succ_apply']
  let current := advance^[fuel f] (false,f)
  change (advance current).1 = true
  have same : current.2 = saturate f := (trace f _).2
  have no : locate current.2 = none := (congrArg locate same).trans (saturate_fixed f)
  by_cases done : current.1 = true <;> simp [advance,done,no]

theorem prepare_eq (f : CNF Nat) : prepare f = saturate f := by
  unfold prepare prepareState
  rw [(trace f _).2,Function.iterate_succ_apply']
  change rewrite (saturate f) = saturate f
  simp [rewrite,saturate_fixed]

theorem prepare_fixed (f : CNF Nat) : locate (prepare f) = none := by rw [prepare_eq,saturate_fixed]

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by rw [prepare_eq,saturate_sat]

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) : ∀ r ∈ prepare f, r.length ≤ 3 := by
  rw [prepare_eq]
  exact saturate_width width

end CanonicalResidual.NAEChain.Rewrite

#print axioms CanonicalResidual.NAEChain.Rewrite.rewrite_names_below
#print axioms CanonicalResidual.NAEChain.Rewrite.prepare_eq
#print axioms CanonicalResidual.NAEChain.Rewrite.prepare_done
