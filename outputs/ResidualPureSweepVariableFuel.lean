import ResidualPureSweepNative

namespace CanonicalResidual.PureSweep

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Every name surviving a sweep has both signs in the source. -/
theorem surviving_both {f : CNF Nat} {v : Nat} (seen : v ∈ (sweep f).vars) (b : Bool) :
    ∃ r ∈ f, (v,b) ∈ r := by
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp seen
  obtain ⟨source,kept⟩ := List.mem_filter.mp hr
  cases s <;> cases b
  · exact ⟨r,source,hl⟩
  · exact (occurs_iff f (v,true)).mp (List.all_eq_true.mp kept _ hl)
  · exact (occurs_iff f (v,false)).mp (List.all_eq_true.mp kept _ hl)
  · exact ⟨r,source,hl⟩

theorem sweep_vars_lt {f : CNF Nat} (changed : sweep f ≠ f) :
    (sweep f).numVars < f.numVars := by
  have missing : ¬ BothSigns f := fun both => changed (sweep_of_both both)
  unfold BothSigns at missing
  push Not at missing
  obtain ⟨v,seen,b,absent⟩ := missing
  have nobody : v ∉ (sweep f).vars := by
    intro still
    obtain ⟨r,hr,hl⟩ := surviving_both still b
    exact absent r hr hl
  have subset : (sweep f).vars.toFinset ⊆ f.vars.toFinset.erase v := by
    intro w hw
    have present := List.mem_toFinset.mp hw
    obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp present
    exact Finset.mem_erase.mpr
      ⟨fun eq => nobody (eq ▸ present),
       List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,(sweep_sublist f).subset hr,s,hl⟩)⟩
  exact (Finset.card_le_card subset).trans_lt (Finset.card_erase_lt_of_mem (List.mem_toFinset.mpr seen))

private theorem iterate_fixed {f : CNF Nat} (same : sweep f = f) (n : Nat) :
    sweep^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,same]

theorem fixed_by_numVars (n : Nat) (f : CNF Nat) (bound : f.numVars ≤ n) :
    sweep (sweep^[n] f) = sweep^[n] f := by
  induction n generalizing f with
  | zero =>
    by_contra changed
    have smaller := sweep_vars_lt (f := f) changed
    omega
  | succ n ih =>
    by_cases same : sweep f = f
    · rw [iterate_fixed same,same]
    · have smaller := sweep_vars_lt same
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

def normalize (f : CNF Nat) : CNF Nat := sweep^[f.numVars] f

theorem normalize_both (f : CNF Nat) : BothSigns (normalize f) :=
  both_of_sweep_eq (fixed_by_numVars _ _ le_rfl)

private theorem trace_sublist (n : Nat) (f : CNF Nat) : (sweep^[n] f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (sweep_sublist _).trans ih

theorem normalize_sublist (f : CNF Nat) : (normalize f).Sublist f :=
  trace_sublist _ _

/-- A stable sublist, including its original order and multiplicity, survives every round. -/
theorem stable_sublist_iterate {g f : CNF Nat} (both : BothSigns g) (sub : g.Sublist f)
    (n : Nat) : g.Sublist (sweep^[n] f) := by
  induction n with
  | zero => exact sub
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have kept : g.filter (keep (sweep^[n] f)) = g := by
      apply List.filter_eq_self.mpr
      intro r hr
      apply List.all_eq_true.mpr
      intro l hl
      obtain ⟨q,hq,opposite⟩ := both l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩) (!l.2)
      exact (occurs_iff ..).mpr ⟨q,ih.subset hq,opposite⟩
    show g.Sublist ((sweep^[n] f).filter (keep (sweep^[n] f)))
    rw [← kept]
    exact ih.filter _

theorem normalize_eq_prepare (f : CNF Nat) : normalize f = prepare f :=
  (stable_sublist_iterate (normalize_both f) (normalize_sublist f) _).antisymm
    (stable_sublist_iterate (prepare_both f) (prepare_sublist f) _)

theorem normalize_eq_of_sweep_both {f : CNF Nat} (stable : BothSigns (sweep f)) :
    normalize f = sweep f := by
  rw [normalize_eq_prepare,prepare,Function.iterate_succ_apply]
  exact iterate_fixed (sweep_of_both stable) _

theorem normalize_sat (f : CNF Nat) : (normalize f).Satisfiable ↔ f.Satisfiable := by
  rw [normalize_eq_prepare]
  exact prepare_sat f

attribute [local irreducible] ComputableInPolyTime in
theorem normalize_poly : ComputableInPolyTime normalize encCNF encCNF := by
  have rounds : ComputableInPolyTime (fun f : CNF Nat => f.numVars) encCNF encUnary := by
    have distinct := CNF.computableInPolyTime_distinctVars encNat
    have count := (length_list encNat).comp distinct
    exact count.of_enc_eq fun f => congrArg encUnary (CNF.length_distinctVars f).symm
  exact (iterate_spec rounds id' sweep_poly
    (fun f _ s => (encCNF s).length ≤ (encCNF f).length)
    (fun _ => le_rfl)
    (fun _ _ s _ h => (length_encList_sublist BatchBinary.encRow (sweep_sublist s)).trans h)
    (size := fun f => (encCNF f).length)
    PolyBounded.self (fun _ _ _ _ h => h)).1

#print axioms sweep_vars_lt
#print axioms fixed_by_numVars
#print axioms normalize_eq_prepare
#print axioms normalize_eq_of_sweep_both
#print axioms normalize_sat
#print axioms normalize_poly

end CanonicalResidual.PureSweep
