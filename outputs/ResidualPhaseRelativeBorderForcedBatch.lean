import ResidualPhaseRelativeBorderLearnNative

/-! Collect unit consequences witnessed by an inconsistent binary restriction. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ForcedBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def rejects (f : CNF Nat) (l : Literal Nat) : Bool :=
  !TwoSAT.solve (HornHull.binaryPart (f.restrict l.1 (!l.2)))

theorem rejects_sound {f : CNF Nat} {l : Literal Nat} (bad : rejects f l = true)
    {a : Nat → Bool} (model : f.eval a = true) : a l.1 = l.2 := by
  by_contra different
  have flip : a l.1 = !l.2 := by
    rcases l with ⟨v,b⟩
    change ¬ a v = b at different
    cases b <;> cases h : a v <;> simp_all
  have restricted : (f.restrict l.1 (!l.2)).eval a = true :=
    (CNF.eval_restrict_of_eq flip).trans model
  have abstract : (HornHull.binaryPart (f.restrict l.1 (!l.2))).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp restricted r (List.mem_filter.mp hr).1
  have binary := (TwoSAT.solve_eq_true_iff_mem _).mpr
    ⟨Obstruction.binary_width _,a,abstract⟩
  unfold rejects at bad
  rw [binary] at bad
  contradiction

def forced (f : CNF Nat) : Clause Nat :=
  (ConsequenceClosure.signedNames f.distinctVars).filter (rejects f)

theorem mem_forced {f : CNF Nat} {l : Literal Nat} : l ∈ forced f ↔
    l.1 ∈ f.distinctVars ∧ rejects f l = true := by
  rcases l with ⟨v,b⟩
  simp only [forced,List.mem_filter,ConsequenceClosure.signedNames_mem]

theorem forced_count (f : CNF Nat) : (forced f).length ≤ 2*f.numVars := by
  have bound := List.length_filter_le (rejects f) (ConsequenceClosure.signedNames f.distinctVars)
  have signed (xs : List Nat) : (ConsequenceClosure.signedNames xs).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      change ([(v,false),(v,true)] ++ ConsequenceClosure.signedNames vs).length = 2 * (vs.length+1)
      rw [List.length_append,ih]
      simp only [List.length_cons,List.length_nil]
      omega
  rw [signed,CNF.length_distinctVars] at bound
  exact bound

def restrict (f : CNF Nat) : CNF Nat := f.restrictList (forced f)

private theorem apply_same {pins : Clause Nat} {a : Nat → Bool} (agrees : ∀ l∈pins, a l.1 = l.2) :
    CNF.applyAssignList pins a = a := by
  induction pins with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.applyAssignList_cons,ih (fun v hv => agrees v (List.mem_cons_of_mem _ hv)),← agrees l List.mem_cons_self,
      Function.update_eq_self]

theorem model_survives {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) : (restrict f).eval a = true := by
  unfold restrict
  rw [CNF.eval_restrictList,apply_same]
  · exact model
  · exact fun l hl => rejects_sound (mem_forced.mp hl).2 model

theorem restrict_sat (f : CNF Nat) : (restrict f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨CNF.applyAssignList (forced f) a,(CNF.eval_restrictList f (forced f) a).symm.trans yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,model_survives yes⟩

theorem restrict_one_bits (f : CNF Nat) (l : Literal Nat) : Minimum.bits (f.restrict l.1 l.2) ≤ Minimum.bits f := by
  change (encList BatchBinary.encRow ((f.filter fun r => l ∉ r).map
    (List.filter (· ≠ (l.1,!l.2))))).length ≤ (encList BatchBinary.encRow f).length
  have rows := length_encList_map_le BatchBinary.encRow BatchBinary.encRow
    (l := f.filter (fun r => l ∉ r)) (f := List.filter (· ≠ (l.1,!l.2)))
    (fun _ _ => length_encList_sublist BatchBinary.encLit List.filter_sublist)
  exact rows.trans (length_encList_sublist BatchBinary.encRow List.filter_sublist)

theorem restrict_bits (f : CNF Nat) : Minimum.bits (restrict f) ≤ Minimum.bits f := by
  have all (pins : Clause Nat) (g : CNF Nat) : Minimum.bits (g.restrictList pins) ≤ Minimum.bits g := by
    induction pins generalizing g with
    | nil => exact le_rfl
    | cons l ls ih => exact (ih (g.restrict l.1 l.2)).trans (restrict_one_bits g l)
  exact all (forced f) f

theorem restrict_width {f : CNF Nat} (wide : ∀r∈f, r.length ≤ 3) : ∀r∈restrict f, r.length ≤ 3 := by
  have stays (pins : Clause Nat) (g : CNF Nat) (h : ∀r∈g, r.length ≤ 3) : ∀ r∈g.restrictList pins, r.length ≤ 3 := by
    induction pins generalizing g with
    | nil => exact h
    | cons l ls ih =>
      apply ih
      intro r used
      obtain ⟨source,seen,_,rfl⟩ := CNF.mem_restrict.mp used
      exact (List.length_filter_le ..).trans (h source seen)
  exact stays (forced f) f wide

private theorem vars_keep {f : CNF Nat} {v : Nat} (seen : v ∈ (restrict f).distinctVars) :
    v ∈ f.distinctVars ∧ v ∉ (forced f).map Prod.fst := by
  obtain ⟨active,omitted⟩ := Finset.mem_sdiff.mp ((CNF.vars_restrictList_subset f (forced f))
    (List.mem_toFinset.mpr (CNF.mem_distinctVars.mp seen)))
  exact ⟨CNF.mem_distinctVars.mpr (List.mem_toFinset.mp active),fun h => omitted (List.mem_toFinset.mpr h)⟩

theorem restrict_vars (f : CNF Nat) : (restrict f).distinctVars ⊆ f.distinctVars := fun _ h => (vars_keep h).1

theorem restrict_descends {f : CNF Nat} (pending : forced f ≠ []) : (restrict f).numVars < f.numVars := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil (forced f) pending
  have order : (restrict f).distinctVars.toFinset ⊆ f.distinctVars.toFinset := fun _ h =>
    List.mem_toFinset.mpr (restrict_vars f (List.mem_toFinset.mp h))
  have before : l.1 ∈ f.distinctVars.toFinset := List.mem_toFinset.mpr (mem_forced.mp hl).1
  have gone : l.1 ∉ (restrict f).distinctVars.toFinset := fun h =>
    (vars_keep (List.mem_toFinset.mp h)).2 (List.mem_map_of_mem hl)
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨order,fun h => gone (h.symm ▸ before)⟩)
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using strict

end CanonicalResidual.ProjectionWidth.RelativeBorder.ForcedBatch
