import ResidualFourCubeRecursiveSeparatorSummary

/-! The guard-variable count bounds the depth needed for a complete structural plan. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator

open Cslib.Logic.PL ProjectionWidth
open Guarded (Query)
open Unate (Phases)

theorem vars_le_of_rows {f g : CNF Nat} (sub : f ⊆ g) : f.numVars ≤ g.numVars := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
  exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,sub hr,b,hl⟩)

theorem piece_guard_subset {q : Query} {p : Phases} (listed : p ∈ ComponentFrames.parts q) :
    p.2 ⊆ q.2.1 := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp listed
  exact fun _ hr => (TwoTerminal.mem_local.mp hr).1

theorem guard_fewer_after_cut {p u : Phases} {v : Nat} (live : v ∈ p.2.vars)
    {b : Bool} (listed : u ∈ (Separator.after p v b).2) : u.2.numVars < p.2.numVars :=
  (vars_le_of_rows (piece_guard_subset (q := Separator.restricted p v b) listed)).trans_lt
    (CNF.numVars_restrict_lt (b := b) live)

private theorem transversal_no_names {f : CNF Nat} (zero : f.numVars = 0) :
    PackedCover.transversal f = [] := by
  have none : f.distinctVars = [] := List.length_eq_zero_iff.mp (by simpa only [CNF.length_distinctVars] using zero)
  cases h : PackedCover.transversal f with
  | nil => rfl
  | cons v rest =>
    have seen : v ∈ PackedCover.transversal f := by simp [h]
    have hv := (PackedCover.trim_sublist f (PackedCover.cover f)).subset seen
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    have there := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,PackedCover.pack_subset f hr,b,hl⟩)
    rw [none] at there
    exact (List.not_mem_nil there).elim

theorem room_of_no_guard_names (p : Phases) (zero : p.2.numVars = 0) :
    PackedCover.room (ComponentFrames.localInput p) = true := by
  change decide (2^(PackedCover.transversal p.2).length ≤ (p.2.length+2)^3) = true
  rw [transversal_no_names zero]
  apply decide_eq_true_eq.mpr
  simp only [List.length_nil,pow_zero]
  exact Nat.one_le_pow _ _ (by omega)

theorem discover_of_guard_count (k : Nat) (p : Phases) (bound : p.2.numVars ≤ k) :
    ∃ t,discover k p = some t := by
  induction k generalizing p with
  | zero => exact discovered_direct (room_of_no_guard_names p (by omega))
  | succ k ih =>
    by_cases z : p.2.numVars = 0
    · exact discovered_direct (room_of_no_guard_names p z)
    · have someName : p.2.distinctVars ≠ [] := by
        intro e
        have count := CNF.length_distinctVars p.2
        rw [e] at count
        exact z count.symm
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ someName
      have origin := CNF.mem_distinctVars.mp hv
      obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp origin
      have use : v ∈ (Component.union p).distinctVars :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ hr,s,hl⟩)
      have side (b : Bool) : complete (collect (discover k) (Separator.after p v b)) = true := by
        apply complete_iff.mpr
        intro u listed
        have lower := guard_fewer_after_cut origin listed
        exact ih u (by omega)
      exact discovered_of_cut use (side false) (side true)

theorem complete_at_guard_count (q : Query) :
    complete (assembled q.2.1.numVars q) = true := by
  apply complete_iff.mpr
  intro p hp
  exact discover_of_guard_count _ p (vars_le_of_rows (piece_guard_subset hp))

theorem ready_at_guard_count {q : Query} (thin : Context.Binary q.1)
    (wide : ∀ r ∈ q.2.1,r.length ≤ 3) : ready (q,assembled q.2.1.numVars q) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨(Context.widthCheck_exact _).mpr thin,Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr fun r hr => decide_eq_true_eq.mpr (wide r hr),complete_at_guard_count q⟩⟩

theorem guard_count_decides_holds {q : Query} (thin : Context.Binary q.1)
    (wide : ∀ r ∈ q.2.1,r.length ≤ 3) :
    checked q.2.1.numVars (prepared q.2.1.numVars (q,assembled q.2.1.numVars q),[]) = false ↔
      ∃ a : Nat → Bool, Guarded.Holds q a := by
  have exactness := checked_exact (ready_at_guard_count thin wide) []
  constructor
  · intro no
    by_contra missing
    have all (a : Nat → Bool) (has : Guarded.Holds q a) : Clause.eval a [] = true :=
      (missing ⟨a,has⟩).elim
    rw [exactness.mpr all] at no
    contradiction
  · rintro ⟨a,ha⟩
    apply Bool.eq_false_iff.mpr
    intro pass
    have notEmpty := exactness.mp pass a ha
    simp at notEmpty

end CanonicalResidual.FourCube.RecursiveSeparator
