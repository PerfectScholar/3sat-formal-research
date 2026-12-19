import ResidualCriticalClauseMass

/-! Clause and auxiliary lower bounds for exact 3-CNF representations of a disjunction. -/
namespace CanonicalResidual.WideAuxiliary.CriticalCore

open Cslib.Logic.PL

def inner (aux : Finset Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => l.1 ∈ aux)

def outer (aux : Finset Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => l.1 ∉ aux)

def active (f : CNF Nat) (aux : Finset Nat) (a : Nat → Bool) : CNF Nat :=
  f.filter (fun r => !Clause.eval a (outer aux r))

def restrictOuter (f : CNF Nat) (aux : Finset Nat) (a : Nat → Bool) : CNF Nat := (active f aux a).map (inner aux)

private theorem active_off {f : CNF Nat} {aux : Finset Nat} {a : Nat → Bool} {r : Clause Nat}
    (on : r ∈ active f aux a) : Clause.eval a (outer aux r) = false := by
  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp on).2

theorem restrictOuter_exact (f : CNF Nat) (aux : Finset Nat) (a : Nat → Bool) :
    (restrictOuter f aux a).Satisfiable ↔ ExtendsBy f aux a := by
  classical
  constructor
  · rintro ⟨c,yes⟩
    let b (v : Nat) := if v ∈ aux then c v else a v
    refine ⟨b,fun v off => by simp [b,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    apply (Clause.eval_eq_true_iff ..).mpr
    cases off : Clause.eval a (outer aux r)
    · have included : r ∈ active f aux a := List.mem_filter.mpr ⟨used,by simp [off]⟩
      have kept : inner aux r ∈ restrictOuter f aux a := List.mem_map_of_mem included
      obtain ⟨l,seen,works⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes _ kept)
      obtain ⟨inR,privateLit⟩ := List.mem_filter.mp seen
      have inside : l.1 ∈ aux := of_decide_eq_true privateLit
      exact ⟨l,inR,by simpa [b,inside] using works⟩
    · obtain ⟨l,seen,works⟩ := (Clause.eval_eq_true_iff ..).mp off
      obtain ⟨inR,publicLit⟩ := List.mem_filter.mp seen
      have free : l.1 ∉ aux := of_decide_eq_true publicLit
      exact ⟨l,inR,by simpa [b,free] using works⟩
  · rintro ⟨b,agrees,yes⟩
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro s present
    obtain ⟨r,tag,rfl⟩ := List.mem_map.mp present
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp tag).1)
    by_cases inside : l.1 ∈ aux
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨used,decide_eq_true inside⟩,on⟩
    · have impossible : Clause.eval a (outer aux r) = true := (Clause.eval_eq_true_iff ..).mpr
        ⟨l,List.mem_filter.mpr ⟨used,decide_eq_true inside⟩,(agrees _ inside).symm.trans on⟩
      simp [active_off tag] at impossible

theorem critical_boundary {f : CNF Nat} {aux : Finset Nat} {target : Clause Nat}
    (exact : Represents f aux target) {a : Nat → Bool} (off : Clause.eval a target ≠ true) :
    ∃ raw : CNF Nat, raw.Sublist f ∧ Critical (raw.map (inner aux)) ∧ target ⊆ (raw.map (outer aux)).flatten := by
  have bad : ¬ (restrictOuter f aux a).Satisfiable := fun yes => off ((exact a).mp ((restrictOuter_exact ..).mp yes))
  obtain ⟨cut,sub,crit⟩ := exists_core bad
  obtain ⟨raw,selection,rfl⟩ := List.sublist_map_iff.mp sub
  have source : raw.Sublist f := selection.trans (List.filter_sublist ..)
  refine ⟨raw,source,crit,?_⟩
  intro l here
  let changed := Function.update a l.1 l.2
  have yes : Clause.eval changed target = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,here,by simp [changed]⟩
  obtain ⟨b,agrees,model⟩ := (exact changed).mpr yes
  by_contra missing
  apply crit.unsat
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c selected
  obtain ⟨r,inRaw,rfl⟩ := List.mem_map.mp selected
  obtain ⟨m,inR,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r (source.subset inRaw))
  by_cases internal : m.1 ∈ aux
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨m,List.mem_filter.mpr ⟨inR,decide_eq_true internal⟩,on⟩
  · have visible : m ∈ outer aux r := List.mem_filter.mpr ⟨inR,decide_eq_true internal⟩
    have atChanged : changed m.1 = m.2 := (agrees _ internal).symm.trans on
    have sameName : m.1 = l.1 := by
      by_contra diff
      have original : a m.1 = m.2 := (Function.update_of_ne diff ..).symm.trans atChanged
      have impossible : Clause.eval a (outer aux r) = true := (Clause.eval_eq_true_iff ..).mpr ⟨m,visible,original⟩
      simp [active_off (selection.subset inRaw)] at impossible
    have sign : l.2 = m.2 := by simpa [changed,sameName] using atChanged
    have eq : m = l := Prod.ext sameName sign.symm
    exact (missing (List.mem_flatten.mpr ⟨outer aux r,List.mem_map_of_mem inRaw,eq ▸ visible⟩)).elim

private theorem mass_parts (aux : Finset Nat) (f : CNF Nat) :
    mass (f.map (inner aux)) + mass (f.map (outer aux)) = mass f := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have partition := (List.filter_append_perm (fun l : Literal Nat => decide (l.1 ∈ aux)) r).length_eq
    have whole : (inner aux r).length + (outer aux r).length = r.length := by
      rw [inner,outer]
      simpa only [List.length_append,decide_not] using partition
    simp only [mass,List.map_cons,List.flatten_cons,List.length_append] at ih ⊢
    omega

private theorem source_mass {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) : mass f ≤ 3 * f.length := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun t used => width t (List.mem_cons_of_mem _ used))
    have top := width r List.mem_cons_self
    simp only [mass,List.flatten_cons,List.length_append,List.length_cons] at tail ⊢
    omega

private theorem names_from_aux (aux : Finset Nat) (f : CNF Nat) : (CNF.vars (f.map (inner aux))).toFinset ⊆ aux := by
  intro v used
  obtain ⟨c,inc,s,found⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp used)
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp inc
  exact of_decide_eq_true (List.mem_filter.mp found).2

theorem clause_count_lower {f : CNF Nat} {aux : Finset Nat} {target : Clause Nat} {a : Nat → Bool}
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux target) (distinct : target.Nodup)
    (rejects : Clause.eval a target ≠ true) : target.length ≤ f.length + 2 := by
  obtain ⟨raw,kept,crit,exposed⟩ := critical_boundary exact rejects
  have source := source_mass (f := raw) (fun r used => width r (kept.subset used))
  have inside := crit.mass_lower
  have split := mass_parts aux raw
  have outside : target.length ≤ mass (raw.map (outer aux)) := distinct.length_le_of_subset exposed
  have size := kept.length_le
  rw [List.length_map] at inside
  omega

theorem small_clause_count_forces_aux {f : CNF Nat} {aux : Finset Nat} {target : Clause Nat} {a : Nat → Bool}
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux target) (distinct : target.Nodup)
    (rejects : Clause.eval a target ≠ true) (small : f.length < target.length) : target.length ≤ aux.card + 3 := by
  obtain ⟨raw,kept,crit,exposed⟩ := critical_boundary exact rejects
  have source := source_mass (f := raw) (fun r used => width r (kept.subset used))
  have inside := crit.mass_lower
  have split := mass_parts aux raw
  have outside : target.length ≤ mass (raw.map (outer aux)) := distinct.length_le_of_subset exposed
  have size := kept.length_le
  have tight : mass (raw.map (inner aux)) < 2 * (raw.map (inner aux)).length := by
    rw [List.length_map]
    omega
  have names := crit.tight_support tight
  have bound := Finset.card_le_card (names_from_aux aux raw)
  rw [List.length_map] at inside names
  omega

theorem six_clause_count {f : CNF Nat} {aux : Finset Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (exact : Represents f aux ComplementaryTriple.Boundary.wideClause) : 4 ≤ f.length := by
  have limit := clause_count_lower (a := fun _ => false) width exact (by decide) (by decide)
  change 6 ≤ f.length + 2 at limit
  omega

theorem five_clause_count {f : CNF Nat} {aux : Finset Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (exact : Represents f aux fiveClause) : 3 ≤ f.length := by
  have limit := clause_count_lower (a := fun _ => false) width exact (by decide) (by decide)
  change 5 ≤ f.length + 2 at limit
  omega

end CanonicalResidual.WideAuxiliary.CriticalCore

#print axioms CanonicalResidual.WideAuxiliary.CriticalCore.clause_count_lower
#print axioms CanonicalResidual.WideAuxiliary.CriticalCore.small_clause_count_forces_aux
#print axioms CanonicalResidual.WideAuxiliary.CriticalCore.six_clause_count
