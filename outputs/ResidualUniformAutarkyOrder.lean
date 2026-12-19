import ResidualUniformAutarky

/-! Fixed subformulas survive every safe uniform deletion. -/
namespace CanonicalResidual.UniformAutarky

open Cslib.Logic.PL AutarkyWidth

theorem erase_keeps_fixed {f g : CNF Nat} {allowed : List Nat} {b : Bool}
    (sub : g.Sublist f) (fixed : step g b = g)
    (safe : Autarky f allowed.toFinset (fun _ => b)) :
    g.Sublist (erase allowed f) := by
  let active := allowed.toFinset ∩ g.vars.toFinset
  have relative : Autarky g active (fun _ => b) := by
    intro r hr touched
    obtain ⟨l,hl,uses⟩ := touched
    obtain ⟨q,hq,selected,hit⟩ := safe r (sub.subset hr) ⟨l,hl,(Finset.mem_inter.mp uses).1⟩
    have occurs : q.1 ∈ g.vars := CNF.mem_vars.mpr ⟨r,hr,q.2,hq⟩
    exact ⟨q,hq,Finset.mem_inter.mpr ⟨selected,List.mem_toFinset.mpr occurs⟩,hit⟩
  have contained : active ⊆ (greatest g b).toFinset :=
    greatest_contains relative Finset.inter_subset_right
  have empty : (greatest g b).toFinset = ∅ := (step_eq_iff_empty ..).mp fixed
  have survives : g.filter (fun r => !touches allowed r) = g := by
    apply List.filter_eq_self.mpr
    intro r hr
    cases affected : touches allowed r
    · rfl
    · obtain ⟨q,hq,sel⟩ := (touches_iff ..).mp affected
      have live : q.1 ∈ g.vars := CNF.mem_vars.mpr ⟨r,hr,q.2,hq⟩
      have impossible := contained (Finset.mem_inter.mpr ⟨sel,List.mem_toFinset.mpr live⟩)
      rw [empty] at impossible
      exact (Finset.notMem_empty _ impossible).elim
  have filtered := sub.filter (fun r => !touches allowed r)
  rw [survives] at filtered
  exact filtered

theorem greatest_fixed_sublist {f g : CNF Nat} (sub : g.Sublist f)
    (positive : step g true = g) (negative : step g false = g) :
    g.Sublist (prepare f) := by
  have all (n : Nat) : g.Sublist (round^[n] f) := by
    induction n with
    | zero => exact sub
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact erase_keeps_fixed (erase_keeps_fixed ih positive (greatest_sound _ true))
        negative (greatest_sound _ false)
  exact all _

end CanonicalResidual.UniformAutarky

#print axioms CanonicalResidual.UniformAutarky.greatest_fixed_sublist
