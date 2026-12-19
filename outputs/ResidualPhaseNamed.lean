import ResidualPhaseProfileDecision

/-! Fixed-width representability is unchanged when finite coordinates receive injective names. -/
namespace CanonicalResidual.PhaseProfiles

open Cslib.Logic.PL

theorem named_width_iff {X : Type} [Fintype X] (names : X → Nat) (unique : Function.Injective names)
    (w : Nat) (small : (X → Bool) → Prop) (actual : (Nat → Bool) → Prop)
    (reads : ∀ a, small (a ∘ names) ↔ actual a) :
    WidthRepresentable w small ↔ WidthRepresentable w actual := by
  classical
  constructor
  · rintro ⟨g,wide,exactForm⟩
    let out : CNF Nat := g.map (List.map fun l => (names l.1,l.2))
    have evaluated (a : Nat → Bool) : out.eval a = g.eval (a ∘ names) := CNF.eval_relabel ..
    refine ⟨out,?_,fun a => ?_⟩
    · intro r hr
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      simpa using wide q hq
    · rw [evaluated]
      exact (exactForm _).trans (reads a)
  · rintro ⟨g,wide,exactForm⟩
    apply (exact_width_iff_closed w small).mpr
    intro a closed
    let find (v : Nat) : Option X := if h : ∃ x, names x = v then some h.choose else none
    let extend (b : X → Bool) (v : Nat) := (find v).elim false b
    have onName (b : X → Bool) : extend b ∘ names = b := by
      funext x
      have hit : ∃ y, names y = names x := ⟨x,rfl⟩
      have eq := unique hit.choose_spec
      simp only [Function.comp_apply,extend,find,dite_eq_left hit,Option.elim_some,eq]
    have equivalence (b : X → Bool) : g.eval (extend b) = true ↔ small b := by
      exact (exactForm _).trans (by simpa only [onName] using (reads (extend b)).symm)
    apply (equivalence a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    let used := (r.filterMap (find ∘ Prod.fst)).toFinset
    have count : used.card ≤ w :=
      (List.toFinset_card_le _).trans ((List.length_filterMap_le ..).trans (wide r hr))
    obtain ⟨b,hb,agree⟩ := closed used count
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp ((equivalence b).mpr hb) r hr)
    have same : extend b l.1 = extend a l.1 := by
      cases hit : find l.1 with
      | none => simp [extend,hit]
      | some x =>
        have member : x ∈ used := List.mem_toFinset.mpr
          (List.mem_filterMap.mpr ⟨l,hl,hit⟩)
        simpa [extend,hit] using agree x member
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,same.symm.trans yes⟩

end CanonicalResidual.PhaseProfiles

#print axioms CanonicalResidual.PhaseProfiles.named_width_iff
