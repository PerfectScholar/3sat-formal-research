import ResidualColourCutFactorRun

namespace CanonicalResidual.ColourApexFold.CutFactor

open TwoPortProjection.Discovery (component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

private theorem walk_reverse {es : List Edge} {u v : Nat} (w : Merge.Walk es u v) : Merge.Walk es v u := by
  induction w with
  | refl => exact .refl
  | @tail b c path e ih =>
    have back : Merge.Arc es c b := e.elim Or.inr Or.inl
    exact (Relation.ReflTransGen.single back).trans ih

theorem at_port_complete {g : Graph} {cut : Cut} (valid : Valid g cut) :
    atPort g cut.1 ≠ none := by
  let off := OnePortPeel.frame g (some cut.1)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ valid.1.nonempty
  obtain ⟨b,hb,other,missed⟩ := valid.2
  obtain ⟨portLive,portOutside⟩ := valid.1.outside cut.1 rfl
  have fromA : a ∈ off.1 := OnePortPeel.mem_available.mpr ⟨valid.1.contained ha,fun eq =>
    portOutside ((Option.some.inj eq).symm ▸ ha)⟩
  have fromB : b ∈ off.1 := OnePortPeel.mem_available.mpr ⟨hb,fun eq => other (Option.some.inj eq).symm⟩
  intro noneFound
  change (off.1.head?.bind fun seed => let r := component (off,seed);
    if off.1.any (fun v => !r.contains v) then some (cut.1,r) else none) = none at noneFound
  cases first : off.1.head? with
  | none =>
    have nil : off.1 = [] := List.head?_eq_none_iff.mp first
    rw [nil] at fromA
    exact List.not_mem_nil fromA
  | some seed =>
    let r := component (off,seed)
    have answer : (if off.1.any (fun v => !r.contains v) then some (cut.1,r) else none) = none := by
      simpa only [first,Option.bind_some,r] using noneFound
    have noOut : (off.1.any (fun v => !r.contains v)) = false := by
      cases value : off.1.any (fun v => !r.contains v)
      · rfl
      · simp only [value,ite_true] at answer
        contradiction
    have reaches (x : Nat) (live : x ∈ off.1) : Merge.Walk off.2 seed x := by
      have notMiss : (!r.contains x) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have clash : (off.1.any (fun v => !r.contains v)) = true :=
          List.any_eq_true.mpr ⟨x,live,yes⟩
        rw [noOut] at clash
        contradiction
      have accepted : r.contains x = true := by
        cases hx : r.contains x with
        | false => rw [hx] at notMiss; contradiction
        | true => rfl
      have incl : x ∈ r := List.contains_iff_mem.mp accepted
      exact (mem_component.mp incl).2
    have walk := (walk_reverse (reaches a fromA)).trans (reaches b fromB)
    exact missed (OnePortPeel.component_inside valid.1 ha (mem_component.mpr ⟨fromB,walk⟩))

theorem locate_complete {g : Graph} {cut : Cut} (valid : Valid g cut) : locate g ≠ none := by
  intro noneFound
  have listed := (valid.1.outside cut.1 rfl).1
  exact at_port_complete valid (List.findSome?_eq_none_iff.mp noneFound cut.1 listed)

theorem no_cut_in_factor (g : Graph) {xs : List Nat} (used : xs ∈ factor g) :
    ∀ cut,¬ Valid (induce (prepare g) xs) cut := by
  intro cut valid
  exact locate_complete valid (run_exhausts (List.nodup_dedup _) used)

end CanonicalResidual.ColourApexFold.CutFactor
