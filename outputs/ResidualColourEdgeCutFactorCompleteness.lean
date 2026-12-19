import ResidualColourEdgeCutFactorRun

namespace CanonicalResidual.ColourApexFold.EdgeCutFactor

open TwoPortProjection.Discovery (frame component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open CutFactor (prepare)

private theorem walk_reverse {es : List Edge} {u v : Nat} (w : Merge.Walk es u v) : Merge.Walk es v u := by
  induction w with
  | refl => exact .refl
  | @tail b c path e ih =>
    have back : Merge.Arc es c b := e.elim Or.inr Or.inl
    exact (Relation.ReflTransGen.single back).trans ih

theorem at_pair_complete {g : Graph} {cut : Cut} (valid : Valid g cut) : atPair g cut.1 ≠ none := by
  let off := frame (g,cut.1)
  obtain ⟨closed,adj,present,b,hb,miss⟩ := valid
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ present
  have inOff : a ∈ off.1 := TwoPortProjection.Discovery.mem_available.mpr
    ⟨closed.contained ha,fun h => closed.primaryOutside (h ▸ ha),fun h => closed.secondaryOutside (h ▸ ha)⟩
  intro noCut
  have noFrame : fromFrame ((g,cut.1),off) = none := by simpa only [atPair,adj,ite_true] using noCut
  cases head : off.1.head? with
  | none => exact (List.not_mem_nil ((List.head?_eq_none_iff.mp head) ▸ inOff))
  | some seed =>
    let r := component (off,seed)
    have h : (if off.1.any (fun v => !r.contains v) then some (cut.1,r) else none) = none :=
      by simpa only [fromFrame,head,Option.bind_some,r] using noFrame
    have reaches (v : Nat) (live : v ∈ off.1) : Merge.Walk off.2 seed v := by
      by_cases incl : v ∈ r
      · exact (mem_component.mp incl).2
      · have absent : (!r.contains v) = true := by simpa
        have any : off.1.any (fun x => !r.contains x) = true := List.any_eq_true.mpr ⟨v,live,absent⟩
        simp only [any,ite_true] at h
        contradiction
    have ab := (walk_reverse (reaches a inOff)).trans (reaches b hb)
    exact miss (TwoPortProjection.Discovery.component_in_enclosure (q := (g,cut.1)) closed ha
      (mem_component.mpr ⟨hb,ab⟩))

theorem locate_complete {g : Graph} {cut : Cut} (valid : Valid g cut) : locate g ≠ none := by
  intro no
  have closed := valid.1
  exact at_pair_complete valid (List.findSome?_eq_none_iff.mp no _ (TileScan.orderedCuts_complete
    closed.primary closed.secondary closed.distinct))

theorem no_cut_in_factor (g : Graph) {xs : List Nat} (used : xs ∈ factor g) :
    ∀ cut,¬ Valid (induce (prepare g) xs) cut := by
  have done := run_exhausts (g := prepare g) (List.nodup_dedup _) used
  exact fun _ valid => locate_complete valid done

end CanonicalResidual.ColourApexFold.EdgeCutFactor
