import ResidualColourIntervalTileRun
import ResidualColourIntervalTilePadding
import ResidualColourOnePortPeelAttachment

namespace CanonicalResidual.ColourApexFold.IntervalTile

open SquareParityPadding (Scoped Loopless original)

private theorem full_member {h : Graph} {s j : Nat} (whole : full h s = true) (small : j < 21) :
    s+j ∈ region h s :=
  mem_region.mpr ⟨List.contains_iff_mem.mp (List.all_eq_true.mp whole _ (List.mem_range.mpr small)),
    by omega,by omega⟩

private theorem full_edge {h : Graph} {s a b : Nat} {p : Ports} (valid : Valid h s p)
    (complete : full h s = true) (ha : a < 21) (hb : b < 21)
    (edge : adjacent LargeGirthPadding.fragment (a+1) (b+1) = true) : adjacent h (s+a) (s+b) = true := by
  have ra := full_member complete ha
  have rb := full_member complete hb
  have reencode {j : Nat} (r : s+j ∈ region h s) : code s p (s+j) = j+1 := by
    rw [code_private valid r]
    omega
  have localLink := matched_link valid (List.mem_append_right _ ra) (List.mem_append_right _ rb) (.inl ra)
  rw [reencode ra,reencode rb] at localLink
  exact localLink.trans edge

private theorem raw_private_block {g : Graph} (scope : Scoped g) {a b : Nat} (ha : ApexLift.bound g ≤ a)
    (hb : ApexLift.bound g ≤ b) (link : adjacent (LargeGirthPadding.pad g) a b = true) :
    ∃ i < g.2.length, (LargeGirthPadding.offset g i ≤ a ∧ a < LargeGirthPadding.offset g i+21) ∧
      (LargeGirthPadding.offset g i ≤ b ∧ b < LargeGirthPadding.offset g i+21) := by
  obtain ⟨i,hi,u,v,hu,hv,_,aEq,bEq⟩ := LargeGirthPadding.link_cases link
  obtain ⟨uPos,uSmall⟩ := (LargeGirthPadding.image_high_iff scope hi hu).mp (aEq ▸ ha)
  obtain ⟨vPos,vSmall⟩ := (LargeGirthPadding.image_high_iff scope hi hv).mp (bEq ▸ hb)
  rw [LargeGirthPadding.image_private uPos uSmall] at aEq
  rw [LargeGirthPadding.image_private vPos vSmall] at bEq
  exact ⟨i,hi,⟨by omega,by omega⟩,by omega,by omega⟩

theorem full_matches_align {g h : Graph} {s : Nat} {p : Ports} (scope : Scoped g) (track : Tracks g h)
    (high : ApexLift.bound g ≤ s) (valid : Valid h s p) (complete : full h s = true) :
    ∃ i < g.2.length,s = LargeGirthPadding.offset g i := by
  have actual {a b : Nat} (ha : a < 21) (hb : b < 21)
      (edge : adjacent LargeGirthPadding.fragment (a+1) (b+1) = true) :
      adjacent (LargeGirthPadding.pad g) (s+a) (s+b) = true := by
    have aL := (mem_region.mp (full_member complete ha)).1
    have bL := (mem_region.mp (full_member complete hb)).1
    have transport := track.privateEdges _ aL _ bL (.inl (by omega))
    exact transport.symm.trans (full_edge valid complete ha hb edge)
  have e18 : adjacent LargeGirthPadding.fragment (0+1) (7+1) = true := by decide +kernel
  have e321 : adjacent LargeGirthPadding.fragment (2+1) (20+1) = true := by decide +kernel
  obtain ⟨i,hi,⟨il,iu⟩,⟨il',iu'⟩⟩ := raw_private_block scope (a := s+0) (b := s+7)
    (by omega) (by omega) (actual (by decide) (by decide) e18)
  obtain ⟨j,hj,⟨jl,ju⟩,⟨jl',ju'⟩⟩ := raw_private_block scope (a := s+2) (b := s+20)
    (by omega) (by omega) (actual (by decide) (by decide) e321)
  have aligned : i = j := by
    simp only [LargeGirthPadding.offset] at il iu il' iu' jl ju jl' ju'
    omega
  subst j
  exact ⟨i,hi,by omega⟩

theorem closing_uses_source_names {g h : Graph} {s : Nat} {p : Ports} {e : Edge}
    (scope : Scoped g) (track : Tracks g h) (high : ApexLift.bound g ≤ s)
    (found : locate h = some (s,p)) (put : closing h s p = some e) :
    e.1 < ApexLift.bound g ∧ e.2 < ApexLift.bound g := by
  obtain ⟨complete,first,last⟩ := closing_some put
  obtain ⟨i,hi,aligned⟩ := full_matches_align scope track high (locate_sound found) complete
  have boundaryNames := locate_boundary found
  have source {y : Nat} (used : y ∈ ends p) : y < ApexLift.bound g := by
    have ⟨lo,hi'⟩ := LargeGirthPadding.original_bound scope hi
    have real : y ∈ boundary h (region h (LargeGirthPadding.offset g i)) :=
      aligned ▸ boundaryNames.mem_iff.mp used
    rcases tracked_boundary scope track hi real with eq | eq
    · exact eq.symm ▸ lo
    · exact eq.symm ▸ hi'
  exact ⟨source (by simp [ends,first]),source (by simp [ends,last])⟩

private theorem added_old_edge {h g : Graph} {a b : Nat} {e : Edge}
    (oldLeft : e.1 < ApexLift.bound g) (oldRight : e.2 < ApexLift.bound g)
    (high : ApexLift.bound g ≤ a ∨ ApexLift.bound g ≤ b) :
    adjacent (PairQuotient.addEdge h e) a b = adjacent h a b := by
  have noAB : (a,b) ≠ e := by
    intro eq
    obtain ⟨first,last⟩ := Prod.mk.inj eq
    rcases high with h | h <;> omega
  have noBA : (b,a) ≠ e := by
    intro eq
    obtain ⟨first,last⟩ := Prod.mk.inj eq
    rcases high with h | h <;> omega
  exact Bool.eq_iff_iff.mpr (by simp only [adjacent_iff,PairQuotient.addEdge,List.mem_cons,noAB,noBA,false_or])

theorem step_tracks {g h : Graph} (scope : Scoped g) (loopless : Loopless g) (track : Tracks g h) :
    Tracks g (step h) := by
  have subset := (step_names h).subset
  refine ⟨fun x hx => track.names (subset hx),?_⟩
  intro a ha b hb high
  have aLive := subset ha
  have bLive := subset hb
  have preserved := track.privateEdges a aLive b bLive high
  cases found : locate h with
  | none => simpa [step,found] using preserved
  | some choice =>
    obtain ⟨s,p⟩ := choice
    have startHigh : ApexLift.bound g ≤ s := by
      have source (x : Nat) (live : x ∈ h.1) (privateX : ApexLift.bound g ≤ x) :=
        tracked_offer_from_private scope loopless track live privateX
      obtain ⟨t,q,found',bound⟩ := high.elim (source a aLive) (source b bLive)
      have equal := (Prod.mk.inj (Option.some.inj (found.symm.trans found'))).1
      exact equal.symm ▸ bound
    let outside := TwoPortProjection.exterior h (region h s)
    have insideA : a ∈ outside.1 := by
      change a ∈ h.1.filter (fun x => !(region h s).contains x)
      simpa only [step,found,Option.elim,output_names] using ha
    have insideB : b ∈ outside.1 := by
      change b ∈ h.1.filter (fun x => !(region h s).contains x)
      simpa only [step,found,Option.elim,output_names] using hb
    have induced : adjacent outside a b = adjacent h a b := induced_adjacent insideA insideB
    have keep : adjacent (output h s p) a b = adjacent outside a b := by
      unfold output
      cases closingEdge : closing h s p with
      | none => exact PairQuotient.normalize_adjacent insideA insideB
      | some e =>
        have oldEnds := closing_uses_source_names scope track startHigh found closingEdge
        have normal := PairQuotient.normalize_adjacent (g := PairQuotient.addEdge outside e) insideA insideB
        exact normal.trans (added_old_edge oldEnds.1 oldEnds.2 high)
    simpa only [step,found,Option.elim] using keep.trans (induced.trans preserved)

theorem run_tracks {g h : Graph} (scope : Scoped g) (loopless : Loopless g) (track : Tracks g h) : Tracks g (run h) := by
  have norm : Tracks g (PairQuotient.normalize h) := ⟨track.names,fun a ha b hb high =>
    (PairQuotient.normalize_adjacent (g := h) ha hb).trans (track.privateEdges a ha b hb high)⟩
  have iterate (n : Nat) : Tracks g (step^[n] (PairQuotient.normalize h)) := by
    induction n with
    | zero => exact norm
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_tracks scope loopless ih
  exact iterate _

theorem run_clears_private {g h : Graph} (scope : Scoped g) (loopless : Loopless g) (track : Tracks g h) :
    (run h).1 ⊆ g.1 := by
  intro x used
  have after := run_tracks scope loopless track
  rcases List.mem_append.mp (after.names used) with old | padded
  · exact old
  · have high : ApexLift.bound g ≤ x := by
      obtain ⟨i,_,names⟩ := List.mem_flatMap.mp padded
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp names
      simp only [LargeGirthPadding.offset]
      omega
    obtain ⟨t,p,found,_⟩ := tracked_offer_from_private scope loopless after used high
    rw [(step_same_iff _).mp (run_fixed h)] at found
    contradiction

theorem replay_recovers_source_names (degreeCap : Nat) (g : DegreeAttachment.InputGraph) :
    let out := run (OnePortPeel.run (DegreeAttachment.embed degreeCap g))
    out.1 ⊆ (SquareParityPadding.fromStandard g).1 ∧
      (Colourable out 3 ↔ g ∈ Cslib.Complexity.ThreeColoring) := by
  let h := OnePortPeel.run (DegreeAttachment.embed degreeCap g)
  obtain ⟨names,adj,answer⟩ := OnePortPeel.normalized_attachment_residual (DegreeAttachment.base_scoped g) (degreeCap+2)
  have tracked : Tracks (SquareParityPadding.fromStandard g) h := ⟨names,fun a ha b hb _ => adj a ha b hb⟩
  exact ⟨run_clears_private (SquareParityPadding.fromStandard_scoped g) (SquareParityPadding.fromStandard_loopless g) tracked,
    (run_exact h).trans (answer.trans (DegreeAttachment.base_exact g))⟩

end CanonicalResidual.ColourApexFold.IntervalTile
