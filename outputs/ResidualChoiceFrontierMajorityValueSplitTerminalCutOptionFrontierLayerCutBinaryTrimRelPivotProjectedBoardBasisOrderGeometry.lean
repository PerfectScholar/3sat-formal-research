import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBoardBasisOrder
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegions

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BoardBasis.OrderEffect

open SignedSharing (Form Triple)
open Cslib.Logic.PL
open Ports (Ends Names)

set_option maxHeartbeats 600000
attribute [local irreducible] MixedRegion.pick Ports.parts Ports.flood BinaryBasis.reduce

theorem pick_of_isolation {s : State} {p : Ends} {owned : Names} {limit : Nat}
    (valid : IncidentEquality.LinearImage.IsolatedNames (MixedRegion.geometry s,p) p (· ∈ owned))
    (offered : p ∈ RegionPeel.portPairs (Projected.keys s)) (count : owned.length ≤ limit)
    {x : Nat} (named : x ∈ Pivot.names s.2) (privateX : x ∈ owned) :
    (MixedRegion.pick limit s).isSome = true := by
  obtain ⟨row,old,hit⟩ := List.mem_flatMap.mp named
  have quoted := valid.offPorts x privateX
  have available : x ∈ Ports.interiorNames (MixedRegion.geometry s) p := Ports.mem_interiorNames.mpr
    ⟨List.mem_flatMap.mpr ⟨row,List.mem_append_left _ old,hit⟩,quoted.1,quoted.2⟩
  let inside := Ports.flood (Ports.interiorGraph (MixedRegion.geometry s) p)
    (Ports.interiorNames (MixedRegion.geometry s) p) x
  have member : inside ∈ Ports.parts (MixedRegion.geometry s) p := Ports.parts_exact.mpr ⟨x,available,rfl⟩
  have scope : inside ⊆ owned := valid.flood_subset privateX
  have active : x ∈ inside := Ports.flood_exact.mpr ⟨available,.refl⟩
  have localR : row ∈ Ports.body s.2 inside := List.mem_filter.mpr
    ⟨old,(Ports.touches_exact ..).mpr ⟨x,hit,active⟩⟩
  let keys := MixedRegion.rawKeys (Ports.body s.2 inside) inside
  have keysSub : keys ⊆ owned := fun _ used => scope (List.contains_iff_mem.mp (List.mem_filter.mp used).2)
  have unique : keys.Nodup := List.filter_sublist.nodup (List.nodup_dedup _)
  have small := (unique.length_le_of_subset keysSub).trans count
  have hasRow : Ports.body s.2 inside ≠ [] := by
    intro none
    rw [none] at localR
    exact List.not_mem_nil localR
  have qualifies : MixedRegion.qualifies limit s p inside = true :=
    Bool.and_eq_true_iff.mpr ⟨by change !(Ports.body s.2 inside).isEmpty = true; simpa using hasRow,decide_eq_true small⟩
  cases chosen : MixedRegion.pick limit s with
  | some x => rfl
  | none =>
    unfold MixedRegion.pick at chosen
    have miss := List.findSome?_eq_none_iff.mp chosen p offered
    unfold MixedRegion.pairPick at miss
    cases h : (Ports.parts (MixedRegion.geometry s) p).find? (MixedRegion.qualifies limit s p)
    · exact (List.find?_eq_none.mp h _ member qualifies).elim
    · simp [h] at miss

private theorem grouped_cut_certificate :
    IncidentEquality.LinearImage.IsolatedNames
      (MixedRegion.geometry groupedState,(2,5)) (2,5) (· ∈ ([0,1] : Names)) := by
  refine ⟨?_,?_,?_⟩
  · exact show ∀ x ∈ ([0,1] : Names), x ≠ (2 : Nat) ∧ x ≠ (5 : Nat) from by decide
  · exact show ∀ x ∈ ([0,1] : Names), x ≠ (2 : Nat) ∧ x ≠ (5 : Nat) from by decide
  · exact show ∀ r ∈ MixedRegion.geometry groupedState,∀ x ∈ Pivot.rowNames r,x ∈ ([0,1] : Names) →
      ∀ y ∈ Pivot.rowNames r,y ∈ ([0,1] : Names) ∨ y = 2 ∨ y = 5 from by decide +kernel

theorem grouped_recognizes : (MixedRegion.pick 2 groupedState).isSome = true := by
  have onKey (x : Nat) (h : x ∈ Pivot.names raw) : x ∈ Projected.keys groupedState :=
    List.mem_dedup.mpr (List.mem_append_right _ h)
  exact pick_of_isolation grouped_cut_certificate
    (RegionPeel.portPairs_exact.mpr ⟨onKey 2 (by decide),onKey 5 (by decide)⟩)
    (by decide) (x := 0) (show (0 : Nat) ∈ Pivot.names raw from by decide) (by decide)

private theorem match_survives (p : Ends) :
    ∃ x < 3,x ≠ p.1 ∧ x ≠ p.2 ∧ x+3 ≠ p.1 ∧ x+3 ≠ p.2 := by
  have residue : ∃ i < 3,i ≠ p.1 % 3 ∧ i ≠ p.2 % 3 := by
    by_cases h₀ : (0 : Nat) ≠ p.1 % 3 ∧ (0 : Nat) ≠ p.2 % 3
    · exact ⟨0,by decide,h₀⟩
    by_cases h₁ : (1 : Nat) ≠ p.1 % 3 ∧ (1 : Nat) ≠ p.2 % 3
    · exact ⟨1,by decide,h₁⟩
    exact ⟨2,by decide,by omega⟩
  obtain ⟨i,small,hi,hj⟩ := residue
  exact ⟨i,small,by omega,by omega,by omega,by omega⟩

private theorem raw_left {x : Nat} (small : x < 3) : x ∈ Pivot.rowNames (0,1,2) := by
  simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem raw_right {x : Nat} (lo : 3 ≤ x) (hi : x < 6) : x ∈ Pivot.rowNames (3,4,5) := by
  simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem left_row : ((0,1,2) : Triple) ∈ raw := by decide
private theorem right_row : ((3,4,5) : Triple) ∈ raw := by decide

private theorem cross_listed {i : Nat} (small : i < 3) : arc i (i+3) ∈ alternating := by
  interval_cases i <;> decide

private theorem through_matching {p : Ends} {inside : Names}
    (part : inside ∈ Ports.parts (MixedRegion.geometry alternatingState) p)
    (nonempty : Ports.body raw inside ≠ []) :
    ((0,1,2) : Triple) ∈ Ports.body raw inside ∧ ((3,4,5) : Triple) ∈ Ports.body raw inside := by
  obtain ⟨v,small,lo₁,lo₂,hi₁,hi₂⟩ := match_survives p
  have keep (x : Nat) (l : x ≠ p.1) (r : x ≠ p.2) :
      (x ∈ inside ∨ x = p.1 ∨ x = p.2) → x ∈ inside :=
    fun h => h.resolve_right (fun no => no.elim l r)
  have portal (x : Nat) (l : x ≠ p.1) (r : x ≠ p.2) : x ∉ MixedRegion.ports p :=
    fun used => ((MixedRegion.ports_exact ..).mp used).elim l r
  have useFirst : v ∈ Pivot.rowNames (0,1,2) := raw_left small
  have useSecond : v+3 ∈ Pivot.rowNames (3,4,5) := raw_right (by omega) (by omega)
  have exchange : (((0,1,2) : Triple) ∈ Ports.body raw inside) ↔
      (((3,4,5) : Triple) ∈ Ports.body raw inside) := by
    constructor
    · intro left
      have vIn := keep v lo₁ lo₂ (MixedRegion.raw_closed part _ left v useFirst)
      have bond : arc v (v+3) ∈ MixedRegion.localBoard alternatingState inside :=
        List.mem_filter.mpr ⟨cross_listed small,(MixedRegion.sees_exact ..).mpr ⟨(v,false),by simp [arc],vIn⟩⟩
      have wIn := (MixedRegion.board_closed part bond (l := (v+3,true)) (by simp [arc])).resolve_right
        (portal (v+3) hi₁ hi₂)
      exact List.mem_filter.mpr ⟨right_row,(Ports.touches_exact ..).mpr ⟨v+3,useSecond,wIn⟩⟩
    · intro right
      have wIn := keep (v+3) hi₁ hi₂ (MixedRegion.raw_closed part _ right (v+3) useSecond)
      have bond : arc v (v+3) ∈ MixedRegion.localBoard alternatingState inside :=
        List.mem_filter.mpr ⟨cross_listed small,(MixedRegion.sees_exact ..).mpr ⟨(v+3,true),by simp [arc],wIn⟩⟩
      have vIn := (MixedRegion.board_closed part bond (l := (v,false)) (by simp [arc])).resolve_right
        (portal v lo₁ lo₂)
      exact List.mem_filter.mpr ⟨left_row,(Ports.touches_exact ..).mpr ⟨v,useFirst,vIn⟩⟩
  obtain ⟨someRow,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  have original : someRow ∈ ([(0,1,2),(3,4,5)] : Form) := (List.mem_filter.mp used).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at original
  rcases original with rfl | rfl
  · exact ⟨used,exchange.mp used⟩
  · exact ⟨exchange.mpr used,used⟩

theorem alternating_refuses : MixedRegion.pick 2 alternatingState = none := by
  cases result : MixedRegion.pick 2 alternatingState with
  | none => rfl
  | some hit =>
    obtain ⟨p,inside⟩ := hit
    obtain ⟨part,nonempty,small⟩ := MixedRegion.pick_spec result
    have both := through_matching part nonempty
    let keys := (MixedRegion.packet alternatingState p inside).2.2
    let cuts : Finset Nat := {p.1,p.2}
    have includes : (Pivot.names raw).toFinset ⊆ keys.toFinset ∪ cuts := by
      intro x hx
      obtain ⟨r,used,found⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
      have atHome : r ∈ Ports.body raw inside := by
        change r ∈ ([(0,1,2),(3,4,5)] : Form) at used
        simp only [List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl
        · exact both.1
        · exact both.2
      apply Finset.mem_union.mpr
      by_cases deleted : x ∈ cuts
      · exact Or.inr deleted
      · apply Or.inl
        have xIn := (MixedRegion.raw_closed part r atHome x found).resolve_right
          (fun yes => deleted (by simpa [cuts] using yes))
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_dedup.mpr
          (List.mem_flatMap.mpr ⟨r,atHome,found⟩),List.contains_iff_mem.mpr xIn⟩)
    have six : (Pivot.names raw).toFinset.card = 6 := by decide
    have compared := (Finset.card_le_card includes).trans (Finset.card_union_le _ _)
    have cutBound : cuts.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have count := List.toFinset_card_le keys
    change keys.length ≤ 2 at small
    omega

theorem actual_orders_differ :
    (MixedRegion.pick 2 (compact (ordered grouped,raw))).isSome = true ∧
    MixedRegion.pick 2 (compact (ordered alternating,raw)) = none := by
  unfold compact
  change (MixedRegion.pick 2 (BinaryBasis.reduce (ordered grouped),raw)).isSome = true ∧
    MixedRegion.pick 2 (BinaryBasis.reduce (ordered alternating),raw) = none
  rw [grouped_reduction,alternating_reduction]
  exact ⟨grouped_recognizes,alternating_refuses⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BoardBasis.OrderEffect
