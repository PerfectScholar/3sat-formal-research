import ResidualBinaryTorsoCenterBinaryGuardNative

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.BinaryGuard

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso

private def tail : Clause Nat := [(0,false),(1,true),(2,true)]

def chain : CNF Nat :=
  [[(0,true),(2,true)],[(0,false),(2,false)],[(2,false),(1,true)],[(2,true),(1,false)],tail]

def changed : CNF Nat :=
  [[(0,false),(2,true)],[(0,false),(2,false)],[(2,false),(1,true)],[(2,true),(1,false)],tail]

theorem same_support : chain.map (List.map Prod.fst) = changed.map (List.map Prod.fst) := rfl

theorem old_declines_chain : CenterSelector.solve chain = none := by
  have h : CenterSelector.select chain = none := rfl
  simp [CenterSelector.solve,h]

theorem chain_opposite_without_direct_row :
    excludesEqual (GuardImplicationTable.build (binaryPart chain)) (0,1) = true ∧
      ∀ r ∈ binaryPart chain,¬ (0 ∈ r.map Prod.fst ∧ 1 ∈ r.map Prod.fst) := by
  refine ⟨rfl,?_⟩
  intro r hr
  change r ∈ [[(0,true),(2,true)],[(0,false),(2,false)],[(2,false),(1,true)],[(2,true),(1,false)]] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp

theorem chain_sat : chain.Satisfiable := ⟨fun v => v != 0,rfl⟩

theorem chain_accepted : solve chain = some true := by
  have live : (0,1) ∈ candidates chain := mem_candidates.mpr ⟨by decide,by decide⟩
  have ok : Eligible chain (0,1) := (eligible_on_iff chain (0,1)).mp rfl
  obtain ⟨b,h⟩ := solve_of_eligible live ok
  exact h.trans (congrArg some ((solve_exact h).mpr chain_sat))

theorem changed_equal_model (p : Pins) :
    excludesEqual (GuardImplicationTable.build (binaryPart changed)) p = false := by
  exact Bool.eq_false_iff.mpr fun h => (excludes_equal_iff changed p).mp h (fun _ => false) rfl rfl

theorem changed_declined : solve changed = none := by
  have noNew : binarySelect changed = none := (binary_select_none changed).mpr fun p _ eligible =>
    Bool.noConfusion ((changed_equal_model p).symm.trans ((excludes_equal_iff changed p).mpr eligible.1.2))
  have old : CenterSelector.select changed = none := rfl
  simp [solve,select,noNew,old]

theorem width_can_block_the_chain :
    excludesEqual (GuardImplicationTable.build (binaryPart (chain ++ [[(3,true),(4,true),(5,true)]]))) (0,1) = true ∧
      allShort (chain ++ [[(3,true),(4,true),(5,true)]],(0,1)) = false :=
  ⟨chain_opposite_without_direct_row.1,rfl⟩

theorem binary_part_center_query (q : Query) : binaryPart (PairedCenters.centerQuery q).1 = binaryPart q.1 := by
  let short (r : Clause Nat) := Decidable.decide (r.length ≤ 2)
  have positive : (TwinCenters.wires q).filter short = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact Bool.false_ne_true
  have negative : (PairedCenters.negative q).filter short = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    exact Bool.false_ne_true
  change ((q.1 ++ TwinCenters.wires q) ++ PairedCenters.negative q).filter short = q.1.filter short
  rw [List.filter_append,List.filter_append,positive,negative,List.append_nil,List.append_nil]

theorem paired_centers_absent_from_binary (q : Query) :
    (PairedCenters.centerQuery q).2.1 ∉ (binaryPart (PairedCenters.centerQuery q).1).vars ∧
      (PairedCenters.centerQuery q).2.2 ∉ (binaryPart (PairedCenters.centerQuery q).1).vars := by
  rw [binary_part_center_query]
  have below {v : Nat} (used : v ∈ (binaryPart q.1).vars) : v < TwinCenters.center q := by
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
    have old := CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,lit⟩
    exact TwinCenters.anchor_lt_center ((TwinCenters.mem_anchors q v).mpr (.inr (.inr old)))
  constructor <;> intro used <;> have impossible := below used
  · exact (Nat.lt_irrefl _) impossible
  · change TwinCenters.center q + 1 < TwinCenters.center q at impossible
    omega

private theorem short_wire_uses_both {p : Pins} {h v : Nat} (below : v < h)
    (short : shortRow p (TwinCenters.wire h v) = true) :
    (p.1 = v ∨ p.1 = h ∨ p.1 = h+1) ∧ (p.2 = v ∨ p.2 = h ∨ p.2 = h+1) := by
  constructor
  · by_contra missing
    push Not at missing
    obtain ⟨noV,noH,noNext⟩ := missing
    have flipV : p.2 = v ↔ v = p.2 := eq_comm
    have flipH : p.2 = h ↔ h = p.2 := eq_comm
    have flipNext : p.2 = h+1 ↔ h+1 = p.2 := eq_comm
    by_cases x : v = p.2 <;> by_cases y : h = p.2 <;> by_cases z : h+1 = p.2 <;>
      simp [shortRow,CenterContraction.touches,CenterContraction.dropped,CenterContraction.hit,
        remainder,outside,List.filter_cons,TwinCenters.wire,Ne.symm noV,Ne.symm noH,Ne.symm noNext,
        flipV,flipH,flipNext,x,y,z] at short <;> omega
  · by_contra missing
    push Not at missing
    obtain ⟨noV,noH,noNext⟩ := missing
    have flipV : p.1 = v ↔ v = p.1 := eq_comm
    have flipH : p.1 = h ↔ h = p.1 := eq_comm
    have flipNext : p.1 = h+1 ↔ h+1 = p.1 := eq_comm
    by_cases x : v = p.1 <;> by_cases y : h = p.1 <;> by_cases z : h+1 = p.1 <;>
      simp [shortRow,CenterContraction.touches,CenterContraction.dropped,CenterContraction.hit,
        remainder,outside,List.filter_cons,TwinCenters.wire,Ne.symm noV,Ne.symm noH,Ne.symm noNext,
        flipV,flipH,flipNext,x,y,z] at short <;> omega

theorem short_pair_has_to_be_centers (q : Query) {p : Pins} (ports : q.2.1 ≠ q.2.2)
    (distinct : p.1 ≠ p.2) (pass : allShort ((PairedCenters.centerQuery q).1,p) = true) :
    p = (PairedCenters.centerQuery q).2 ∨ p = ((PairedCenters.centerQuery q).2.2,(PairedCenters.centerQuery q).2.1) := by
  let h := TwinCenters.center q
  have inspected {v : Nat} (anchor : v ∈ TwinCenters.anchors q) :
      (p.1 = v ∨ p.1 = h ∨ p.1 = h+1) ∧ (p.2 = v ∨ p.2 = h ∨ p.2 = h+1) := by
    have present : TwinCenters.wire h v ∈ (PairedCenters.centerQuery q).1 :=
      List.mem_append_left _ (TwinCenters.wire_mem anchor)
    exact short_wire_uses_both (TwinCenters.anchor_lt_center anchor) (List.all_eq_true.mp pass _ present)
  have first := inspected ((TwinCenters.mem_anchors q q.2.1).mpr (.inl rfl))
  have second := inspected ((TwinCenters.mem_anchors q q.2.2).mpr (.inr (.inl rfl)))
  have common {v : Nat} (ha : v = q.2.1 ∨ v = h ∨ v = h+1)
      (hb : v = q.2.2 ∨ v = h ∨ v = h+1) : v = h ∨ v = h+1 := by
    rcases ha with a | center
    · exact hb.resolve_left (fun b => ports (a.symm.trans b))
    · exact center
  rcases common first.1 second.1 with left | left <;> rcases common first.2 second.2 with right | right
  · exact (distinct (left.trans right.symm)).elim
  · exact .inl (Prod.ext left right)
  · exact .inr (Prod.ext left right)
  · exact (distinct (left.trans right.symm)).elim

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.BinaryGuard

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open Cslib.Logic.PL
open CanonicalResidual.BinaryTorsoPath
open TwoCut.CenterSelector.BinaryGuard
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso

private theorem binary_guarded_is_screen (p : Located) :
    binaryPart (guarded p true) = TwoCut.Guards.screen (asQuery p).2 true := by
  let short (r : Clause Nat) := Decidable.decide (r.length ≤ 2)
  change ((asQuery p).1 ++ TwoCut.Guards.screen (asQuery p).2 true).filter short = _
  rw [List.filter_append]
  have body : (asQuery p).1.filter short = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have width := signed_width (regionQuery p).1 r hr
    simp [short,width]
  rw [body,List.nil_append]
  rfl

theorem paired_binary_guard_blind (p : Located) (admissible : Admissible p) :
    TwoCut.CenterSelector.BinaryGuard.excludesEqual
      (GuardImplicationTable.build (binaryPart (pairedGuardQuery p).1)) (pairedGuardQuery p).2 = false := by
  let q := TwoCut.Guards.attach (asQuery p) true
  have absent := TwoCut.CenterSelector.BinaryGuard.paired_centers_absent_from_binary q
  apply TwoCut.CenterSelector.BinaryGuard.absent_pins_hide_opposition _ absent.1 absent.2
  rw [TwoCut.CenterSelector.BinaryGuard.binary_part_center_query]
  change (binaryPart (guarded p true)).Satisfiable
  rw [binary_guarded_is_screen]
  exact ⟨TwoCut.assignment (asQuery p).2 (false,true),
    (TwoCut.Guards.screen_assignment admissible.1.1 true (false,true)).mpr rfl⟩

theorem paired_binary_select_declines (p : Located) (admissible : Admissible p) :
    TwoCut.CenterSelector.BinaryGuard.binarySelect (pairedGuardQuery p).1 = none := by
  apply (binary_select_none _).mpr
  intro pins _ ok
  let q := TwoCut.Guards.attach (asQuery p) true
  have shape := (all_short_iff ((pairedGuardQuery p).1,pins)).mpr ok.2
  have forced := ok.1.2
  have impossible : ¬ (∀ a, (binaryPart (pairedGuardQuery p).1).eval a = true →
      a (pairedGuardQuery p).2.1 ≠ a (pairedGuardQuery p).2.2) := fun opposite =>
    Bool.noConfusion ((paired_binary_guard_blind p admissible).symm.trans ((excludes_equal_iff ..).mpr opposite))
  rcases short_pair_has_to_be_centers q admissible.1.1 ok.1.1 shape with h | h
  · exact impossible (by simpa only [h,pairedGuardQuery,q] using forced)
  · apply impossible
    intro a model
    simpa only [h,pairedGuardQuery,q] using (Ne.symm (forced a model))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
