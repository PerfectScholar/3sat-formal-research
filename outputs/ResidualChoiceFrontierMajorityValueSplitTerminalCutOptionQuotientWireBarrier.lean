import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionQuotientCoverMap

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Quotient

open SignedSharing (Triple)
open Merge (connected)
open IncidentEquality.LinearImage

private theorem edge_names (n x y : Nat) :
    (n = (edge x y).1 ∨ n = (edge x y).2) ↔ n = x ∨ n = y := by
  rcases Nat.le_total x y with xy | yx
  · simp [edge,min_eq_left xy,max_eq_right xy]
  · simp [edge,min_eq_right yx,max_eq_left yx,or_comm]

private theorem different_from_pin_edge {q : Query} {r : Triple}
    (separate : ¬ (q.2.1 ∈ Names r ∧ q.2.2 ∈ Names r)) {x y : Nat}
    (hx : x ∈ Names r) (hy : y ∈ Names r) : edge x y ≠ edge q.2.1 q.2.2 := by
  intro same
  have endpoint (n : Nat) (isPin : n = q.2.1 ∨ n = q.2.2) : n ∈ Names r := by
    have e := (edge_names n x y).mp (by rw [same]; exact (edge_names ..).mpr isPin)
    exact e.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
  exact separate ⟨endpoint _ (.inl rfl),endpoint _ (.inr rfl)⟩

def rawClause (r : Triple) : Clause := (edge r.1 r.2.1,edge r.1 r.2.2)

theorem prepare_seedless {q : Query} (linear : Linear q.1)
    (separate : ∀ r ∈ q.1, ¬ (q.2.1 ∈ Names r ∧ q.2.2 ∈ Names r)) :
    prepare q = ([],q.1.map rawClause) := by
  have still : q.1.filter (fun r => !alreadyTrue q.2 r) = q.1 := by
    apply List.filter_eq_self.mpr
    rintro ⟨x,y,z⟩ used
    have different := row_distinct linear used
    have off : edge y z ≠ edge q.2.1 q.2.2 :=
      different_from_pin_edge (separate _ used) (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames])
    simpa only [alreadyTrue,Ports.Closure.tautology,Prod.fst,Prod.snd,Bool.not_eq_true',
      Bool.or_eq_false_iff,beq_eq_false_iff_ne] using And.intro (And.intro different.1 different.2.1) off
  have form : obligations q = q.1.map rawClause := by
    unfold obligations
    rw [still]
    apply List.map_congr_left
    rintro ⟨x,y,z⟩ used
    have off {u v : Nat} (hu : u ∈ Names (x,y,z)) (hv : v ∈ Names (x,y,z)) :
        edge u v ≠ edge q.2.1 q.2.2 := different_from_pin_edge (separate _ used) hu hv
    have left := off (u := x) (v := y) (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames])
    have right := off (u := x) (v := z) (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames])
    simp [options,rawClause,left,right]
  have nonunit : (q.1.map rawClause).filter (fun c => c.1 == c.2) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨⟨x,y,z⟩,used,rfl⟩ := List.mem_map.mp hc
    have different := row_distinct linear used
    intro hit
    have same := beq_iff_eq.mp hit
    change edge x y = edge x z at same
    have inside := (edge_names y x z).mp (by rw [← same]; exact (edge_names ..).mpr (.inr rfl))
    exact inside.elim (fun eq => different.1 eq.symm) different.2.2
  simp [prepare,form,mandatory,nonunit,residual]

theorem wired_prepare {depth : Nat} (g : OrientedWire (depth+2)) {q : Query} (apart : q.2.1 ≠ q.2.2) :
    prepare (guardWire g q) = ([],(wireTransform g q).1.map rawClause) := by
  change prepare (Ports.Wide.guard (wireTransform g q),(wireTransform g q).2) = _
  rw [prepare_discards_guards]
  exact prepare_seedless (wiredForm_linear g q.1) (wireTransform_separates_pins g apart)

theorem contract_empty {q : Query} (empty : (prepare q).1 = []) : contract q = q := by
  unfold contract
  rw [empty]
  obtain ⟨f,p⟩ := q
  have names (r : Triple) : Pivot.rename
      (IncidentEquality.Batch.lookup (IncidentEquality.Batch.aliases [])) r = r := by
    obtain ⟨x,y,z⟩ := r
    rfl
  change (f.map (Pivot.rename (IncidentEquality.Batch.lookup (IncidentEquality.Batch.aliases []))),p) = (f,p)
  rw [List.map_congr_left (g := id) (fun r _ => names r),List.map_id]

theorem wired_contract_fixed {depth : Nat} (g : OrientedWire (depth+2)) {q : Query} (apart : q.2.1 ≠ q.2.2) :
    contract (guardWire g q) = guardWire g q :=
  contract_empty (congrArg Prod.fst (wired_prepare g apart))

def slotClause (i : Nat) : Clause := rawClause (rowOfNames (NAE.slotRow i))

private theorem slotClause_injective : Function.Injective slotClause := by
  intro i j same
  have edgeEq := congrArg Prod.fst same
  change edge (NAE.slotName (3*i)) (NAE.slotName (3*i+1)) =
    edge (NAE.slotName (3*j)) (NAE.slotName (3*j+1)) at edgeEq
  have member := (edge_names (NAE.slotName (3*i)) (NAE.slotName (3*j)) (NAE.slotName (3*j+1))).mp
    (by rw [← edgeEq]; exact (edge_names ..).mpr (.inl rfl))
  rcases member with sameSlot | sameSlot
  · have eq := NAE.slot_injective sameSlot
    omega
  · have eq := NAE.slot_injective sameSlot
    omega

theorem wired_base_lower {depth : Nat} (g : OrientedWire (depth+2)) {q : Query} (apart : q.2.1 ≠ q.2.2) :
    q.1.length ≤ (prepare (guardWire g q)).2.dedup.length := by
  let own := (List.range q.1.length).map slotClause
  have distinct : own.Nodup := List.nodup_range.map slotClause_injective
  have subset : own ⊆ (prepare (guardWire g q)).2.dedup := by
    intro c used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    have within : i < (labels q.1).length := by
      simpa [labels] using List.mem_range.mp hi
    let p := ((labels q.1)[i],i)
    have inIds : p ∈ (labels q.1).zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [p,List.getElem?_eq_getElem within])
    have base : NAE.slotRow i ∈ NAE.wiredRows g.gadget (labels q.1) :=
      List.mem_append_left _ (NAE.mem_baseRows.mpr ⟨p,inIds,rfl⟩)
    rw [wired_prepare g apart,List.mem_dedup]
    exact List.mem_map_of_mem (List.mem_map_of_mem base)
  simpa only [own,List.length_map,List.length_range] using distinct.length_le_of_subset subset

theorem solve_declines_long_wired {cap depth : Nat} (g : OrientedWire (depth+2)) {q : Query}
    (apart : q.2.1 ≠ q.2.2) (tooLong : cap < q.1.length) :
    solve cap (guardWire g q) = none := by
  have pins : (guardWire g q).2.1 ≠ (guardWire g q).2.2 :=
    fun eq => apart (Sum.inl.inj (NAE.code_injective eq))
  have off : connected (prepare (guardWire g q)).1 (guardWire g q).2.1 (guardWire g q).2.2 ≠ true := by
    rw [wired_prepare g apart]
    exact fun hit => pins ((Anchors.empty_connected ..).mp hit)
  have noCover : findCover cap (prepare (guardWire g q)).2 = none := by
    cases pick : findCover cap (prepare (guardWire g q)).2 with
    | none => rfl
    | some cover =>
      have matching := (guardWire_matching (cap := depth) g q).2
      obtain ⟨h,hcap⟩ := findCover_sound pick
      have lower := (wired_base_lower g apart).trans ((matching_cover_lower matching h).trans hcap)
      exact (Nat.not_lt_of_ge lower tooLong).elim
  simp [solve,wired_contract_fixed g apart,Options.solve,attempt,snapshot,off,noCover]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Quotient
