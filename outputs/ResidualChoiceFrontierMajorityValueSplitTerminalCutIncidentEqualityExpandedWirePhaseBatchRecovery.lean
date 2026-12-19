import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePhaseBatchNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWiredHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch

open SignedSharing (Form Triple Source rowHolds encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section
attribute [local irreducible] edges

private theorem indexed_row_of_aliases (f : Form) (readName : Nat → Nat)
    (recover : ∀ w ∈ NAE.wires (labels f),
      readName (NAE.rootName w.2) = readName (NAE.slotName w.1))
    {r : Triple} {i : Nat} (indexed : (labelRow r,i) ∈ (labels f).zipIdx) :
    Pivot.rename readName (rowOfNames (NAE.slotRow i)) = Pivot.rename (readName ∘ NAE.rootName) r := by
  have wire₁ : (3*i,r.1) ∈ NAE.wires (labels f) := NAE.wire_slot indexed 0 (by decide)
  have wire₂ : (3*i+1,r.2.1) ∈ NAE.wires (labels f) := NAE.wire_slot indexed 1 (by decide)
  have wire₃ : (3*i+2,r.2.2) ∈ NAE.wires (labels f) := NAE.wire_slot indexed 2 (by decide)
  exact Prod.ext (recover _ wire₁).symm (Prod.ext (recover _ wire₂).symm (recover _ wire₃).symm)

theorem wired_base_restores (f : Form) (readName : Nat → Nat)
    (recover : ∀ w ∈ NAE.wires (labels f),
      readName (NAE.rootName w.2) = readName (NAE.slotName w.1)) :
    ((NAE.baseRows (labels f)).map rowOfNames).map (Pivot.rename readName) =
      f.map (Pivot.rename (readName ∘ NAE.rootName)) := by
  let restored := Pivot.rename (readName ∘ NAE.rootName)
  have indexing : (labels f).zipIdx = (f.zipIdx).map (Prod.map labelRow id) := List.zipIdx_map
  unfold NAE.baseRows
  rw [indexing]
  simp only [List.map_map]
  calc
    _ = f.zipIdx.map (restored ∘ Prod.fst) := by
      apply List.map_congr_left
      rintro ⟨r,i⟩ used
      have atIndex : (labelRow r,i) ∈ (labels f).zipIdx :=
        indexing.symm ▸ List.mem_map_of_mem used
      exact indexed_row_of_aliases f readName recover atIndex
    _ = f.map restored := by rw [← List.map_map,List.zipIdx_map_fst]

set_option maxHeartbeats 400000 in
theorem contracted_indexed_row {depth : Nat} (g : OrientedWire depth) (q : Query)
    {r : Triple} {i : Nat} (indexed : (labelRow r,i) ∈ (labels q.1).zipIdx)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let image := relabelQuery ρ (wireTransform g q)
    let rename := representative (templateInterior g).length image
    Pivot.rename (rename ∘ ρ) (rowOfNames (NAE.slotRow i)) =
      Pivot.rename (rename ∘ ρ ∘ NAE.rootName) r := by
  let image := relabelQuery ρ (wireTransform g q)
  let rename := representative (templateInterior g).length image
  have atWire (w : NAE.Wire) (key : w ∈ NAE.wires (labels q.1)) :
      (rename ∘ ρ) (NAE.rootName w.2) = (rename ∘ ρ) (NAE.slotName w.1) :=
    all_wires_merged g q key inj
  exact indexed_row_of_aliases q.1 (rename ∘ ρ) atWire indexed

set_option maxHeartbeats 400000 in
theorem contracted_source_prefix {depth : Nat} (g : OrientedWire depth) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let image := relabelQuery ρ (wireTransform g q)
    let rename := representative (templateInterior g).length image
    ∃ extra, (contract (templateInterior g).length image).1 =
      q.1.map (Pivot.rename (rename ∘ ρ ∘ NAE.rootName)) ++ extra := by
  let image := relabelQuery ρ (wireTransform g q)
  let rename := representative (templateInterior g).length image
  let restored := Pivot.rename (rename ∘ ρ ∘ NAE.rootName)
  have atWire (w : NAE.Wire) (key : w ∈ NAE.wires (labels q.1)) :
      (rename ∘ ρ) (NAE.rootName w.2) = (rename ∘ ρ) (NAE.slotName w.1) :=
    all_wires_merged g q key inj
  have base : (((NAE.baseRows (labels q.1)).map rowOfNames).map (Pivot.rename ρ)).map (Pivot.rename rename) =
      q.1.map restored := by
    rw [List.map_map]
    exact wired_base_restores q.1 (rename ∘ ρ) atWire
  let tail := ((NAE.wires (labels q.1)).flatMap (NAE.wireRows g.gadget))
  refine ⟨((tail.map rowOfNames).map (Pivot.rename ρ)).map (Pivot.rename rename),?_⟩
  change ((((NAE.baseRows (labels q.1) ++ tail).map rowOfNames).map (Pivot.rename ρ)).map (Pivot.rename rename)) =
    q.1.map restored ++ ((tail.map rowOfNames).map (Pivot.rename ρ)).map (Pivot.rename rename)
  rw [List.map_append,List.map_append,List.map_append,base]

theorem contracted_source_row_present {depth : Nat} (g : OrientedWire depth) (q : Query)
    {r : Triple} (used : r ∈ q.1) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let image := relabelQuery ρ (wireTransform g q)
    let rename := representative (templateInterior g).length image
    Pivot.rename (rename ∘ ρ ∘ NAE.rootName) r ∈ (contract (templateInterior g).length image).1 := by
  obtain ⟨_,shape⟩ := contracted_source_prefix g q inj
  dsimp only
  rw [shape]
  exact List.mem_append_left _ (List.mem_map_of_mem used)

def recoverPrefix (limit wireRows : Nat) (q : Query) : Query :=
  let out := contract limit q
  (out.1.take (q.1.length / (1+3*wireRows)),out.2)

set_option maxHeartbeats 1200000 in
theorem recovered_rows {depth : Nat} (g : OrientedWire depth) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let image := relabelQuery ρ (wireTransform g q)
    let rename := representative (templateInterior g).length image
    (recoverPrefix (templateInterior g).length g.gadget.rows.length image).1 =
      q.1.map (Pivot.rename (rename ∘ ρ ∘ NAE.rootName)) := by
  let image := relabelQuery ρ (wireTransform g q)
  let rename := representative (templateInterior g).length image
  let head := q.1.map (Pivot.rename (rename ∘ ρ ∘ NAE.rootName))
  have length : image.1.length = q.1.length*(1+3*g.gadget.rows.length) := by
    change ((wiredForm g q.1).map (Pivot.rename ρ)).length = _
    rw [List.length_map,wiredForm_row_count]
  have count : image.1.length / (1+3*g.gadget.rows.length) = head.length := by
    change image.1.length / (1+3*g.gadget.rows.length) = (q.1.map _).length
    rw [length,List.length_map]
    exact Nat.mul_div_cancel _ (by omega)
  obtain ⟨tail,rows⟩ := contracted_source_prefix g q inj
  change (contract (templateInterior g).length image).1.take
    (image.1.length / (1+3*g.gadget.rows.length)) = head
  rw [count,rows]
  exact List.take_left

set_option maxHeartbeats 650000 in
theorem recovered_projection {depth : Nat} (g : OrientedWire depth) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let image := relabelQuery ρ (wireTransform g q)
    let rename := representative (templateInterior g).length image
    Projection q (recoverPrefix (templateInterior g).length g.gadget.rows.length image)
      (rename ∘ ρ ∘ NAE.rootName) := by
  dsimp only
  constructor
  · exact congrArg Ports.Closure.cleaned (recovered_rows g q inj)
  · rfl

theorem removed_wire_row_count {depth : Nat} (g : OrientedWire depth) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let image := relabelQuery ρ (wireTransform g q)
    let out := recoverPrefix (templateInterior g).length g.gadget.rows.length image
    image.1.length = out.1.length + q.1.length * (3*g.gadget.rows.length) := by
  change ((wiredForm g q.1).map (Pivot.rename ρ)).length = _
  rw [recovered_rows g q inj,List.length_map,List.length_map,wiredForm_row_count,Nat.mul_add,Nat.mul_one]

theorem relabelled_pinned {q : Query} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (pinned : Pinned q) : Pinned (relabelQuery ρ q) := by
  obtain ⟨a,model,lo,hi⟩ := pinned
  let b := a ∘ Function.invFun ρ
  have eq : b ∘ ρ = a := funext fun v => congrArg a (Function.leftInverse_invFun inj v)
  refine ⟨b,?_,(congrFun eq q.2.1).trans lo,(congrFun eq q.2.2).trans hi⟩
  intro t used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  change rowHolds s (b ∘ ρ)
  rw [eq]
  exact model s hs

set_option maxHeartbeats 650000 in
theorem recovered_pinned {depth : Nat} (g : OrientedWire depth) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    Pinned (recoverPrefix (templateInterior g).length g.gadget.rows.length
      (relabelQuery ρ (wireTransform g q))) ↔ Pinned q := by
  let image := relabelQuery ρ (wireTransform g q)
  let translate := representative (templateInterior g).length image ∘ ρ ∘ NAE.rootName
  let recovered := recoverPrefix (templateInterior g).length g.gadget.rows.length image
  change Pinned recovered ↔ Pinned q
  have project : Projection q recovered translate := recovered_projection g q inj
  constructor
  · rintro ⟨a,works,lo,hi⟩
    rw [project.pins] at lo hi
    exact ⟨a ∘ translate,(project.source_exact a).mp works,lo,hi⟩
  · intro ok
    have incoming : Pinned image := relabelled_pinned inj ((wireTransform_exact g q).mpr ok)
    obtain ⟨a,works,lo,hi⟩ := (contract_pinned (templateInterior g).length image).mpr incoming
    refine ⟨a,fun r hr => works r (List.mem_of_mem_take hr),lo,hi⟩

private abbrev Q := encQuery

theorem recoverPrefix_poly (limit wireRows : Nat) :
    ComputableInPolyTime (recoverPrefix limit wireRows) Q Q := by
  let pins := encPair encNat encNat
  let snapshot := fst Q encUnary
  have originalSize := (length_list encTriple).comp (fst encForm pins)
  have count := (unary_div_const (1+3*wireRows)).comp originalSize
  have packed := (contract_poly limit).prod count
  have kept := (takeUnary encTriple).comp (snapshot.fst'.prod (snd Q encUnary))
  exact (kept.prod snapshot.snd').comp packed

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch
