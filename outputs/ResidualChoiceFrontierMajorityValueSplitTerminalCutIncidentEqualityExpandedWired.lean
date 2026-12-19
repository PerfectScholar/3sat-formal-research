import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedBoundary
import ResidualNAEWireNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source rowHolds)
open Cslib.Logic.PL
open NAE (EqualityGadget Hypergraph ThreeUniform LargeUnions Coloring Wire)

def rowOfNames (ns : List Nat) : Triple := (ns.getD 0 0,ns.getD 1 0,ns.getD 2 0)

theorem rowOfNames_names (r : Triple) : rowOfNames (Names r) = r := by
  obtain ⟨x,y,z⟩ := r
  rfl

theorem names_rowOfNames {ns : List Nat} (size : ns.length = 3) : Names (rowOfNames ns) = ns := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp size
  rfl

structure OrientedWire (limit : Nat) where
  gadget : EqualityGadget limit
  equalPorts : ∀ a, Source (gadget.rows.map rowOfNames) a → a gadget.portA = a gadget.portB
  uniqueRows : ∀ r ∈ gadget.rows, ∀ s ∈ gadget.rows, r.toFinset = s.toFinset → r = s

theorem exists_orientedWire {edges : Hypergraph} {limit : Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges limit) (bad : ¬ ∃ a, Coloring edges a) :
    Nonempty (OrientedWire limit) := by
  obtain ⟨original⟩ := NAE.exists_equalityGadget size expand bad
  let rest := original.core.erase original.deleted
  have restSize : ThreeUniform rest := fun e he => original.uniform e (Finset.erase_subset _ _ he)
  obtain ⟨c,colored⟩ := original.colorable
  obtain ⟨orient,shape,centers⟩ := find_minority_orientation restSize colored
  let f := orientedRows rest orient
  have represents : NAE.edgesOf (f.map Names) = rest := by
    unfold NAE.edgesOf
    rw [List.map_map]
    have support : f.map (List.toFinset ∘ Names) = rest.toList := oriented_support_list shape
    rw [support,Finset.toList_toFinset]
  have rowShape : ∀ r ∈ f.map Names, r.length = 3 ∧ r.Nodup := by
    intro r used
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact ⟨rfl,oriented_nodup restSize shape (Finset.mem_toList.mp he)⟩
  let g : EqualityGadget limit :=
    { original with rows := f.map Names, represents := represents, rowShape := rowShape }
  refine ⟨⟨g,?_,?_⟩⟩
  · intro a model
    have oldModel : Source f a := by
      have same : (f.map Names).map rowOfNames = f := by
        rw [List.map_map]
        calc
          _ = f.map id := List.map_congr_left (fun r _ => rowOfNames_names r)
          _ = f := List.map_id _
      change Source ((f.map Names).map rowOfNames) a at model
      rwa [same] at model
    exact hidden_equality original.uncolorable colored shape centers
      original.portA_mem original.portB_mem a oldModel
  · intro r used s also same
    change r ∈ f.map Names at used
    change s ∈ f.map Names at also
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp also
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    rw [shape e (Finset.mem_toList.mp he),shape q (Finset.mem_toList.mp hq)] at same
    rw [same]

def labelRow (r : Triple) : Clause Nat := [(r.1,true),(r.2.1,true),(r.2.2,true)]

def labels (f : Form) : CNF Nat := f.map labelRow

def wiredForm {limit : Nat} (g : OrientedWire limit) (f : Form) : Form :=
  (NAE.wiredRows g.gadget (labels f)).map rowOfNames

def wireTransform {limit : Nat} (g : OrientedWire limit) (q : Query) : Query :=
  (wiredForm g q.1, NAE.rootName q.2.1, NAE.rootName q.2.2)

theorem relabel_rowOfNames {ns : List Nat} (size : ns.length = 3) (fn : Nat → Nat) :
    rowOfNames (ns.map fn) = Pivot.rename fn (rowOfNames ns) := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp size
  rfl

private theorem can_index {f : Form} {r : Triple} (used : r ∈ f) :
    ∃ i, (labelRow r,i) ∈ (labels f).zipIdx := by
  have base : labelRow r ∈ labels f := List.mem_map_of_mem used
  have found : labelRow r ∈ (labels f).zipIdx.map Prod.fst := by simpa using base
  obtain ⟨⟨q,i⟩,seen,same⟩ := List.mem_map.mp found
  change q = labelRow r at same
  subst q
  exact ⟨i,seen⟩

private theorem row_slots {f : Form} {r : Triple} {i : Nat} (used : (labelRow r,i) ∈ (labels f).zipIdx) :
    (3*i,r.1) ∈ NAE.wires (labels f) ∧
    (3*i+1,r.2.1) ∈ NAE.wires (labels f) ∧
    (3*i+2,r.2.2) ∈ NAE.wires (labels f) :=
  ⟨NAE.wire_slot used 0 (by decide),NAE.wire_slot used 1 (by decide),NAE.wire_slot used 2 (by decide)⟩

private theorem slot_in_wired {limit : Nat} (g : OrientedWire limit) {f : Form}
    {p : Clause Nat × Nat} (used : p ∈ (labels f).zipIdx) :
    rowOfNames (NAE.slotRow p.2) ∈ wiredForm g f :=
  List.mem_map_of_mem (List.mem_append_left _ (NAE.mem_baseRows.mpr ⟨p,used,rfl⟩))

theorem same_wire_values {limit : Nat} {g : OrientedWire limit} {f : Form} {a : Nat → Bool}
    (model : Source (wiredForm g f) a) {w : Wire} (used : w ∈ NAE.wires (labels f)) :
    a (NAE.rootName w.2) = a (NAE.slotName w.1) := by
  have localModel : Source (g.gadget.rows.map rowOfNames) (a ∘ NAE.placedName g.gadget w) := by
    intro r present
    obtain ⟨ns,live,rfl⟩ := List.mem_map.mp present
    have inWire : ns.map (NAE.placedName g.gadget w) ∈ NAE.wireRows g.gadget w := List.mem_map_of_mem live
    have listed : rowOfNames (ns.map (NAE.placedName g.gadget w)) ∈ wiredForm g f :=
      List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,used,inWire⟩))
    have read := model _ listed
    rw [relabel_rowOfNames (g.gadget.rowShape ns live).1] at read
    exact read
  have same := g.equalPorts _ localModel
  simpa only [Function.comp_apply,NAE.placed_A,NAE.placed_B] using same

theorem wired_projects {limit : Nat} {g : OrientedWire limit} {f : Form} {a : Nat → Bool}
    (model : Source (wiredForm g f) a) : Source f (a ∘ NAE.rootName) := by
  intro r used
  obtain ⟨i,indexed⟩ := can_index used
  obtain ⟨one,two,three⟩ := row_slots indexed
  have h := model _ (slot_in_wired g indexed)
  change a (NAE.slotName (3*i)) = a (NAE.slotName (3*i+1)) ∨
    a (NAE.slotName (3*i)) = a (NAE.slotName (3*i+2)) at h
  rw [← same_wire_values model one,← same_wire_values model two,← same_wire_values model three] at h
  exact h

private theorem lookup_wire {ws : List Wire} (unique : (ws.map Prod.fst).Nodup) {i v : Nat}
    (listed : (i,v) ∈ ws) : Batch.lookup ws i = v := by
  unfold Batch.lookup
  cases matchRow : ws.find? (fun p => p.1 == i) with
  | none => exact ((List.find?_eq_none.mp matchRow) _ listed (by simp)).elim
  | some row =>
    obtain ⟨j,u⟩ := row
    have key : j = i := beq_iff_eq.mp (List.find?_some (p := fun p : Wire => p.1 == i) matchRow)
    subst j
    have same := NAE.indexed_wire_unique unique (List.mem_of_find?_eq_some matchRow) listed
    exact same

private noncomputable def extendWired (f : Form) (a : Nat → Bool) : Nat → Bool :=
  Function.extend NAE.codeName (fun name : NAE.WireName =>
    match name with
    | .inl v => a v
    | .inr (i,_) => a (Batch.lookup (NAE.wires (labels f)) i)) (fun _ => false)

private theorem extend_code (f : Form) (a : Nat → Bool) (name : NAE.WireName) :
    extendWired f a (NAE.codeName name) =
      match name with
      | .inl v => a v
      | .inr (i,_) => a (Batch.lookup (NAE.wires (labels f)) i) :=
  congrFun (Function.extend_comp NAE.code_injective _ _) name

private theorem extend_roots (f : Form) (a : Nat → Bool) (v : Nat) :
    extendWired f a (NAE.rootName v) = a v :=
  extend_code f a (.inl v)

private theorem extend_slots {f : Form} (a : Nat → Bool) {i v : Nat} (used : (i,v) ∈ NAE.wires (labels f)) :
    extendWired f a (NAE.slotName i) = a v := by
  exact (extend_code f a (.inr (i,0))).trans (congrArg a (lookup_wire (NAE.wires_unique _) used))

private theorem extend_placed {limit : Nat} (g : EqualityGadget limit) {f : Form}
    (a : Nat → Bool) {w : Wire} (used : w ∈ NAE.wires (labels f)) (n : Nat) :
    extendWired f a (NAE.placedName g w n) = a w.2 := by
  by_cases portA : n = g.portA
  · subst n
    rw [NAE.placed_A]
    exact extend_roots f a w.2
  by_cases portB : n = g.portB
  · subst n
    rw [NAE.placed_B]
    exact extend_slots a used
  have h := extend_code f a (.inr (w.1,n+1))
  simpa only [NAE.placedName,NAE.wireTag,portA,portB,ite_false,
    lookup_wire (NAE.wires_unique _) used] using h

theorem wired_extends {limit : Nat} (g : OrientedWire limit) {f : Form} {a : Nat → Bool}
    (model : Source f a) : Source (wiredForm g f) (extendWired f a) := by
  intro r used
  obtain ⟨ns,inBody,rfl⟩ := List.mem_map.mp used
  rcases List.mem_append.mp inBody with main | attached
  · obtain ⟨⟨p,i⟩,index,rfl⟩ := NAE.mem_baseRows.mp main
    have live : p ∈ labels f := List.fst_mem_of_mem_zipIdx index
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp live
    obtain ⟨one,two,three⟩ := row_slots index
    change extendWired f a (NAE.slotName (3*i)) = extendWired f a (NAE.slotName (3*i+1)) ∨
      extendWired f a (NAE.slotName (3*i)) = extendWired f a (NAE.slotName (3*i+2))
    rw [extend_slots a one,extend_slots a two,extend_slots a three]
    exact model t ht
  · obtain ⟨w,hw,wire⟩ := List.mem_flatMap.mp attached
    obtain ⟨old,oldLive,rfl⟩ := List.mem_map.mp wire
    rw [relabel_rowOfNames (g.gadget.rowShape old oldLive).1]
    exact Or.inl ((extend_placed g.gadget a hw _).trans (extend_placed g.gadget a hw _).symm)

theorem wireTransform_exact {limit : Nat} (g : OrientedWire limit) (q : Query) :
    Pinned (wireTransform g q) ↔ Pinned q := by
  constructor
  · rintro ⟨a,model,yes,no⟩
    exact ⟨a ∘ NAE.rootName,wired_projects model,yes,no⟩
  · rintro ⟨a,model,yes,no⟩
    exact ⟨extendWired q.1 a,wired_extends g model,(extend_roots _ _ _).trans yes,
      (extend_roots _ _ _).trans no⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
