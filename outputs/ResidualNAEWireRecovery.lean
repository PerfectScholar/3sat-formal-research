import ResidualNAEWireSemantics
import ResidualTwoTerminalEquality
import Mathlib.Data.List.Dedup

/-! The bounded equality search finds every planted wire after injective renaming. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL TwoTerminal

private theorem wireRow_subset {limit : Nat} (g : EqualityGadget limit) {f : CNF Nat} {w : Wire}
    (hw : w ∈ wires f) : wireRows g w ⊆ wiredRows g f :=
  fun _ hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,hx⟩)

private theorem private_row {limit : Nat} (g : EqualityGadget limit) {f : CNF Nat} {w : Wire}
    (hw : w ∈ wires f) {v : Nat} {r : List Nat} (hr : r ∈ wiredRows g f)
    (seen : auxName w.1 v ∈ r) : r ∈ wireRows g w := by
  rcases List.mem_append.mp hr with base | attached
  · obtain ⟨p,_,rfl⟩ := mem_baseRows.mp base
    obtain ⟨_,_,_,eq⟩ := slot_mem_index (List.mem_toFinset.mpr seen)
    have incompatible := code_injective eq
    simp at incompatible
  · obtain ⟨other,used,part⟩ := List.mem_flatMap.mp attached
    rcases wire_vertex g other (mem_row_vertices.mpr ⟨r,part,seen⟩) with root | slot | ⟨_,aux⟩
    · have incompatible := code_injective root
      contradiction
    · have incompatible := code_injective slot
      simp at incompatible
    · have same := (Prod.mk.inj (Sum.inr.inj (code_injective aux))).1
      have source := indexed_wire_unique (wires_unique f) hw
        (show (w.1,other.2) ∈ wires f from same.symm ▸ used)
      simpa only [Prod.ext same source] using part

private theorem signed_renamed {rs : Rows} {name : Nat → Nat} {c : Clause Nat} :
    c ∈ (encodeRows rs).relabel name ↔ ∃ r ∈ rs, ∃ b : Bool, c = r.map fun v => (name v,b) := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,hr,signed⟩ := List.mem_flatMap.mp hq
    simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at signed
    rcases signed with rfl | rfl
    · exact ⟨r,hr,true,by simp [Clause.relabel,List.map_map,Function.comp_def]⟩
    · exact ⟨r,hr,false,by simp [Clause.relabel,List.map_map,Function.comp_def]⟩
  · rintro ⟨r,hr,b,rfl⟩
    refine List.mem_map.mpr ⟨r.map (·,b),List.mem_flatMap.mpr ⟨r,hr,?_⟩,?_⟩
    · cases b <;> simp [signs]
    · simp [Clause.relabel,List.map_map,Function.comp_def]

private theorem ports_used {limit : Nat} (g : EqualityGadget limit) :
    (∃ r ∈ g.rows, g.portA ∈ r) ∧ (∃ r ∈ g.rows, g.portB ∈ r) := by
  obtain ⟨c,model,oldLeft,oldRight⟩ := (removed_ports_models g.uncolorable g.colorable g.portA_mem g.portB_mem
    false false).mpr rfl
  have occurs (x : Nat) (isPort : x = g.portA ∨ x = g.portB) : ∃ r ∈ g.rows, x ∈ r := by
    by_contra missing
    have apart : ∀ e ∈ g.core.erase g.deleted, x ∉ e := by
      intro e he hit
      rw [← g.represents] at he
      obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp he
      exact missing ⟨r,hr,List.mem_toFinset.mp hit⟩
    let a := Function.update c x (!(c x))
    have stays : Coloring (g.core.erase g.deleted) a := by
      intro e he
      apply mixed_transfer (model e he)
      intro v hv
      have different : v ≠ x := fun eq => apart e he (eq ▸ hv)
      exact Function.update_of_ne different _ _
    have new := (removed_ports_models g.uncolorable g.colorable g.portA_mem g.portB_mem _ _).mp
      ⟨a,stays,rfl,rfl⟩
    rcases isPort with rfl | rfl <;> simp [a,g.apart,g.apart.symm,oldLeft,oldRight] at new
  exact ⟨occurs _ (.inl rfl),occurs _ (.inr rfl)⟩

def wireBudget {limit : Nat} (g : EqualityGadget limit) : Nat := g.rows.flatten.length

def wireRegion {limit : Nat} (g : EqualityGadget limit) (w : Wire) (name : Nat → Nat) : Region :=
  ((name (rootName w.2),name (slotName w.1)),
    ((wireRows g w).flatten.dedup.filter (fun v => v != rootName w.2 && v != slotName w.1)).map name)

private theorem root_slot_ne (w : Wire) : rootName w.2 ≠ slotName w.1 := by
  intro eq
  have incompatible := code_injective eq
  contradiction

private theorem mem_wireRegion {limit : Nat} (g : EqualityGadget limit) (w : Wire) {name : Nat → Nat}
    (inj : Function.Injective name) (v : Nat) : name v ∈ (wireRegion g w name).2 ↔
      (∃ r ∈ wireRows g w, v ∈ r) ∧ v ≠ rootName w.2 ∧ v ≠ slotName w.1 := by
  simp [wireRegion,List.mem_map,inj.eq_iff,List.mem_flatten,and_assoc]

private theorem interior_tag {limit : Nat} (g : EqualityGadget limit) (w : Wire) {name : Nat → Nat}
    (inj : Function.Injective name) {v : Nat} (hv : v ∈ (wireRegion g w name).2) :
    ∃ x, v = name (auxName w.1 x) := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  obtain ⟨live,left,right⟩ := (mem_wireRegion g w inj u).mp hv
  obtain ⟨x,rfl⟩ := (wire_vertex g w (mem_row_vertices.mpr live)).resolve_left left |>.resolve_left right
  exact ⟨x,rfl⟩

theorem wire_interiors_disjoint {limit : Nat} (g : EqualityGadget limit) {w u : Wire}
    (separate : w.1 ≠ u.1) {name : Nat → Nat} (inj : Function.Injective name) :
    Disjoint (wireRegion g w name).2.toFinset (wireRegion g u name).2.toFinset := by
  apply Finset.disjoint_left.mpr
  intro v hw hu
  obtain ⟨x,first⟩ := interior_tag g w inj (List.mem_toFinset.mp hw)
  obtain ⟨y,second⟩ := interior_tag g u inj (List.mem_toFinset.mp hu)
  exact separate (Prod.mk.inj (Sum.inr.inj (code_injective (inj (first.symm.trans second))))).1

private theorem row_has_interior {limit : Nat} (g : EqualityGadget limit) (w : Wire) {r : List Nat}
    (hr : r ∈ wireRows g w) : ∃ v ∈ r, v ≠ rootName w.2 ∧ v ≠ slotName w.1 := by
  by_contra! no
  have sub : r.toFinset ⊆ {rootName w.2,slotName w.1} := by
    intro v hv
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      (show v = rootName w.2 ∨ v = slotName w.1 from by
        by_cases eq : v = rootName w.2
        · exact .inl eq
        · exact .inr (no v (List.mem_toFinset.mp hv) eq))
  have small := Finset.card_le_card sub
  obtain ⟨size,unique⟩ := wireRows_shape g w hr
  rw [List.toFinset_card_of_nodup unique,size] at small
  simp [Finset.card_insert_of_notMem,root_slot_ne w] at small

private theorem local_is_wire {limit : Nat} (g : EqualityGadget limit) {f : CNF Nat} {w : Wire}
    (hw : w ∈ wires f) {name : Nat → Nat} (inj : Function.Injective name) {input : CNF Nat}
    (observed : ∀ c, c ∈ input ↔ c ∈ (encodeRows (wiredRows g f)).relabel name) (c : Clause Nat) :
    c ∈ localRows input (wireRegion g w name).2 ↔ c ∈ (encodeRows (wireRows g w)).relabel name := by
  constructor
  · intro h
    obtain ⟨present,l,hl,privateName⟩ := mem_local.mp h
    obtain ⟨r,hr,b,rfl⟩ := signed_renamed.mp ((observed c).mp present)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    obtain ⟨live,awayRoot,awaySlot⟩ := (mem_wireRegion g w inj v).mp privateName
    have privateTag := wire_vertex g w (mem_row_vertices.mpr live)
    obtain ⟨u,rfl⟩ := privateTag.resolve_left awayRoot |>.resolve_left awaySlot
    exact signed_renamed.mpr ⟨r,private_row g hw hr hv,b,rfl⟩
  · intro h
    obtain ⟨r,hr,b,rfl⟩ := signed_renamed.mp h
    obtain ⟨v,hv,awayRoot,awaySlot⟩ := row_has_interior g w hr
    exact mem_local.mpr ⟨(observed _).mpr (signed_renamed.mpr ⟨r,wireRow_subset g hw hr,b,rfl⟩),
      (name v,b),List.mem_map_of_mem hv,(mem_wireRegion g w inj v).mpr ⟨⟨r,hr,hv⟩,awayRoot,awaySlot⟩⟩

private theorem local_coloring {limit : Nat} (g : EqualityGadget limit) {f : CNF Nat} {w : Wire}
    (hw : w ∈ wires f) {name : Nat → Nat} (inj : Function.Injective name) {input : CNF Nat}
    (observed : ∀ c, c ∈ input ↔ c ∈ (encodeRows (wiredRows g f)).relabel name) (a : Nat → Bool) :
    (localRows input (wireRegion g w name).2).eval a = true ↔
      Coloring (g.core.erase g.deleted) (a ∘ name ∘ placedName g w) := by
  have same : (localRows input (wireRegion g w name).2).eval a = true ↔
      ((encodeRows (wireRows g w)).relabel name).eval a = true := by
    simp only [CNF.eval_eq_true_iff]
    exact ⟨fun h r hr => h r ((local_is_wire g hw inj observed r).mpr hr),
      fun h r hr => h r ((local_is_wire g hw inj observed r).mp hr)⟩
  rw [same,CNF.eval_relabel,encodeRows_coloring,wireRows,edgesOf_rename,g.represents,renamed_coloring]
  rfl

theorem every_wire_recovers {limit : Nat} (g : EqualityGadget limit) {f : CNF Nat} {w : Wire}
    (hw : w ∈ wires f) {name : Nat → Nat} (inj : Function.Injective name) {input : CNF Nat}
    (observed : ∀ c, c ∈ input ↔ c ∈ (encodeRows (wiredRows g f)).relabel name) :
    wireRegion g w name ∈ recover (wireBudget g) input := by
  have active (v : Nat) {r : List Nat} (hr : r ∈ wireRows g w) (hv : v ∈ r) : name v ∈ input.distinctVars := by
    apply CNF.mem_distinctVars.mpr
    exact CNF.mem_vars.mpr ⟨r.map (fun x => (name x,true)),
      (observed _).mpr (signed_renamed.mpr ⟨r,wireRow_subset g hw hr,true,rfl⟩),true,List.mem_map_of_mem hv⟩
  obtain ⟨⟨p,hp,hA⟩,⟨q,hq,hB⟩⟩ := ports_used g
  have port (r : List Nat) (hr : r ∈ g.rows) {v : Nat} (hv : v ∈ r) :
      name (placedName g w v) ∈ input.distinctVars :=
    active _ (List.mem_map_of_mem hr) (List.mem_map_of_mem hv)
  have nonempty : (wireRegion g w name).2 ≠ [] := by
    have part : p.map (placedName g w) ∈ wireRows g w := List.mem_map_of_mem hp
    obtain ⟨v,hv,left,right⟩ := row_has_interior g w part
    have yes := (mem_wireRegion g w inj v).mpr ⟨⟨_,part,hv⟩,left,right⟩
    exact fun eq => List.not_mem_nil (eq ▸ yes)
  have size : (wireRegion g w name).2.length ≤ wireBudget g := by
    unfold wireRegion wireBudget
    simp only [List.length_map]
    have count : (wireRows g w).flatten.length = g.rows.flatten.length := by
      simp [wireRows,List.map_map,Function.comp_def]
    rw [← count]
    exact (List.length_filter_le _ _).trans (List.dedup_sublist _).length_le
  have leftLive : name (rootName w.2) ∈ input.distinctVars := by simpa only [placed_A] using port p hp hA
  have rightLive : name (slotName w.1) ∈ input.distinctVars := by simpa only [placed_B] using port q hq hB
  apply mem_recover.mpr
  refine ⟨leftLive,rightLive,⟨fun eq => root_slot_ne w (inj eq),?_,?_,nonempty,?_,size,?_⟩,?_⟩
  · exact fun h => ((mem_wireRegion g w inj _).mp h).2.1 rfl
  · exact fun h => ((mem_wireRegion g w inj _).mp h).2.2 rfl
  · intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨⟨r,hr,hu⟩,_,_⟩ := (mem_wireRegion g w inj u).mp hv
    exact active u hr hu
  · intro c hc l hl
    obtain ⟨r,hr,b,rfl⟩ := signed_renamed.mp ((local_is_wire g hw inj observed c).mp hc)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    by_cases left : v = rootName w.2
    · exact .inr (.inl (congrArg name left))
    by_cases right : v = slotName w.1
    · exact .inr (.inr (congrArg name right))
    exact .inl ((mem_wireRegion g w inj v).mpr ⟨⟨r,hr,hv⟩,left,right⟩)
  · intro a b
    rw [← removed_ports_models g.uncolorable g.colorable g.portA_mem g.portB_mem a b]
    constructor
    · rintro ⟨σ,model,left,right⟩
      exact ⟨σ ∘ name ∘ placedName g w,(local_coloring g hw inj observed σ).mp model,
        by simpa only [Function.comp_apply,placed_A,wireRegion] using left,
        by simpa only [Function.comp_apply,placed_B,wireRegion] using right⟩
    · rintro ⟨t,model,left,right⟩
      let σ := Function.extend (name ∘ placedName g w) t (fun _ => false)
      have back : σ ∘ name ∘ placedName g w = t :=
        Function.extend_comp (inj.comp (placed_injective g w)) _ _
      exact ⟨σ,(local_coloring g hw inj observed σ).mpr (back.symm ▸ model),
        by simpa only [Function.comp_apply,placed_A,wireRegion] using (congrFun back g.portA).trans left,
        by simpa only [Function.comp_apply,placed_B,wireRegion] using (congrFun back g.portB).trans right⟩

theorem shrink_wired_decreases {limit : Nat} (g : EqualityGadget limit) {f : CNF Nat} (hne : f ≠ [])
    {name : Nat → Nat} (inj : Function.Injective name) {input : CNF Nat}
    (observed : ∀ c, c ∈ input ↔ c ∈ (encodeRows (wiredRows g f)).relabel name) :
    (shrinkEquality (wireBudget g) input).numVars < input.numVars := by
  cases f with
  | nil => contradiction
  | cons r tail =>
    have first : (r,0) ∈ (r :: tail).zipIdx := by simp [List.zipIdx_cons]
    exact shrinkEquality_decreases (every_wire_recovers g (wire_slot first 0 (by decide)) inj observed)

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.every_wire_recovers
#print axioms CanonicalResidual.NAE.wire_interiors_disjoint
#print axioms CanonicalResidual.NAE.shrink_wired_decreases
