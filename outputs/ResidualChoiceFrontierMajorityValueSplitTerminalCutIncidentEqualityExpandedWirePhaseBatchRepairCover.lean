import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePhaseBatchRepair
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePhaseBatchRecovery

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch.Repair

open SignedSharing (Form Triple Source)
open Ports (Ends)
open NAE (Wire)

theorem visible_key {q : Query} {x : Nat} (used : x ∈ Pivot.names q.1) : x ∈ Ports.Closure.keys q :=
  List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ used))

private theorem pin_keys (q : Query) : q.2.1 ∈ Ports.Closure.keys q ∧ q.2.2 ∈ Ports.Closure.keys q :=
  ⟨List.mem_dedup.mpr List.mem_cons_self,List.mem_dedup.mpr (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private theorem checked_image_region {q : Query} {p : Ends} {c : Ports.Names} (ρ : Nat → Nat)
    (check : Ports.checkRegion q p c = true) (same : ρ p.1 = ρ p.2)
    (exposure : ∀ x ∈ c, x ∈ Ports.Closure.keys q → ∀ y ∉ c, y ∈ Ports.Closure.keys q →
      ρ x = ρ y → ρ x = ρ p.1) :
    IsolatedNames (relabelQuery ρ q) (ρ p.1,ρ p.1)
      (fun z => (∃ x ∈ c, x ∈ Ports.Closure.keys q ∧ ρ x = z) ∧ z ≠ ρ p.1) := by
  obtain ⟨_,_,lo,hi,closed⟩ := (Ports.checkRegion_exact ..).mp check
  refine ⟨fun _ h => ⟨h.2,h.2⟩,?_,?_⟩
  · intro z hz
    obtain ⟨⟨x,hx,key,h⟩,off⟩ := hz
    exact ⟨fun eq => off (h.symm.trans (exposure x hx key q.2.1 lo (pin_keys q).1 (h.trans eq))),
      fun eq => off (h.symm.trans (exposure x hx key q.2.2 hi (pin_keys q).2 (h.trans eq)))⟩
  · intro r hr z hz inside t ht
    obtain ⟨old,oldMem,rfl⟩ := List.mem_map.mp hr
    rw [names_rename] at hz ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    have inU : u ∈ c := by
      by_contra outside
      obtain ⟨x,hx,key,h⟩ := inside.1
      exact inside.2 (h.symm.trans (exposure x hx key u outside
        (visible_key (List.mem_flatMap.mpr ⟨old,oldMem,hu⟩)) h))
    have bodyMem : old ∈ Ports.body q.1 c :=
      List.mem_filter.mpr ⟨oldMem,(Ports.touches_exact ..).mpr ⟨u,hu,inU⟩⟩
    rcases closed old bodyMem v hv with inV | left | right
    · by_cases eq : ρ v = ρ p.1
      · exact .inr (.inl eq)
      · exact .inl ⟨⟨v,inV,visible_key (List.mem_flatMap.mpr ⟨old,oldMem,hv⟩),rfl⟩,eq⟩
    · exact .inr (.inl (congrArg ρ left))
    · exact .inr (.inl ((congrArg ρ right).trans same.symm))

theorem checked_body_disappears {q : Query} {p : Ends} {c : Ports.Names} (ρ : Nat → Nat)
    (check : Ports.checkRegion q p c = true) (same : ρ p.1 = ρ p.2)
    (anchor : p.1 ∈ Ports.Closure.keys q)
    (exposure : ∀ x ∈ c, x ∈ Ports.Closure.keys q → ∀ y ∉ c, y ∈ Ports.Closure.keys q →
      ρ x = ρ y → ρ x = ρ p.1) {r : Triple} (used : r ∈ Ports.body q.1 c) :
    Pivot.rename ρ r ∉ (Ports.SingleAttachment.reduce (relabelQuery ρ q)).1 := by
  have renamedKey : ρ p.1 ∈ Ports.Closure.keys (relabelQuery ρ q) := by
    rcases List.mem_cons.mp (List.mem_dedup.mp anchor) with pinL | tail
    · exact pinL ▸ (pin_keys (relabelQuery ρ q)).1
    rcases List.mem_cons.mp tail with pinR | row
    · exact pinR ▸ (pin_keys (relabelQuery ρ q)).2
    obtain ⟨old,oldMem,seen⟩ := List.mem_flatMap.mp row
    apply visible_key
    exact List.mem_flatMap.mpr ⟨Pivot.rename ρ old,List.mem_map_of_mem oldMem,
      by change ρ p.1 ∈ Names (Pivot.rename ρ old); rw [names_rename]; exact List.mem_map_of_mem seen⟩
  have h := (Ports.checkRegion_exact ..).mp check
  have listed : r ∈ q.1 := (List.mem_filter.mp used).1
  apply Ports.SingleAttachment.row_absent
  by_cases flat : ∀ x ∈ Names r, ρ x = ρ p.1
  · apply Or.inl
    have x := flat r.1 (by simp [Names,Pivot.rowNames])
    have y := flat r.2.1 (by simp [Names,Pivot.rowNames])
    rw [Ports.Closure.tautology,Bool.or_eq_true]
    exact .inl (beq_iff_eq.mpr (x.trans y.symm))
  · push Not at flat
    obtain ⟨x,hx,off⟩ := flat
    have owned : x ∈ c := (h.2.2.2.2 r used x hx).resolve_right
      (fun atPort => off (atPort.elim (congrArg ρ) (fun eq => (congrArg ρ eq).trans same.symm)))
    have region := checked_image_region ρ check same exposure
    have shown : ρ x ∈ Names (Pivot.rename ρ r) := by
      rw [names_rename]
      exact List.mem_map_of_mem hx
    have live : ρ x ∈ Pivot.names (relabelQuery ρ q).1 :=
      List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem listed,shown⟩
    have gathered := gathered_contains_isolated region ⟨⟨x,owned,visible_key
      (List.mem_flatMap.mpr ⟨r,listed,hx⟩),rfl⟩,off⟩ live
    exact .inr ⟨_,shown,Ports.SingleAttachment.removable_exact.mpr ⟨_,renamedKey,gathered⟩⟩

def name (limit : Nat) (q : Query) : Nat → Nat := Batch.representative (closure q (edges limit q))

theorem seeded_names_equal {limit : Nat} {q : Query} {p : Ends} (seeded : p ∈ edges limit q) :
    name limit q p.1 = name limit q p.2 := by
  apply (Batch.representative_exact ..).mpr
  apply Relation.ReflTransGen.single
  apply Or.inl
  apply closure_seed (q := q) (seed := edges limit q) _ seeded
  intro e he
  obtain ⟨l,r,_,_⟩ := edges_exact.mp he
  exact Ports.BoundedFree.portPairs_exact.mpr ⟨l,r⟩

set_option maxHeartbeats 500000 in
theorem seed_body_disappears {limit : Nat} {q : Query} {p : Ends} (seeded : p ∈ edges limit q)
    {r : Triple} (seen : r ∈ Ports.body q.1 (Ports.Bundle.gathered q p)) :
    Pivot.rename (name limit q) r ∉ (reduce limit q).1 := by
  have key := (edges_exact.mp seeded).1
  change Pivot.rename (name limit q) r ∉ (Ports.SingleAttachment.reduce (relabelQuery (name limit q) q)).1
  exact checked_body_disappears (name limit q) (Ports.Bundle.gathered_check q p)
    (seeded_names_equal seeded) key
    (fun x hx xkey y hy ykey same => closure_exposed seeded key hx xkey hy ykey same) seen

theorem wire_seed_after_shuffle {d : Nat} (g : OrientedWire d) (q : Query)
    {w : Wire} (used : w ∈ NAE.wires (labels q.1)) {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {f : Form} (order : f.Perm (relabelQuery ρ (wireTransform g q)).1) :
    let s : Query := (f,(relabelQuery ρ (wireTransform g q)).2)
    ∃ p ∈ edges (templateInterior g).length s,
      (p = (ρ (wirePorts w).1,ρ (wirePorts w).2) ∨ p = (ρ (wirePorts w).2,ρ (wirePorts w).1)) ∧
      ∀ r ∈ templateRows g, Pivot.rename (ρ ∘ NAE.placedName g.gadget w) r ∈
        Ports.body f (Ports.Bundle.gathered s p) := by
  let img := relabelQuery ρ (wireTransform g q)
  let s : Query := (f,img.2)
  let c := (wirePrivateNames g w).map ρ
  let p : Ends := (ρ (wirePorts w).1,ρ (wirePorts w).2)
  have apart : p.1 ≠ p.2 := fun eq => distinct_wire_ports w (inj eq)
  have owned := (finite_wire_isolated g q used).relabel inj
  have region : IsolatedNames s p (· ∈ c) := by
    refine ⟨fun x hx => owned.offPorts x (List.mem_map.mp hx),
      fun x hx => owned.offPins x (List.mem_map.mp hx),?_⟩
    intro r hr x hx xc y hy
    exact (owned.closed r (order.mem_iff.mp hr) x hx (List.mem_map.mp xc) y hy).imp List.mem_map.mpr id
  have copied (r : Triple) (key : r ∈ templateRows g) :
      Pivot.rename (ρ ∘ NAE.placedName g.gadget w) r ∈ Ports.body f c := by
    obtain ⟨old,mark⟩ := List.mem_filter.mp (relabelled_wire_rows_in_private_body g q used ρ r key)
    exact List.mem_filter.mpr ⟨order.mem_iff.mpr old,mark⟩
  have noModel : ¬ Pinned (Ports.body f c,p) := by
    have heard := recognizeWire_of_embedding (g := g) (p := (Ports.body f c,p)) (fn := ρ ∘ NAE.placedName g.gadget w)
      (.inl ⟨congrArg ρ (NAE.placed_A g.gadget w),congrArg ρ (NAE.placed_B g.gadget w)⟩) copied
    rintro ⟨a,valid,lo,hi⟩
    exact Bool.noConfusion (lo.symm.trans ((recognizeWire_equal heard valid).trans hi))
  obtain ⟨part,legit,_,failure⟩ := isolated_detects_equality (limit := (templateInterior g).length)
    region apart (by simp [c,wirePrivateNames]) noModel
  have touchesBoth := forced_names_live apart (fun a h =>
    ((Ports.boundary_exact _ p a).mp ⟨a,h,rfl,rfl⟩).resolve_right
      (Ports.BoundedPhase.inspect_negative legit failure).2)
  have key (v : Nat) (live : v ∈ Pivot.names (Ports.body f part)) : v ∈ Ports.Closure.keys s := by
    obtain ⟨r,hr,vrow⟩ := List.mem_flatMap.mp live
    exact visible_key (List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp hr).1,vrow⟩)
  have place {p' : Ends} (scope : IsolatedNames s p' (· ∈ c)) (r : Triple) (ht : r ∈ templateRows g) :
      Pivot.rename (ρ ∘ NAE.placedName g.gadget w) r ∈ Ports.body f (Ports.Bundle.gathered s p') := by
    obtain ⟨hr,mark⟩ := List.mem_filter.mp (copied r ht)
    obtain ⟨x,hx,xc⟩ := (Ports.touches_exact ..).mp mark
    exact List.mem_filter.mpr ⟨hr,(Ports.touches_exact ..).mpr
      ⟨x,hx,gathered_contains_isolated scope xc (List.mem_flatMap.mpr ⟨_,hr,hx⟩)⟩⟩
  rcases lt_or_gt_of_ne apart with up | down
  · exact ⟨p,edges_exact.mpr ⟨key _ touchesBoth.1,key _ touchesBoth.2,up,part,legit,failure⟩,
      .inl rfl,place region⟩
  · have other : part ∈ Ports.Bundle.withinPins s (p.2,p.1) := by rwa [components_swap]
    exact ⟨(p.2,p.1),edges_exact.mpr ⟨key _ touchesBoth.2,key _ touchesBoth.1,down,part,other,
      negative_swap legit failure⟩,.inr rfl,place region.swap⟩

set_option maxHeartbeats 650000 in
theorem all_wire_rows_disappear {d : Nat} (g : OrientedWire d) (q : Query)
    {w : Wire} (used : w ∈ NAE.wires (labels q.1)) {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {f : Form} (order : f.Perm (relabelQuery ρ (wireTransform g q)).1) {r : Triple}
    (inTemplate : r ∈ templateRows g) :
    let s : Query := (f,(relabelQuery ρ (wireTransform g q)).2)
    let limit := (templateInterior g).length
    Pivot.rename (name limit s) (Pivot.rename (ρ ∘ NAE.placedName g.gadget w) r) ∉ (reduce limit s).1 := by
  obtain ⟨p,seed,_,covers⟩ := wire_seed_after_shuffle g q used inj order
  exact seed_body_disappears seed (covers r inTemplate)

private theorem shuffled_wire_aliases {d : Nat} (g : OrientedWire d) (q : Query)
    {w : Wire} (used : w ∈ NAE.wires (labels q.1)) {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {f : Form} (order : f.Perm (relabelQuery ρ (wireTransform g q)).1) :
    let s : Query := (f,(relabelQuery ρ (wireTransform g q)).2)
    let rename := name (templateInterior g).length s
    rename (ρ (NAE.rootName w.2)) = rename (ρ (NAE.slotName w.1)) := by
  obtain ⟨p,seed,ends,_⟩ := wire_seed_after_shuffle g q used inj order
  have same := seeded_names_equal seed
  rcases ends with eq | eq
  · rw [eq] at same
    exact same
  · rw [eq] at same
    exact same.symm

private theorem reduced_rows_filter (q : Query) (limit : Nat) :
    let kept := fun r => !Ports.Closure.tautology r && !Ports.touches (Ports.SingleAttachment.removable (quotient limit q)) r
    (reduce limit q).1 = (q.1.map (Pivot.rename (name limit q))).filter kept := by
  change List.filter (fun r => !Ports.Closure.tautology r)
    (List.filter (fun r => !Ports.touches (Ports.SingleAttachment.removable (quotient limit q)) r) (quotient limit q).1) = _
  rw [List.filter_filter]
  rfl

section
attribute [local irreducible] name closure edges quotient reduce

set_option maxHeartbeats 900000 in
theorem shuffled_source_filter {d : Nat} (g : OrientedWire d) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) {f : Form}
    (order : f.Perm (relabelQuery ρ (wireTransform g q)).1) :
    let s : Query := (f,(relabelQuery ρ (wireTransform g q)).2)
    let limit := (templateInterior g).length
    ∃ keep : Triple → Bool, (reduce limit s).1.Perm
      ((q.1.map (Pivot.rename (name limit s ∘ ρ ∘ NAE.rootName))).filter keep) := by
  let s : Query := (f,(relabelQuery ρ (wireTransform g q)).2)
  let limit := (templateInterior g).length
  let rename := name limit s
  let keep := fun r => !Ports.Closure.tautology r && !Ports.touches (Ports.SingleAttachment.removable (quotient limit s)) r
  let tail := (NAE.wires (labels q.1)).flatMap (NAE.wireRows g.gadget)
  have atWire (w : Wire) (hw : w ∈ NAE.wires (labels q.1)) :
      (rename ∘ ρ) (NAE.rootName w.2) = (rename ∘ ρ) (NAE.slotName w.1) :=
    shuffled_wire_aliases g q hw inj order
  have base : (((NAE.baseRows (labels q.1)).map rowOfNames).map (Pivot.rename ρ)).map (Pivot.rename rename) =
      q.1.map (Pivot.rename (rename ∘ ρ ∘ NAE.rootName)) := by
    rw [List.map_map]
    exact wired_base_restores q.1 (rename ∘ ρ) atWire
  have empty : ((((tail.map rowOfNames).map (Pivot.rename ρ)).map (Pivot.rename rename)).filter keep) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t member retains
    obtain ⟨tr,mem1,rfl⟩ := List.mem_map.mp member
    obtain ⟨r,mem2,rfl⟩ := List.mem_map.mp mem1
    obtain ⟨ns,mem3,rfl⟩ := List.mem_map.mp mem2
    obtain ⟨w,hw,wire⟩ := List.mem_flatMap.mp mem3
    obtain ⟨rs,hrs,rfl⟩ := List.mem_map.mp wire
    have shape := relabel_rowOfNames (g.gadget.rowShape rs hrs).1 (NAE.placedName g.gadget w)
    have absent := all_wire_rows_disappear g q hw inj order
      (List.mem_map_of_mem (f := rowOfNames) hrs : rowOfNames rs ∈ templateRows g)
    apply absent
    rw [reduced_rows_filter]
    change Pivot.rename rename (Pivot.rename (ρ ∘ NAE.placedName g.gadget w) (rowOfNames rs)) ∈
      (f.map (Pivot.rename rename)).filter keep
    have eq : Pivot.rename ρ (rowOfNames (rs.map (NAE.placedName g.gadget w))) =
        Pivot.rename (ρ ∘ NAE.placedName g.gadget w) (rowOfNames rs) := by rw [shape]; rfl
    rw [← eq]
    refine List.mem_filter.mpr ⟨List.mem_map_of_mem (order.mem_iff.mpr ?_),retains⟩
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨w,hw,List.mem_map_of_mem hrs⟩)))
  refine ⟨keep,?_⟩
  change (reduce limit s).1.Perm ((q.1.map (Pivot.rename (rename ∘ ρ ∘ NAE.rootName))).filter keep)
  rw [reduced_rows_filter]
  have shuffled := (order.map (Pivot.rename rename)).filter keep
  change ((f.map (Pivot.rename rename)).filter keep).Perm
    (((((NAE.baseRows (labels q.1) ++ tail).map rowOfNames).map
      (Pivot.rename ρ)).map (Pivot.rename rename)).filter keep) at shuffled
  rwa [List.map_append,List.map_append,List.map_append,List.filter_append,base,empty,List.append_nil] at shuffled

theorem shuffled_row_bound {d : Nat} (g : OrientedWire d) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) {f : Form}
    (order : f.Perm (relabelQuery ρ (wireTransform g q)).1) :
    let s : Query := (f,(relabelQuery ρ (wireTransform g q)).2)
    (reduce (templateInterior g).length s).1.length ≤ q.1.length := by
  obtain ⟨keep,rows⟩ := shuffled_source_filter g q inj order
  dsimp only
  rw [rows.length_eq]
  exact (List.length_filter_le ..).trans_eq (List.length_map _)

theorem shuffled_removed_at_least {d : Nat} (g : OrientedWire d) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) {f : Form}
    (order : f.Perm (relabelQuery ρ (wireTransform g q)).1) :
    let s : Query := (f,(relabelQuery ρ (wireTransform g q)).2)
    q.1.length * (3*g.gadget.rows.length) + (reduce (templateInterior g).length s).1.length ≤ f.length := by
  have before : f.length = q.1.length * (1+3*g.gadget.rows.length) := by
    refine order.length_eq.trans ?_
    change ((wiredForm g q.1).map (Pivot.rename ρ)).length = _
    rw [List.length_map,wiredForm_row_count]
  have kept := shuffled_row_bound g q inj order
  dsimp only at kept ⊢
  rw [before,Nat.mul_add,Nat.mul_one]
  omega

theorem shuffled_pinned {d : Nat} (g : OrientedWire d) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) {f : Form}
    (order : f.Perm (relabelQuery ρ (wireTransform g q)).1) :
    let s : Query := (f,(relabelQuery ρ (wireTransform g q)).2)
    Pinned (reduce (templateInterior g).length s) ↔ Pinned q := by
  let original := wireTransform g q
  let image := relabelQuery ρ original
  let s : Query := (f,image.2)
  have shuffled : Pinned s ↔ Pinned image := by
    constructor
    · rintro ⟨a,holds,lo,hi⟩
      exact ⟨a,fun r hr => holds r (order.mem_iff.mpr hr),lo,hi⟩
    · rintro ⟨a,holds,lo,hi⟩
      exact ⟨a,fun r hr => holds r (order.mem_iff.mp hr),lo,hi⟩
  have renamed : Pinned image ↔ Pinned original := by
    refine ⟨?_,relabelled_pinned inj⟩
    rintro ⟨a,holds,lo,hi⟩
    exact ⟨a ∘ ρ,fun r hr => holds _ (List.mem_map_of_mem hr),lo,hi⟩
  exact (reduce_pinned ..).trans (shuffled.trans (renamed.trans (wireTransform_exact ..)))

end

private def crossingFixture : Query := ([(0,1,1),(2,0,1),(3,0,0)],0,3)

private def crossingEdges : Merge.Edges := [(0,1),(2,3)]

private theorem crossingEdges_sound (a : Nat → Bool) (works : Source crossingFixture.1 a) :
    Anchors.Respect crossingEdges a := by
  have lo := works (0,1,1) (by decide)
  have fold : a 0 = a 1 := lo.elim id id
  have mid := works (2,0,1) (by decide)
  have inside : a 2 = a 0 := mid.elim id (fun eq => eq.trans fold.symm)
  have hi := works (3,0,0) (by decide)
  have outside : a 3 = a 0 := hi.elim id id
  intro e used
  have which : e = (0,1) ∨ e = (2,3) := by simpa [crossingEdges] using used
  rcases which with rfl | rfl
  · exact fold
  · exact inside.trans outside.symm

set_option maxHeartbeats 650000 in
theorem crossing_fixture :
    (∀ a, Source crossingFixture.1 a → Anchors.Respect crossingEdges a) ∧
    (2,0,0) ∈ (Ports.SingleAttachment.reduce (Batch.renameQuery crossingFixture (Batch.aliases crossingEdges))).1 ∧
    (Ports.SingleAttachment.reduce (Batch.renameQuery crossingFixture
      (Batch.aliases (closure crossingFixture crossingEdges)))).1 = [] := by
  exact ⟨crossingEdges_sound,by decide +kernel,by decide +kernel⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch.Repair
