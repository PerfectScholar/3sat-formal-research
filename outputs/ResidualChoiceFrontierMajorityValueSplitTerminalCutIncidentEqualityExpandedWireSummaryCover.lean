import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireSummary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source rowHolds)
open NAE (Wire)

private theorem singleton_off {f : Form} {x : Nat} (absent : x ∉ Pivot.names f) :
    Source f (fun v => v == x) := by
  intro r used
  have off (n : Nat) (live : n ∈ Names r) : n ≠ x :=
    fun eq => absent (eq ▸ List.mem_flatMap.mpr ⟨r,used,live⟩)
  obtain ⟨a,b,c⟩ := r
  have oa := off a (by simp [Names,Pivot.rowNames])
  have ob := off b (by simp [Names,Pivot.rowNames])
  exact Or.inl (by simp [oa,ob])

theorem forced_names_live {f : Form} {x y : Nat} (apart : x ≠ y)
    (forced : ∀ a, Source f a → a x = a y) : x ∈ Pivot.names f ∧ y ∈ Pivot.names f := by
  constructor
  · by_contra no
    have bad := forced _ (singleton_off no)
    change (x == x) = (y == x) at bad
    simp [apart.symm] at bad
  · by_contra no
    have bad := forced _ (singleton_off no)
    change (x == y) = (y == y) at bad
    simp [apart] at bad

theorem templateRows_nonempty {limit : Nat} (g : OrientedWire limit) : templateRows g ≠ [] := by
  have active := (forced_names_live g.gadget.apart g.equalPorts).1
  intro nothing
  change g.gadget.portA ∈ Pivot.names (templateRows g) at active
  rw [nothing] at active
  exact List.not_mem_nil active

theorem wire_body_recognized {limit : Nat} (g : OrientedWire limit) (q : Query)
    {w : Wire} (used : w ∈ NAE.wires (labels q.1)) {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {p : Ports.Ends} (ends : p = (ρ (wirePorts w).1,ρ (wirePorts w).2) ∨
      p = (ρ (wirePorts w).2,ρ (wirePorts w).1)) :
    let image := relabelQuery ρ (wireTransform g q)
    recognizeWire g (Ports.body image.1 (Ports.Bundle.gathered image p),p) = true := by
  dsimp only
  apply recognizeWire_of_embedding (fn := ρ ∘ NAE.placedName g.gadget w)
  · rcases ends with rfl | rfl
    · exact Or.inl ⟨congrArg ρ (NAE.placed_A g.gadget w),congrArg ρ (NAE.placed_B g.gadget w)⟩
    · exact Or.inr ⟨congrArg ρ (NAE.placed_A g.gadget w),congrArg ρ (NAE.placed_B g.gadget w)⟩
  · exact gathered_contains_relabelled_wire g q used inj ends

theorem wire_body_can_be_deleted {limit : Nat} (g : OrientedWire limit) (q : Query)
    {w : Wire} (used : w ∈ NAE.wires (labels q.1)) {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {p : Ports.Ends} (ends : p = (ρ (wirePorts w).1,ρ (wirePorts w).2) ∨
      p = (ρ (wirePorts w).2,ρ (wirePorts w).1)) :
    let image := relabelQuery ρ (wireTransform g q)
    inspectWire g (image,p) =
      some (Ports.Closure.summarized image p (Ports.Bundle.gathered image p) false) := by
  dsimp only
  have hit := wire_body_recognized g q used inj ends
  obtain ⟨r,live⟩ := List.exists_mem_of_ne_nil _ (templateRows_nonempty g)
  have copied := gathered_contains_relabelled_wire g q used inj ends r live
  have nonempty : Ports.body (relabelQuery ρ (wireTransform g q)).1
      (Ports.Bundle.gathered (relabelQuery ρ (wireTransform g q)) p) ≠ [] := by
    intro none
    rw [none] at copied
    exact List.not_mem_nil copied
  simp [inspectWire,nonempty,hit]

theorem distinct_wire_ports (w : Wire) : (wirePorts w).1 ≠ (wirePorts w).2 := by
  intro eq
  change NAE.codeName (.inl w.2) = NAE.codeName (.inr (w.1,0)) at eq
  cases NAE.code_injective eq

theorem wires_of_nonempty {f : Form} (present : f ≠ []) : ∃ w, w ∈ NAE.wires (labels f) := by
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ present
  have base : labelRow r ∈ labels f := List.mem_map_of_mem used
  have names : labelRow r ∈ (labels f).zipIdx.map Prod.fst := by simpa using base
  obtain ⟨p,live,_⟩ := List.mem_map.mp names
  exact ⟨_,NAE.wire_slot live 0 (by decide)⟩

theorem selectWire_image_nonempty {limit : Nat} (g : OrientedWire limit) (q : Query)
    (present : q.1 ≠ []) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    ∃ out, selectWire g (relabelQuery ρ (wireTransform g q)) = some out := by
  let image := relabelQuery ρ (wireTransform g q)
  obtain ⟨w,used⟩ := wires_of_nonempty present
  let x := ρ (wirePorts w).1
  let y := ρ (wirePorts w).2
  let p : Ports.Ends := (min x y,max x y)
  have apart : x ≠ y := fun eq => distinct_wire_ports w (inj eq)
  have ends : p = (x,y) ∨ p = (y,x) := by
    rcases Nat.le_total x y with before | after
    · exact Or.inl (by simp [p,min_eq_left before,max_eq_right before])
    · exact Or.inr (by simp [p,min_eq_right after,max_eq_left after])
  have less : p.1 < p.2 := by
    rcases lt_or_gt_of_ne apart with l | r
    · simpa [p,min_eq_left l.le,max_eq_right l.le] using l
    · simpa [p,min_eq_right r.le,max_eq_left r.le] using r
  have heard := wire_body_recognized g q used inj ends
  have live := forced_names_live (Nat.ne_of_lt less)
    (fun _ model => recognizeWire_equal heard model)
  have in_image (n : Nat) (active : n ∈ Pivot.names (Ports.body image.1 (Ports.Bundle.gathered image p))) :
      n ∈ Ports.Closure.keys image := by
    obtain ⟨r,inBody,hr⟩ := List.mem_flatMap.mp active
    exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp inBody).1,hr⟩)))
  have candidate := Ports.Closure.pairs_exact.mpr ⟨in_image _ live.1,in_image _ live.2,less⟩
  have hit := wire_body_can_be_deleted g q used inj ends
  cases outcome : selectWire g image with
  | some out => exact ⟨out,rfl⟩
  | none =>
    have failed := List.findSome?_eq_none_iff.mp outcome p candidate
    rw [hit] at failed
    cases failed

def recenteredControl {limit : Nat} (g : OrientedWire limit) : Form :=
  (templateRows g).map (fun r => if r.1 = g.gadget.portA then Ports.rotate r else r)

theorem recentered_same_support {limit : Nat} (g : OrientedWire limit) :
    (recenteredControl g).map (fun r => (Names r).toFinset) =
      (templateRows g).map (fun r => (Names r).toFinset) := by
  unfold recenteredControl
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨x,y,z⟩ _
  by_cases head : x = g.gadget.portA
  · ext n
    simp [head,Ports.rotate,Names,Pivot.rowNames,or_left_comm]
  · simp [head]

theorem recentered_control_pinned {limit : Nat} (g : OrientedWire limit) :
    Pinned (recenteredControl g,g.gadget.portA,g.gadget.portB) := by
  let n := g.gadget.portA
  let a (x : Nat) : Bool := x == n
  refine ⟨a,?_,by simp [a,n],by simp [a,n,g.gadget.apart.symm]⟩
  intro r used
  obtain ⟨t,live,rfl⟩ := List.mem_map.mp used
  obtain ⟨ns,nsLive,rfl⟩ := List.mem_map.mp live
  obtain ⟨width,unique⟩ := g.gadget.rowShape ns nsLive
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp width
  have apart : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    simpa [List.nodup_cons,not_or,and_assoc] using unique
  change rowHolds (if x = n then Ports.rotate (x,y,z) else (x,y,z)) a
  by_cases first : x = n
  · rw [ite_eq_left first]
    have last : z ≠ n := fun same => apart.2.1 (first.trans same.symm)
    have middle : y ≠ n := fun same => apart.1 (first.trans same.symm)
    exact Or.inr (by simp [a,middle,last,Ports.rotate])
  · rw [ite_eq_right first]
    by_cases middle : y = n
    · have last : z ≠ n := fun eq => apart.2.2 (middle.trans eq.symm)
      exact Or.inr (by simp [a,first,last])
    · exact Or.inl (by simp [a,first,middle])

theorem comparison_distinguished {limit : Nat} (g : OrientedWire limit) :
    recognizeWire g (templateRows g,g.gadget.portA,g.gadget.portB) = true ∧
      recognizeWire g (recenteredControl g,g.gadget.portA,g.gadget.portB) = false := by
  constructor
  · exact recognizeWire_of_embedding (fn := id) (Or.inl ⟨rfl,rfl⟩) (by
      rintro ⟨x,y,z⟩ used
      exact used)
  · apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨a,model,yes,no⟩ := recentered_control_pinned g
    exact Bool.noConfusion (yes.symm.trans ((recognizeWire_equal found model).trans no))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
