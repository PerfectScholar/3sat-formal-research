import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparator
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierComponentsGeometry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator

open Merge (Arc Walk connected_exact)
open SignedSharing (Form Triple)
open IncidentEquality.Batch (lookup renameQuery)

set_option maxHeartbeats 1200000

def OffPins (pins : Ports.Ends) (x : Nat) : Prop := x ≠ pins.1 ∧ x ≠ pins.2

def retained (pins : Ports.Ends) (ks : List Nat) (x : Nat) : Bool :=
  !Ports.isPort pins x && !ks.contains x

theorem off_test {pins : Ports.Ends} {x : Nat} :
    (!Ports.isPort pins x) = true ↔ OffPins pins x := by
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr (Ports.isPort_exact pins x)).trans not_or

theorem retained_exact {pins : Ports.Ends} {ks : List Nat} {x : Nat} :
    retained pins ks x = true ↔ OffPins pins x ∧ x ∉ ks := by
  simp [retained,OffPins,Ports.isPort,beq_eq_false_iff_ne]

structure BoundaryRenaming (pins : Ports.Ends) (ks : List Nat) (ρ : Nat → Nat) : Prop where
  off : ∀ x, x ∉ ks → ρ x = x
  onto : ∀ x ∈ ks, ρ x = pins.1 ∨ ρ x = pins.2

theorem renaming_shape (pins : Ports.Ends) {ks : List Nat} {word : List Bool}
    (unique : ks.Nodup) (full : word.length = ks.length) :
    BoundaryRenaming pins ks (lookup (labels pins ks word)) :=
  ⟨fun _ h => lookup_label_outside h,fun _ h => lookup_label_inside unique full h⟩

theorem visible_image {pins : Ports.Ends} {ks : List Nat} {ρ : Nat → Nat}
    (shape : BoundaryRenaming pins ks ρ) {x : Nat} :
    OffPins pins (ρ x) ↔ OffPins pins x ∧ x ∉ ks := by
  constructor
  · intro visible
    have outside : x ∉ ks := fun inside => (shape.onto x inside).elim visible.1 visible.2
    simpa only [shape.off x outside] using And.intro visible outside
  · rintro ⟨visible,outside⟩
    simpa only [shape.off x outside] using visible

theorem visible_preimage {pins : Ports.Ends} {ks : List Nat} {ρ : Nat → Nat}
    (shape : BoundaryRenaming pins ks ρ) {x y : Nat} (visible : OffPins pins y) :
    ρ x = y ↔ x = y ∧ x ∉ ks := by
  constructor
  · intro eq
    have other := (visible_image shape).mp (eq ▸ visible : OffPins pins (ρ x))
    exact ⟨(shape.off x other.2).symm.trans eq,other.2⟩
  · rintro ⟨eq,outside⟩
    exact (shape.off x outside).trans eq

private theorem row_names_map (ρ : Nat → Nat) (r : Triple) :
    Pivot.rowNames (Pivot.rename ρ r) = (Pivot.rowNames r).map ρ := rfl

theorem visible_row {pins : Ports.Ends} {ks : List Nat} {ρ : Nat → Nat}
    (shape : BoundaryRenaming pins ks ρ) {r : Triple} {x : Nat} (off : OffPins pins x) :
    x ∈ Pivot.rowNames (Pivot.rename ρ r) ↔ x ∈ Pivot.rowNames r ∧ x ∉ ks := by
  rw [row_names_map]
  constructor
  · intro used
    obtain ⟨y,found,eq⟩ := List.mem_map.mp used
    obtain ⟨rfl,notMoved⟩ := (visible_preimage shape off).mp eq
    exact ⟨found,notMoved⟩
  · rintro ⟨used,notMoved⟩
    exact List.mem_map.mpr ⟨x,used,shape.off x notMoved⟩

private theorem form_names_map (ρ : Nat → Nat) (f : Form) :
    Pivot.names (f.map (Pivot.rename ρ)) = (Pivot.names f).map ρ := by
  unfold Pivot.names
  simp only [List.flatMap_map,List.map_flatMap,row_names_map]

theorem interior_names_shared {pins : Ports.Ends} {ks : List Nat} {ρ : Nat → Nat}
    (shape : BoundaryRenaming pins ks ρ) (f : Form) :
    Ports.interiorNames (f.map (Pivot.rename ρ)) pins = (Pivot.names f).filter (retained pins ks) := by
  rw [Ports.interiorNames,form_names_map,List.filter_map]
  have eq : (fun x => !Ports.isPort pins (ρ x)) = retained pins ks := by
    funext x
    exact Bool.eq_iff_iff.mpr (off_test.trans ((visible_image shape).trans retained_exact.symm))
  change List.map ρ ((Pivot.names f).filter (fun x => !Ports.isPort pins (ρ x))) = _
  rw [eq]
  calc
    _ = ((Pivot.names f).filter (retained pins ks)).map id :=
      List.map_congr_left (fun x used => shape.off x (retained_exact.mp (List.mem_filter.mp used).2).2)
    _ = _ := List.map_id _

private theorem interior_link {f : Form} {pins : Ports.Ends} {r : Triple} (used : r ∈ f)
    {x y : Nat} (hx : x ∈ Pivot.rowNames r) (hy : y ∈ Pivot.rowNames r) (apart : x ≠ y)
    (offX : OffPins pins x) (offY : OffPins pins y) :
    Arc (Ports.interiorGraph f pins) x y := by
  exact (Ports.primal_link used hx hy apart).imp
    (fun on => Branch.mem_withoutVertex.mpr
      ⟨Branch.mem_withoutVertex.mpr ⟨on,offX.1,offY.1⟩,offX.2,offY.2⟩)
    (fun on => Branch.mem_withoutVertex.mpr
      ⟨Branch.mem_withoutVertex.mpr ⟨on,offY.1,offX.1⟩,offY.2,offX.2⟩)

private theorem transfer_arc {pins : Ports.Ends} {ks : List Nat} {ρ σ : Nat → Nat}
    (a : BoundaryRenaming pins ks ρ) (b : BoundaryRenaming pins ks σ) {f : Form}
    {x y : Nat} (on : Arc (Ports.interiorGraph (f.map (Pivot.rename ρ)) pins) x y) :
    Walk (Ports.interiorGraph (f.map (Pivot.rename σ)) pins) x y := by
  by_cases eq : x = y
  · subst y
    exact .refl
  · obtain ⟨offX,offY,moved,used,hx,hy⟩ := Components.interior_edge_row
      (q := (f.map (Pivot.rename ρ),pins)) on
    obtain ⟨r,original,rfl⟩ := List.mem_map.mp used
    exact Relation.ReflTransGen.single (interior_link (List.mem_map_of_mem (f := Pivot.rename σ) original)
      ((visible_row b offX).mpr ((visible_row a offX).mp hx))
      ((visible_row b offY).mpr ((visible_row a offY).mp hy)) eq offX offY)

theorem interior_walk_shared {pins : Ports.Ends} {ks : List Nat} {ρ σ : Nat → Nat}
    (a : BoundaryRenaming pins ks ρ) (b : BoundaryRenaming pins ks σ) {f : Form} (x y : Nat) :
    Walk (Ports.interiorGraph (f.map (Pivot.rename ρ)) pins) x y ↔
      Walk (Ports.interiorGraph (f.map (Pivot.rename σ)) pins) x y := by
  have move {μ ν : Nat → Nat} (p : BoundaryRenaming pins ks μ) (q : BoundaryRenaming pins ks ν)
      (path : Walk (Ports.interiorGraph (f.map (Pivot.rename μ)) pins) x y) :
      Walk (Ports.interiorGraph (f.map (Pivot.rename ν)) pins) x y := by
    induction path with
    | refl => exact .refl
    | tail _ hop ih => exact ih.trans (transfer_arc p q hop)
  exact ⟨move a b,move b a⟩

theorem parts_renaming_shared {pins : Ports.Ends} {ks : List Nat} {ρ σ : Nat → Nat}
    (a : BoundaryRenaming pins ks ρ) (b : BoundaryRenaming pins ks σ) (f : Form) :
    Ports.parts (f.map (Pivot.rename ρ)) pins = Ports.parts (f.map (Pivot.rename σ)) pins := by
  unfold Ports.parts
  rw [interior_names_shared a,interior_names_shared b]
  apply congrArg List.dedup
  apply List.map_congr_left
  intro seed _
  apply List.filter_congr
  intro x _
  exact Bool.eq_iff_iff.mpr ((connected_exact ..).trans
    ((interior_walk_shared a b seed x).trans (connected_exact ..).symm))

theorem parts_conditioned_shared {q : Query} {ks : List Nat} {u w : List Bool}
    (unique : ks.Nodup) (hi : q.2.1 ∉ ks) (lo : q.2.2 ∉ ks)
    (fullU : u.length = ks.length) (fullW : w.length = ks.length) :
    Ports.parts (conditioned q ks u).1 (conditioned q ks u).2 =
      Ports.parts (conditioned q ks w).1 (conditioned q ks w).2 := by
  rw [conditioned_pins hi lo u,conditioned_pins hi lo w]
  exact parts_renaming_shared (renaming_shape q.2 unique fullU) (renaming_shape q.2 unique fullW) q.1

theorem body_renaming_shared {pins : Ports.Ends} {ks : List Nat} {ρ : Nat → Nat}
    (shape : BoundaryRenaming pins ks ρ) (f : Form) {region : List Nat}
    (inside : ∀ x ∈ region, retained pins ks x = true) :
    Ports.body (f.map (Pivot.rename ρ)) region = (Ports.body f region).map (Pivot.rename ρ) := by
  unfold Ports.body
  rw [List.filter_map]
  apply congrArg (List.map (Pivot.rename ρ))
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  change Ports.touches region (Pivot.rename ρ r) = true ↔ Ports.touches region r = true
  rw [Ports.touches_exact,Ports.touches_exact]
  constructor
  · rintro ⟨x,hx,used⟩
    exact ⟨x,((visible_row shape (retained_exact.mp (inside x used)).1).mp hx).1,used⟩
  · rintro ⟨x,hx,used⟩
    obtain ⟨off,notMoved⟩ := retained_exact.mp (inside x used)
    exact ⟨x,(visible_row shape off).mpr ⟨hx,notMoved⟩,used⟩

def groundBefore (pins : Ports.Ends) (ks : List Nat) (f : Form) : Form :=
  f.filter fun r => (Pivot.rowNames r).all fun x => !retained pins ks x

theorem ground_renaming_shared {pins : Ports.Ends} {ks : List Nat} {ρ : Nat → Nat}
    (shape : BoundaryRenaming pins ks ρ) (f : Form) :
    Ports.ground (f.map (Pivot.rename ρ)) pins = (groundBefore pins ks f).map (Pivot.rename ρ) := by
  unfold Ports.ground groundBefore
  rw [List.filter_map]
  apply congrArg (List.map (Pivot.rename ρ))
  apply List.filter_congr
  intro r _
  change (Pivot.rowNames (Pivot.rename ρ r)).all (Ports.isPort pins) =
    (Pivot.rowNames r).all (fun x => !retained pins ks x)
  rw [row_names_map,List.all_map]
  apply congrArg ((Pivot.rowNames r).all)
  funext x
  have passes : (!Ports.isPort pins (ρ x)) = retained pins ks x :=
    Bool.eq_iff_iff.mpr (off_test.trans ((visible_image shape).trans retained_exact.symm))
  change Ports.isPort pins (ρ x) = !retained pins ks x
  have eq := congrArg Bool.not passes
  simpa only [Bool.not_not] using eq

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
