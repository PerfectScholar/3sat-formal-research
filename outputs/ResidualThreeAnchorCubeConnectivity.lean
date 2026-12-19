import ResidualThreeAnchorCube
import ResidualPortedLinearOnePort

namespace CanonicalResidual.ThreeAnchorCube

open Cslib.Logic.PL
open PortedLinearPadding.OnePort (Linked)

set_option maxHeartbeats 2200000
set_option maxRecDepth 18500

private def setX (v x : Nat) : Nat := x + 3*(v/3%3) + 9*(v/9)
private def setY (v y : Nat) : Nat := v%3 + 3*y + 9*(v/9)
private def setZ (v z : Nat) : Nat := v%3 + 3*(v/3%3) + 9*z

private def onLine (v w : Nat) : Bool :=
  PortedCube.table.any (fun r => r.any (fun l => l.1 == v) && r.any (fun l => l.1 == w))

private theorem onLine_sound {v w : Nat} (hit : onLine v w = true) : Linked PortedCube.table v w := by
  obtain ⟨r,hr,both⟩ := List.any_eq_true.mp hit
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨⟨x,b⟩,hx,xb⟩ := List.any_eq_true.mp left
  obtain ⟨⟨y,c⟩,hy,yb⟩ := List.any_eq_true.mp right
  change (x == v) = true at xb
  change (y == w) = true at yb
  exact ⟨r,hr,b,c,(beq_iff_eq.mp xb) ▸ hx,(beq_iff_eq.mp yb) ▸ hy⟩

private theorem axes (v t : Nat) (hv : v < 27) (ht : t < 3) :
    Linked PortedCube.table v (setX v t) ∧ Linked PortedCube.table v (setY v t) ∧
      Linked PortedCube.table v (setZ v t) := by
  have all : (List.range 27).all (fun v => (List.range 3).all (fun t =>
      onLine v (setX v t) && onLine v (setY v t) && onLine v (setZ v t))) = true := by decide +kernel
  have bits := List.all_eq_true.mp (List.all_eq_true.mp all v (List.mem_range.mpr hv)) t (List.mem_range.mpr ht)
  obtain ⟨⟨x,y⟩,z⟩ := Bool.and_eq_true_iff.mp bits |>.imp_left Bool.and_eq_true_iff.mp
  exact ⟨onLine_sound x,onLine_sound y,onLine_sound z⟩

private theorem linked_symm {f : CNF Nat} {v w : Nat} (e : Linked f v w) : Linked f w v := by
  obtain ⟨r,hr,b,c,l,q⟩ := e
  exact ⟨r,hr,c,b,q,l⟩

private theorem base_connected_two {h j u v : Nat} (hu : u < 27) (hv : v < 27)
    (uOff : u ≠ h ∧ u ≠ j) (vOff : v ≠ h ∧ v ≠ j) {mark : Nat → Prop} (start : mark u)
    (spread : ∀ x y, (x ≠ h ∧ x ≠ j) → (y ≠ h ∧ y ≠ j) →
      Linked PortedCube.table x y → mark x → mark y) : mark v := by
  let t : Nat := if h%3 ≠ 0 ∧ j%3 ≠ 0 then 0 else if h%3 ≠ 1 ∧ j%3 ≠ 1 then 1 else 2
  have choice : t < 3 ∧ t ≠ h%3 ∧ t ≠ j%3 := by
    unfold t
    split
    · omega
    · split <;> omega
  let p := setX u t
  let q := setY p (v/3%3)
  let r := setZ q (v/9)
  have ps : p < 27 := by unfold p setX; omega
  have qs : q < 27 := by unfold q setY; omega
  have px : p%3 = t := by unfold p setX; omega
  have qx : q%3 = t := by unfold q setY; omega
  have rx : r%3 = t := by unfold r setZ; omega
  have endEq : r = setX v t := by unfold r q setZ setY setX; omega
  have away (w : Nat) (eq : w%3 = t) : w ≠ h ∧ w ≠ j := by omega
  have atP := spread u p uOff (away _ px) (axes u t hu choice.1).1 start
  have atQ := spread p q (away _ px) (away _ qx) (axes p (v/3%3) ps (by omega)).2.1 atP
  have atR := spread q r (away _ qx) (away _ rx) (axes q (v/9) qs (by omega)).2.2 atQ
  exact spread r v (away _ rx) vOff (linked_symm (endEq.symm ▸ (axes v t hv choice.1).1)) atR

private theorem edge_in_copy {n i v w : Nat} (hi : i < n) (edge : Linked PortedCube.table v w) :
    Linked (table n) (place i v) (place i w) := by
  obtain ⟨r,hr,b,c,first,last⟩ := edge
  exact ⟨_,copy_row hi hr,b,c,List.mem_map_of_mem (f := Prod.map (place i) id) first,
    List.mem_map_of_mem (f := Prod.map (place i) id) last⟩


private theorem choose_hole (i hole : Nat) :
    ∃ d,(∀ v < 27, v = d ↔ place i v = hole) := by
  by_cases found : ∃ d < 27,place i d = hole
  · obtain ⟨d,_,eq⟩ := found
    exact ⟨d,fun v _ => ⟨fun e => e.symm ▸ eq,fun e => place_inj i (e.trans eq.symm)⟩⟩
  · exact ⟨27,fun v hv => ⟨(fun h => (ne_of_lt hv h).elim),fun eq => (found ⟨v,hv,eq⟩).elim⟩⟩

private theorem copy_connected_two {n i h j u v : Nat} (hi : i < n) (hu : u < 27) (hv : v < 27)
    (left : place i u ≠ h ∧ place i u ≠ j) (right : place i v ≠ h ∧ place i v ≠ j)
    {mark : Nat → Prop} (start : mark (place i u))
    (spread : ∀ x y, (x ≠ h ∧ x ≠ j) → (y ≠ h ∧ y ≠ j) →
      Linked (table n) x y → mark x → mark y) : mark (place i v) := by
  obtain ⟨p,marksP⟩ := choose_hole i h
  obtain ⟨q,marksQ⟩ := choose_hole i j
  apply base_connected_two hu hv
    ⟨fun e => left.1 ((marksP u hu).mp e),fun e => left.2 ((marksQ u hu).mp e)⟩
    ⟨fun e => right.1 ((marksP v hv).mp e),fun e => right.2 ((marksQ v hv).mp e)⟩ start
  intro x y awayX awayY edge reached
  obtain ⟨r,hr,b,c,hb,hc⟩ := edge
  have xs := PortedCube.table_range (CNF.mem_vars.mpr ⟨r,hr,b,hb⟩)
  have ys := PortedCube.table_range (CNF.mem_vars.mpr ⟨r,hr,c,hc⟩)
  exact spread _ _ ⟨fun e => awayX.1 ((marksP x xs).mpr e),fun e => awayX.2 ((marksQ x xs).mpr e)⟩
    ⟨fun e => awayY.1 ((marksP y ys).mpr e),fun e => awayY.2 ((marksQ y ys).mpr e)⟩
    (edge_in_copy hi ⟨r,hr,b,c,hb,hc⟩) reached

theorem connected_two {n h j u v : Nat} (hu : u ∈ (table n).vars) (hv : v ∈ (table n).vars)
    (left : u ≠ h ∧ u ≠ j) (right : v ≠ h ∧ v ≠ j) {mark : Nat → Prop} (start : mark u)
    (spread : ∀ x y, (x ≠ h ∧ x ≠ j) → (y ≠ h ∧ y ≠ j) →
      Linked (table n) x y → mark x → mark y) : mark v := by
  obtain ⟨i,hi,x,hx,rfl⟩ := var_origin hu
  obtain ⟨s,hs,y,hy,rfl⟩ := var_origin hv
  let z : Nat := if h ≠ 0 ∧ j ≠ 0 then 0 else if h ≠ 5 ∧ j ≠ 5 then 5 else 7
  have good : z ∈ ports ∧ z ≠ h ∧ z ≠ j := by
    unfold z
    split
    · simp [ports]; omega
    · split
      · simp [ports]; omega
      · simp [ports]; omega
  have last (a : Nat) : place a z ≠ h ∧ place a z ≠ j := by
    rw [place_fixed a good.1]
    exact good.2
  have arrived := copy_connected_two hi hx (port_range good.1) left (last i) start spread
  have again : mark (place s z) := by rwa [place_fixed s good.1,← place_fixed i good.1]
  exact copy_connected_two hs (port_range good.1) hy (last s) right again spread

end CanonicalResidual.ThreeAnchorCube
