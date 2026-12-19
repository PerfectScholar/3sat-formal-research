import ResidualColourLargeGirthPiece
import ResidualColourSquareParityPaddingNative

/-! Replace a source edge by the fixed equality piece and one terminal exclusion. -/
namespace CanonicalResidual.ColourApexFold.LargeGirthPadding

open Cslib.Logic.PL Cslib.Complexity
open SquareParityPadding (Scoped Loopless original)

set_option maxHeartbeats 2400000

def fragment : Graph := (List.range 23,LargeGirthPiece.opened.2 ++ [(1,22)])

def offset (g : Graph) (i : Nat) : Nat := ApexLift.bound g + 21*i

def place (ports : Edge) (start j : Nat) : Nat :=
  if j = 0 then ports.1 else if j = 22 then ports.2 else start + (j-1)

def image (g : Graph) (i : Nat) (j : Nat) : Nat :=
  place (original g i) (offset g i) j

def names (g : Graph) (i : Nat) : List Nat :=
  (List.range 21).map fun j => offset g i+j

def wires (g : Graph) (i : Nat) : List Edge :=
  fragment.2.map fun e => (image g i e.1,image g i e.2)

def pad (g : Graph) : Graph :=
  (g.1 ++ (List.range g.2.length).flatMap (names g),
    (List.range g.2.length).flatMap (wires g))

theorem image_zero (g : Graph) (i : Nat) : image g i 0 = (original g i).1 := rfl

theorem image_last (g : Graph) (i : Nat) : image g i 22 = (original g i).2 := rfl

theorem image_private {g : Graph} {i j : Nat} (positive : 0 < j) (last : j < 22) :
    image g i j = offset g i+(j-1) := by
  simp only [image,place,ite_eq_right (Nat.ne_of_gt positive),ite_eq_right (Nat.ne_of_lt last)]

theorem original_mem {g : Graph} {i : Nat} (valid : i < g.2.length) : original g i ∈ g.2 := by
  rw [original,List.getD_eq_getElem _ _ valid]
  exact List.getElem_mem _

theorem original_index {g : Graph} {e : Edge} (member : e ∈ g.2) :
    ∃ i < g.2.length, original g i = e := by
  obtain ⟨i,valid,value⟩ := List.mem_iff_getElem.mp member
  exact ⟨i,valid,by rw [original,List.getD_eq_getElem _ _ valid,value]⟩

theorem original_bound {g : Graph} (scope : Scoped g) {i : Nat} (valid : i < g.2.length) :
    (original g i).1 < ApexLift.bound g ∧ (original g i).2 < ApexLift.bound g :=
  let bounds := scope _ (original_mem valid)
  ⟨ApexLift.below_bound bounds.1,ApexLift.below_bound bounds.2⟩

theorem image_high_iff {g : Graph} (scope : Scoped g) {i j : Nat} (valid : i < g.2.length)
    (inFragment : j < 23) : ApexLift.bound g ≤ image g i j ↔ 0 < j ∧ j < 22 := by
  have ⟨port0,port1⟩ := original_bound scope valid
  by_cases zero : j = 0
  · subst j
    rw [image_zero]
    omega
  by_cases last : j = 22
  · subst j
    rw [image_last]
    omega
  rw [image_private (by omega) (by omega)]
  unfold offset
  omega

theorem image_high_unique {g : Graph} (scope : Scoped g) {i j a b : Nat}
    (hi : i < g.2.length) (hj : j < g.2.length) (ha : a < 23) (hb : b < 23)
    (high : ApexLift.bound g ≤ image g i a) (same : image g i a = image g j b) : i = j ∧ a = b := by
  obtain ⟨ap,asize⟩ := (image_high_iff scope hi ha).mp high
  obtain ⟨bp,bsize⟩ := (image_high_iff scope hj hb).mp (same ▸ high)
  rw [image_private ap asize,image_private bp bsize] at same
  unfold offset at same
  omega

theorem image_low_port {g : Graph} (scope : Scoped g) {i j : Nat}
    (hi : i < g.2.length) (hj : j < 23) (low : image g i j < ApexLift.bound g) :
    j = 0 ∨ j = 22 := by
  have neither := (image_high_iff scope hi hj).not.mp (Nat.not_le_of_lt low)
  omega

theorem image_injective {g : Graph} (scope : Scoped g) (noLoop : Loopless g) {i a b : Nat}
    (hi : i < g.2.length) (ha : a < 23) (hb : b < 23)
    (same : image g i a = image g i b) : a = b := by
  by_cases high : ApexLift.bound g ≤ image g i a
  · exact (image_high_unique scope hi hi ha hb high same).2
  · have low := Nat.lt_of_not_ge high
    have distinct := noLoop _ (original_mem hi)
    rcases image_low_port scope hi ha low with rfl | rfl <;>
      rcases image_low_port scope hi hb (same ▸ low) with rfl | rfl
    · rfl
    · exact (distinct same).elim
    · exact (distinct same.symm).elim
    · rfl

private theorem index_member (g : Graph) {i : Nat} (valid : i < g.2.length) :
    i ∈ List.range g.2.length := List.mem_range.mpr valid

theorem kept_vertex {g : Graph} {v : Nat} (used : v ∈ g.1) : v ∈ (pad g).1 := List.mem_append_left _ used

theorem vertex_image {g : Graph} (scope : Scoped g) {i a : Nat} (hi : i < g.2.length)
    (ha : a < 23) : image g i a ∈ (pad g).1 := by
  by_cases zero : a = 0
  · subst a
    exact kept_vertex (scope _ (original_mem hi)).1
  by_cases last : a = 22
  · subst a
    exact kept_vertex (scope _ (original_mem hi)).2
  rw [image_private (by omega) (by omega)]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i,index_member g hi,List.mem_map_of_mem (List.mem_range.mpr (by omega))⟩

theorem fragment_scoped : Scoped fragment := by
  intro e member
  have cert : fragment.2.all (fun r => fragment.1.contains r.1 && fragment.1.contains r.2) = true := by
    decide +kernel
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert e member)
  exact ⟨List.contains_iff_mem.mp left,List.contains_iff_mem.mp right⟩

theorem endpoints_bounded {e : Edge} (used : e ∈ fragment.2) : e.1 < 23 ∧ e.2 < 23 :=
  let bounds := fragment_scoped e used
  ⟨List.mem_range.mp bounds.1,List.mem_range.mp bounds.2⟩

theorem wire_mem {g : Graph} {i : Nat} (hi : i < g.2.length) {e : Edge} (used : e ∈ fragment.2) :
    (image g i e.1,image g i e.2) ∈ (pad g).2 :=
  List.mem_flatMap.mpr ⟨i,index_member g hi,List.mem_map_of_mem used⟩

theorem wire_cases {g : Graph} {e : Edge} (used : e ∈ (pad g).2) :
    ∃ i < g.2.length, ∃ a ∈ fragment.2, e = (image g i a.1,image g i a.2) := by
  obtain ⟨i,hi,known⟩ := List.mem_flatMap.mp used
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp known
  exact ⟨i,List.mem_range.mp hi,a,ha,eq.symm⟩

theorem linked_image {g : Graph} {i a b : Nat} (hi : i < g.2.length)
    (edge : adjacent fragment a b = true) : adjacent (pad g) (image g i a) (image g i b) = true := by
  apply adjacent_iff.mpr
  rcases adjacent_iff.mp edge with fwd | bwd
  · exact .inl (wire_mem hi fwd)
  · exact .inr (wire_mem hi bwd)

theorem link_cases {g : Graph} {x y : Nat} (edge : adjacent (pad g) x y = true) :
    ∃ i < g.2.length, ∃ a b, a < 23 ∧ b < 23 ∧
      adjacent fragment a b = true ∧ x = image g i a ∧ y = image g i b := by
  rcases adjacent_iff.mp edge with fwd | bwd
  · obtain ⟨i,hi,a,ha,eq⟩ := wire_cases fwd
    obtain ⟨hu,hv⟩ := endpoints_bounded ha
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    exact ⟨i,hi,a.1,a.2,hu,hv,adjacent_iff.mpr (.inl ha),left,right⟩
  · obtain ⟨i,hi,a,ha,eq⟩ := wire_cases bwd
    obtain ⟨hu,hv⟩ := endpoints_bounded ha
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    exact ⟨i,hi,a.2,a.1,hv,hu,adjacent_iff.mpr (.inr ha),right,left⟩

theorem pad_scoped {g : Graph} (scope : Scoped g) : Scoped (pad g) := by
  intro e he
  obtain ⟨i,hi,a,ha,rfl⟩ := wire_cases he
  have bounds := endpoints_bounded ha
  exact ⟨vertex_image scope hi bounds.1,vertex_image scope hi bounds.2⟩

private theorem opened_edges {e : Edge} (used : e ∈ LargeGirthPiece.opened.2) : e ∈ fragment.2 :=
  List.mem_append_left _ used

private theorem colour_in_tile {g : Graph} (scope : Scoped g) {i : Nat} (hi : i < g.2.length)
    {paint : Nat → Fin 3} (valid : Proper (pad g) paint) :
    Proper LargeGirthPiece.opened (fun j => paint (image g i j)) := by
  intro a ha b hb edge
  have localEdge : adjacent fragment a b = true := by
    exact adjacent_iff.mpr ((adjacent_iff.mp edge).imp opened_edges opened_edges)
  have aBound : a < 22 := List.mem_range.mp ha
  have bBound : b < 22 := List.mem_range.mp hb
  exact valid _ (vertex_image scope hi (by omega)) _ (vertex_image scope hi (by omega))
    (linked_image hi localEdge)

theorem pad_restrict {g : Graph} (scope : Scoped g) {paint : Nat → Fin 3}
    (valid : Proper (pad g) paint) : Proper g paint := by
  have oriented {u v : Nat} (edge : (u,v) ∈ g.2) : paint u ≠ paint v := by
    obtain ⟨i,hi,source⟩ := original_index edge
    have same : paint (image g i 0) = paint (image g i 1) :=
      (LargeGirthPiece.opened_exact_relation _ _).mp ⟨_,colour_in_tile scope hi valid,rfl,rfl⟩
    have terminal : adjacent fragment 1 22 = true :=
      adjacent_iff.mpr (.inl (List.mem_append_right _ List.mem_cons_self))
    have differ := valid _ (vertex_image scope hi (show 1 < 23 by decide))
      _ (vertex_image scope hi (show 22 < 23 by decide)) (linked_image hi terminal)
    rw [← same,image_zero,image_last,source] at differ
    exact differ
  intro u _ v _ edge
  rcases adjacent_iff.mp edge with fwd | bwd
  · exact oriented fwd
  · exact (oriented bwd).symm

private def extend (g : Graph) (colour paint : Nat → Fin 3) (x : Nat) : Fin 3 :=
  if x < ApexLift.bound g then paint x
  else
    let j := x-ApexLift.bound g
    colour (j%21+1) + paint (original g (j/21)).1

private theorem extend_old {g : Graph} {colour paint : Nat → Fin 3} {x : Nat} (hx : x ∈ g.1) :
    extend g colour paint x = paint x := by
  simp only [extend,ite_eq_left (ApexLift.below_bound hx)]

private theorem extend_private {g : Graph} {colour paint : Nat → Fin 3} {i a : Nat}
    (apos : 0 < a) (alow : a < 22) :
    extend g colour paint (image g i a) = colour a + paint (original g i).1 := by
  rw [image_private apos alow]
  have high : ¬ offset g i+(a-1) < ApexLift.bound g := by unfold offset; omega
  have atTile : (offset g i+(a-1)-ApexLift.bound g)/21 = i := by unfold offset; omega
  have atSlot : (offset g i+(a-1)-ApexLift.bound g)%21+1 = a := by unfold offset; omega
  simp only [extend,ite_eq_right high,atTile,atSlot]

private theorem extend_opened {g : Graph} (scope : Scoped g) {i a : Nat} (hi : i < g.2.length)
    (ha : a < 22) {colour paint : Nat → Fin 3} (zero : colour 0 = 0) :
    extend g colour paint (image g i a) = colour a + paint (original g i).1 := by
  by_cases same : a = 0
  · subst a
    rw [image_zero,extend_old (scope _ (original_mem hi)).1,zero,zero_add]
  · exact extend_private (Nat.pos_of_ne_zero same) ha

private theorem extend_proper {g : Graph} (scope : Scoped g) {paint colour : Nat → Fin 3}
    (base : Proper g paint) (good : Proper LargeGirthPiece.opened colour)
    (zero : colour 0 = 0) (next : colour 1 = 0) : Proper (pad g) (extend g colour paint) := by
  have oriented {u v : Nat} (e : (u,v) ∈ (pad g).2) : extend g colour paint u ≠ extend g colour paint v := by
    obtain ⟨i,hi,a,inside,eq⟩ := wire_cases e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rcases List.mem_append.mp inside with old | terminal
    · have hOld : a.1 ∈ LargeGirthPiece.opened.1 ∧ a.2 ∈ LargeGirthPiece.opened.1 := by
        have cert : LargeGirthPiece.opened.2.all (fun r => LargeGirthPiece.opened.1.contains r.1 &&
            LargeGirthPiece.opened.1.contains r.2) = true := by decide +kernel
        obtain ⟨av,bv⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert a old)
        exact ⟨List.contains_iff_mem.mp av,List.contains_iff_mem.mp bv⟩
      have distinct := good _ hOld.1 _ hOld.2 (adjacent_iff.mpr (.inl old))
      rw [extend_opened scope hi (List.mem_range.mp hOld.1) zero,
        extend_opened scope hi (List.mem_range.mp hOld.2) zero]
      exact fun same => distinct (add_right_cancel same)
    · obtain rfl := List.mem_singleton.mp terminal
      obtain ⟨root,tip⟩ := scope _ (original_mem hi)
      rw [extend_private (show 0 < (1:Nat) by decide) (show (1:Nat) < 22 by decide),
        image_last,extend_old tip,next,zero_add]
      exact base _ root _ tip (adjacent_iff.mpr (.inl (original_mem hi)))
  intro u _ v _ edge
  rcases adjacent_iff.mp edge with fwd | bwd
  · exact oriented fwd
  · exact (oriented bwd).symm

theorem pad_models_exact {g : Graph} (scope : Scoped g) (paint : Nat → Fin 3) :
    Proper g paint ↔ ∃ coloured : Nat → Fin 3,
      Proper (pad g) coloured ∧ ∀ v ∈ g.1,coloured v = paint v := by
  constructor
  · intro fit
    obtain ⟨localColour,locally,zero,next⟩ := (LargeGirthPiece.opened_exact_relation 0 0).mpr rfl
    exact ⟨extend g localColour paint,extend_proper scope fit locally zero next,fun _ used => extend_old used⟩
  · rintro ⟨coloured,fit,unchanged⟩ u hu v hv edge
    rw [← unchanged u hu,← unchanged v hv]
    exact pad_restrict scope fit u hu v hv edge

theorem pad_exact {g : Graph} (scope : Scoped g) : Colourable (pad g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,fit⟩
    exact ⟨paint,pad_restrict scope fit⟩
  · rintro ⟨paint,fit⟩
    obtain ⟨coloured,valid,_⟩ := (pad_models_exact scope paint).mp fit
    exact ⟨coloured,valid⟩

theorem pad_dimensions (g : Graph) :
    (pad g).1.length = g.1.length+21*g.2.length ∧ (pad g).2.length = 43*g.2.length := by
  have card (xs : List Nat) {α : Type} (f : Nat → List α) (k : Nat)
      (lengths : ∀ i,(f i).length = k) : (xs.flatMap f).length = k*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,lengths,Nat.mul_succ,Nat.add_comm]
  have fs : ∀ i, (names g i).length = 21 := fun _ => by simp [names]
  have es : ∀ i, (wires g i).length = 43 := fun _ => by
    rw [wires,List.length_map]
    decide +kernel
  have first := card (List.range g.2.length) (names g) 21 fs
  have second := card (List.range g.2.length) (wires g) 43 es
  simp only [pad,List.length_append,first,second,List.length_range,and_self]

end CanonicalResidual.ColourApexFold.LargeGirthPadding
