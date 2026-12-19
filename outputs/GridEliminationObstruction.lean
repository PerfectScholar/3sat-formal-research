import ResidualRename
import ResidualBlockCertificate
import ResidualEliminationSearch

/-! A neutral 3-by-3 grid makes width-three elimination inapplicable. -/
namespace CanonicalResidual.GridBarrier

open Cslib.Logic.PL Finset

def positiveRow (r : Nat) : Row := {(3*r, true), (3*r+1, true), (3*r+2, true)}
def negativeColumn (c : Nat) : Row := {(c, false), (c+3, false), (c+6, false)}

def localGrid : Key :=
  {positiveRow 0, positiveRow 1, positiveRow 2, negativeColumn 0, negativeColumn 1, negativeColumn 2}

def blocker (i : Nat) : Row :=
  ((positiveRow (i / 3)).erase (i, true)) ∪ ((negativeColumn (i % 3)).erase (i, false))

private theorem local_blocker : ∀ i : Fin 9, blocker i.val ∈ eliminate localGrid i.val ∧
    (blocker i.val).card = 4 ∧ (∀ l ∈ blocker i.val, l.1 < 9) := by decide

private theorem local_rows : ∀ r ∈ localGrid, r.card = 3 ∧ (∀ l ∈ r, l.1 < 9) := by decide

def gridAssignment (center : Bool) (i : Nat) : Bool :=
  decide (i % 3 = (i / 3 + if center then 0 else 1) % 3)

theorem gridAssignment_center (s : Bool) : gridAssignment s 0 = s := by cases s <;> decide

private theorem gridAssignment_holds (s : Bool) : Holds (gridAssignment s) localGrid := by
  unfold Holds
  cases s <;> decide

structure GridShape where
  rows : Key
  rowInfo : ∀ r ∈ rows, r.card = 3 ∧ (∀ l ∈ r, l.1 < 9)
  blockerInfo : ∀ i : Fin 9, blocker i.val ∈ eliminate rows i.val ∧
    (blocker i.val).card = 4 ∧ (∀ l ∈ blocker i.val, l.1 < 9)
  model : ∀ s, Holds (gridAssignment s) rows

def basicShape : GridShape := ⟨localGrid, local_rows, local_blocker, gridAssignment_holds⟩

def scale : Nat ↪ Nat := ⟨fun v => 9*v, by intro x y h; change 9*x = 9*y at h; omega⟩

def shift (root : Nat) : Nat ↪ Nat :=
  ⟨fun i => 9*root+i, by intro x y h; change 9*root+x = 9*root+y at h; omega⟩

def gridOf (shape : GridShape) (root : Nat) : Key := rename (shift root) shape.rows

def paddedOf (shape : GridShape) (f : Key) : Key :=
  rename scale f ∪ (vars f).biUnion (gridOf shape)

abbrev grid := gridOf basicShape
abbrev padded := paddedOf basicShape

def extended (value : Nat → Bool) (v : Nat) : Bool := gridAssignment (value (v / 9)) (v % 9)

private theorem extended_shift (value : Nat → Bool) (root i : Nat) (bound : i < 9) :
    extended value (shift root i) = gridAssignment (value root) i := by
  have quotient : (9*root+i)/9 = root := by omega
  have remainder : (9*root+i)%9 = i := by omega
  change gridAssignment (value ((9*root+i)/9)) ((9*root+i)%9) = _
  rw [quotient, remainder]

theorem extended_scale (value : Nat → Bool) (v : Nat) : extended value (scale v) = value v := by
  change extended value (shift v 0) = value v
  rw [extended_shift value v 0 (by decide), gridAssignment_center]

theorem paddedOf_lift (shape : GridShape) {f : Key} {value : Nat → Bool} (model : Holds value f) :
    Holds (extended value) (paddedOf shape f) := by
  intro r hr
  rcases Finset.mem_union.mp hr with original | fromGrid
  · have equal : extended value ∘ scale = value := funext (extended_scale value)
    exact ((holds_rename scale f _).mpr (equal.symm ▸ model)) r original
  · obtain ⟨root, _, row⟩ := Finset.mem_biUnion.mp fromGrid
    apply ((holds_rename (shift root) shape.rows _).mpr ?_) r row
    intro d hd
    obtain ⟨l, hl, yes⟩ := shape.model (value root) d hd
    exact ⟨l, hl, (extended_shift value root l.1 ((shape.rowInfo d hd).2 _ hl)).trans yes⟩

theorem paddedOf_project (shape : GridShape) {f : Key} {value : Nat → Bool}
    (model : Holds value (paddedOf shape f)) : Holds (value ∘ scale) f := by
  apply (holds_rename scale f value).mp
  exact fun r hr => model r (Finset.mem_union_left _ hr)

theorem paddedOf_sat (shape : GridShape) (f : Key) : Sat (paddedOf shape f) ↔ Sat f := by
  constructor
  · rintro ⟨value, yes⟩
    exact ⟨value ∘ scale, paddedOf_project shape yes⟩
  · rintro ⟨value, yes⟩
    exact ⟨extended value, paddedOf_lift shape yes⟩

theorem padded_sat (f : Key) : Sat (padded f) ↔ Sat f := paddedOf_sat basicShape f

theorem grid_row_info {shape : GridShape} {root : Nat} {row : Row} (mem : row ∈ gridOf shape root) :
    row.card = 3 ∧ (∀ l ∈ row, 9*root ≤ l.1 ∧ l.1 < 9*root+9) := by
  obtain ⟨d, hd, rfl⟩ := mem_rename.mp mem
  obtain ⟨size, bound⟩ := shape.rowInfo d hd
  refine ⟨by simpa using size, ?_⟩
  intro l hl
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hl
  have small := bound p hp
  change 9*root ≤ 9*root+p.1 ∧ 9*root+p.1 < 9*root+9
  omega

theorem paddedOf_rows (shape : GridShape) (f : Key) (width : ∀ r ∈ f, r.card = 3) :
    ∀ r ∈ paddedOf shape f, r.card = 3 := by
  intro r hr
  rcases Finset.mem_union.mp hr with old | gadget
  · obtain ⟨q, hq, rfl⟩ := mem_rename.mp old
    simpa using width q hq
  · obtain ⟨root, _, included⟩ := Finset.mem_biUnion.mp gadget
    exact (grid_row_info included).1

theorem names_of_padded {shape : GridShape} {f : Key} {v : Nat} (used : v ∈ vars (paddedOf shape f)) :
    ∃ root ∈ vars f, ∃ i : Fin 9, v = shift root i.val := by
  obtain ⟨row, hr, s, present⟩ := mem_vars.mp used
  rcases Finset.mem_union.mp hr with old | gadget
  · obtain ⟨r, fromSource, rfl⟩ := mem_rename.mp old
    obtain ⟨⟨root,t⟩, h, eq⟩ := Finset.mem_map.mp present
    have same : scale root = v := congrArg Prod.fst eq
    refine ⟨root, mem_vars.mpr ⟨r,fromSource,t,h⟩, 0, ?_⟩
    change v = 9*root+0
    exact same.symm
  · obtain ⟨root, rootUsed, row⟩ := Finset.mem_biUnion.mp gadget
    obtain ⟨lower, upper⟩ := (grid_row_info row).2 (v,s) present
    have bound : v - 9*root < 9 := by omega
    refine ⟨root, rootUsed, ⟨v-9*root,bound⟩, ?_⟩
    change v = 9*root+(v-9*root)
    omega

private theorem region_bounds {shape : GridShape} (root : Nat) (i : Fin 9)
    {q : Row} (sub : q ⊆ pivotRegion (shift root i.val) ((blocker i.val).map (litMap (shift root)))) :
    ∀ l ∈ q, 9*root ≤ l.1 ∧ l.1 < 9*root+9 := by
    intro l hl
    have found := sub hl
    simp only [pivotRegion, Finset.mem_insert] at found
    rcases found with rfl | rfl | other
    · change 9*root ≤ 9*root+i.val ∧ 9*root+i.val < 9*root+9
      omega
    · change 9*root ≤ 9*root+i.val ∧ 9*root+i.val < 9*root+9
      omega
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp other
      have bound := (shape.blockerInfo i).2.2 p hp
      change 9*root ≤ 9*root+p.1 ∧ 9*root+p.1 < 9*root+9
      omega

private theorem local_region {shape : GridShape} {f : Key}
    (severalNames : ∀ r ∈ f, ∀ name : Nat, ¬ r ⊆ ({(name, true), (name, false)} : Row))
    (root : Nat) (i : Fin 9)
    {q : Row} (member : q ∈ paddedOf shape f)
    (sub : q ⊆ pivotRegion (shift root i.val) ((blocker i.val).map (litMap (shift root)))) :
    q ∈ gridOf shape root := by
  have region := region_bounds (shape := shape) root i sub
  rcases Finset.mem_union.mp member with old | gadget
  · obtain ⟨r, hr, same⟩ := mem_rename.mp old
    have tiny : r ⊆ ({(root,true), (root,false)} : Row) := by
      rintro ⟨name, phase⟩ used
      have placed : litMap scale (name,phase) ∈ q := same ▸ Finset.mem_map.mpr ⟨(name,phase),used,rfl⟩
      obtain ⟨lower, upper⟩ := region _ placed
      change 9*root ≤ 9*name at lower
      change 9*name < 9*root+9 at upper
      have eq : name = root := by omega
      subst name
      cases phase <;> simp
    exact (severalNames r hr root tiny).elim
  · obtain ⟨other, _, inOther⟩ := Finset.mem_biUnion.mp gadget
    have info := grid_row_info inOther
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [info.1]; decide)
    have fromRoot := region l hl
    have fromOther := info.2 l hl
    have same : other = root := by omega
    exact same ▸ inOther

theorem paddedOf_blocked_with (shape : GridShape) (f extra : Key)
    (severalNames : ∀ r ∈ f, ∀ name : Nat, ¬ r ⊆ ({(name, true), (name, false)} : Row)) :
    (∀ q ∈ extra, ∀ root : Nat, ¬ ∀ l ∈ q, 9*root ≤ l.1 ∧ l.1 < 9*root+9) →
    ∀ v ∈ vars (paddedOf shape f), ∃ r ∈ eliminate (paddedOf shape f ∪ extra) v, r.card = 4 := by
  intro cross
  intro v used
  obtain ⟨root, present, i, rfl⟩ := names_of_padded used
  let r := (blocker i.val).map (litMap (shift root))
  have info := shape.blockerInfo i
  have localMember : r ∈ eliminate (gridOf shape root) (shift root i.val) := by
    rw [gridOf, elimination_rename]
    exact mem_rename.mpr ⟨blocker i.val, info.1, rfl⟩
  have included : gridOf shape root ⊆ paddedOf shape f ∪ extra := fun d hd =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨root,present,hd⟩))
  refine ⟨r, elimination_row_persists included localMember ?_, by simpa [r] using info.2.1⟩
  intro q hq sub
  rcases Finset.mem_union.mp hq with source | added
  · exact local_region severalNames root i source sub
  · exact (cross q added root (region_bounds (shape := shape) root i sub)).elim

theorem paddedOf_blocked_of_scope (shape : GridShape) (f : Key)
    (severalNames : ∀ r ∈ f, ∀ name : Nat, ¬ r ⊆ ({(name, true), (name, false)} : Row)) :
    ∀ v ∈ vars (paddedOf shape f), ∃ r ∈ eliminate (paddedOf shape f) v, r.card = 4 := by
  simpa only [Finset.union_empty] using
    paddedOf_blocked_with shape f ∅ severalNames (by simp)

theorem paddedOf_blocked (shape : GridShape) (f : Key) (width : ∀ r ∈ f, 3 ≤ r.card) :
    ∀ v ∈ vars (paddedOf shape f), ∃ r ∈ eliminate (paddedOf shape f) v, r.card = 4 := by
  apply paddedOf_blocked_of_scope shape f
  intro r hr _ tiny
  have small := Finset.card_le_card tiny
  have large := width r hr
  simp at small
  omega

theorem padded_blocked (f : Key) (width : ∀ r ∈ f, 3 ≤ r.card) :
    ∀ v ∈ vars (padded f), ∃ r ∈ eliminate (padded f) v, r.card = 4 :=
  paddedOf_blocked basicShape f width

theorem paddedOf_pick_none (shape : GridShape) (f : Key) (width : ∀ r ∈ f, 3 ≤ r.card) :
    pickEliminate (paddedOf shape f) = none := by
  apply pickEliminate_none
  intro v used allowed
  obtain ⟨row, hr, size⟩ := paddedOf_blocked shape f width v used
  have bound := allowed.2 row hr
  omega

theorem padded_pick_none (f : Key) (width : ∀ r ∈ f, 3 ≤ r.card) :
    pickEliminate (padded f) = none := paddedOf_pick_none basicShape f width

private def ClearingPath (f : Key) : List Nat → Prop
  | [] => f = ∅
  | v :: rest => (∅ : Row) ∉ f ∧ v ∈ vars f ∧ Admissible f v ∧
    (∀ w ∈ vars f, w < v → ¬ Admissible f w) ∧ ClearingPath (eliminate f v) rest

private def clearingDecidable (f : Key) (path : List Nat) : Decidable (ClearingPath f path) :=
  match path with
  | [] => inferInstanceAs (Decidable (f = ∅))
  | v :: rest =>
    letI := clearingDecidable (eliminate f v) rest
    inferInstanceAs (Decidable ((∅ : Row) ∉ f ∧ v ∈ vars f ∧ Admissible f v ∧
      (∀ w ∈ vars f, w < v → ¬ Admissible f w) ∧ ClearingPath (eliminate f v) rest))

attribute [local instance] clearingDecidable

private theorem clearingPath_sound {f : Key} {path : List Nat}
    (verified : ClearingPath f path) : eliminateOnly path.length f = ∅ := by
  induction path generalizing f with
  | nil => exact verified
  | cons v rest ih =>
    obtain ⟨live, used, okay, earlier, tail⟩ := verified
    simpa only [List.length_cons, eliminateOnly, pickEliminate_min live used okay earlier] using ih tail

theorem assigned_grid_clears (phase : Bool) :
    eliminateOnly 5 (restrict localGrid 0 phase) = ∅ := by
  cases phase
  · have verified : ClearingPath (restrict localGrid 0 false) [1,3,4,2,6] := by decide
    exact clearingPath_sound verified
  · have verified : ClearingPath (restrict localGrid 0 true) [1,2,3,4,6] := by decide
    exact clearingPath_sound verified

end CanonicalResidual.GridBarrier

#print axioms CanonicalResidual.GridBarrier.padded_sat
#print axioms CanonicalResidual.GridBarrier.padded_blocked
#print axioms CanonicalResidual.GridBarrier.padded_pick_none
#print axioms CanonicalResidual.GridBarrier.assigned_grid_clears
