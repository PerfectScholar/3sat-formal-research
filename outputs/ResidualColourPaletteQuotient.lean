import ResidualColourSignedPairProjection
import ResidualChoiceFrontierMajorityValueSplitTerminalCutGraph
import ResidualColourTileKeys

/-! For a fixed assignment to palette equality flags, contract their equality components. -/
namespace CanonicalResidual.ColourApexFold.SignedPairs.PaletteQuotient

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

def pair (e : Link) : Edge := (e.1,e.2.1)

def equalEdges (p : Cover) : List Edge :=
  ((openLinks p).filter fun e => e.2.2).map pair

def unequalEdges (p : Cover) : List Edge :=
  ((openLinks p).filter fun e => !e.2.2).map pair

def Realizes (p : Cover) (m : Palette) : Prop :=
  ∀ e ∈ openLinks p,(m e.1 == m e.2.1) = e.2.2

theorem realizes_split (p : Cover) (m : Palette) :
    Realizes p m ↔
      (∀ e ∈ equalEdges p,m e.1 = m e.2) ∧ (∀ e ∈ unequalEdges p,m e.1 ≠ m e.2) := by
  constructor
  · intro fit
    constructor
    · intro e used
      obtain ⟨row,listed,rfl⟩ := List.mem_map.mp used
      obtain ⟨on,expected⟩ := List.mem_filter.mp listed
      exact beq_iff_eq.mp ((fit row on).trans expected)
    · intro e used
      obtain ⟨row,listed,rfl⟩ := List.mem_map.mp used
      obtain ⟨on,expected⟩ := List.mem_filter.mp listed
      have bit : row.2.2 = false := by cases h : row.2.2 <;> simp_all
      intro equal
      have actual := fit row on
      rw [show (m row.1 == m row.2.1) = true from beq_iff_eq.mpr equal,bit] at actual
      exact (by decide : true ≠ false) actual
  · rintro ⟨equalHere,apartHere⟩ e used
    cases bit : e.2.2 with
    | false =>
      have present : pair e ∈ unequalEdges p := List.mem_map.mpr
        ⟨e,List.mem_filter.mpr ⟨used,by rw [bit]; decide⟩,rfl⟩
      exact Bool.eq_false_iff.mpr (fun h => apartHere _ present (beq_iff_eq.mp h))
    | true =>
      have present : pair e ∈ equalEdges p := List.mem_map.mpr
        ⟨e,List.mem_filter.mpr ⟨used,bit⟩,rfl⟩
      exact beq_iff_eq.mpr (equalHere _ present)

def root (names : List Nat) (equal : List Edge) (v : Nat) : Nat :=
  (names.find? (Merge.connected equal v)).getD v

theorem root_spec {names : List Nat} (equal : List Edge) {v : Nat} (listed : v ∈ names) :
    root names equal v ∈ names ∧ Merge.Walk equal v (root names equal v) := by
  unfold root
  cases h : names.find? (Merge.connected equal v) with
  | none =>
    exact ((List.find?_eq_none.mp h v listed) ((Merge.connected_exact ..).mpr .refl)).elim
  | some r =>
    exact ⟨List.mem_of_find?_eq_some h,
      (Merge.connected_exact ..).mp (List.find?_some (p := Merge.connected equal v) h)⟩

theorem root_eq_iff {names : List Nat} (equal : List Edge) {u v : Nat} (a : u ∈ names) (b : v ∈ names) :
    root names equal u = root names equal v ↔ Merge.Walk equal u v := by
  constructor
  · intro matchName
    have reaches := (root_spec equal a).2
    rw [matchName] at reaches
    exact reaches.trans (TerminalCut.walk_reverse (root_spec equal b).2)
  · intro path
    have pred : Merge.connected equal u = Merge.connected equal v := by
      funext k
      have equivalent : Merge.Walk equal u k ↔ Merge.Walk equal v k :=
        ⟨fun h => (TerminalCut.walk_reverse path).trans h,path.trans⟩
      exact Bool.eq_iff_iff.mpr ((Merge.connected_exact equal u k).trans
        (equivalent.trans (Merge.connected_exact equal v k).symm))
    unfold root
    rw [pred]
    cases h : names.find? (Merge.connected equal v) with
    | none =>
      exact ((List.find?_eq_none.mp h v b) ((Merge.connected_exact ..).mpr .refl)).elim
    | some r => rfl

def roots (p : Cover) : List Edge :=
  let same := equalEdges p
  p.1.map fun v => (v,root p.1 same v)

def classOf (table : List Edge) (v : Nat) : Nat := TileKeys.lookup 0 table v

def graph (p : Cover) : Graph :=
  let names := roots p
  ((names.map Prod.snd).dedup,(unequalEdges p).map fun e => (classOf names e.1,classOf names e.2))

theorem class_root {p : Cover} {v : Nat} (listed : v ∈ p.1) :
    classOf (roots p) v = root p.1 (equalEdges p) v :=
  TileKeys.lookup_map _ _ listed

theorem class_visible {p : Cover} {v : Nat} (listed : v ∈ p.1) :
    classOf (roots p) v ∈ (graph p).1 := by
  rw [class_root listed]
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(v,root p.1 (equalEdges p) v),List.mem_map_of_mem listed,rfl⟩)

theorem unequal_scoped {p : Cover} {e : Edge} (used : e ∈ unequalEdges p) :
    e.1 ∈ p.1 ∧ e.2 ∈ p.1 := by
  obtain ⟨row,listed,rfl⟩ := List.mem_map.mp used
  exact (open_link.mp (List.mem_filter.mp listed).1).2

theorem equal_scoped {p : Cover} {e : Edge} (used : e ∈ equalEdges p) :
    e.1 ∈ p.1 ∧ e.2 ∈ p.1 := by
  obtain ⟨row,listed,rfl⟩ := List.mem_map.mp used
  exact (open_link.mp (List.mem_filter.mp listed).1).2

theorem colourable_exact (p : Cover) : Colourable (graph p) 3 ↔ ∃ m,Realizes p m := by
  constructor
  · rintro ⟨color,proper⟩
    refine ⟨color ∘ classOf (roots p),(realizes_split ..).mpr ⟨?_,?_⟩⟩
    · intro e used
      have ⟨a,b⟩ := equal_scoped used
      have path : Merge.Walk (equalEdges p) e.1 e.2 := .single (.inl used)
      have names := (root_eq_iff _ a b).mpr path
      exact congrArg color ((class_root a).trans (names.trans (class_root b).symm))
    · intro e used
      have ⟨a,b⟩ := unequal_scoped used
      have edge : (classOf (roots p) e.1,classOf (roots p) e.2) ∈ (graph p).2 :=
        List.mem_map_of_mem used
      exact proper _ (class_visible a) _ (class_visible b) (adjacent_iff.mpr (.inl edge))
  · rintro ⟨m,fits⟩
    obtain ⟨equalHere,apartHere⟩ := (realizes_split ..).mp fits
    have same (x y : Nat) (arc : Merge.Arc (equalEdges p) x y) : m x = m y :=
      arc.elim (equalHere (x,y)) (fun h => (equalHere (y,x) h).symm)
    have agrees {x : Nat} (used : x ∈ p.1) : m x = m (classOf (roots p) x) := by
      rw [class_root used]
      exact Merge.walk_eq m same (root_spec (equalEdges p) used).2
    have fitsEdge (e : Edge) (listed : e ∈ (graph p).2) : m e.1 ≠ m e.2 := by
      obtain ⟨before,used,rfl⟩ := List.mem_map.mp listed
      obtain ⟨a,b⟩ := unequal_scoped used
      exact fun equal => apartHere before used ((agrees a).trans (equal.trans (agrees b).symm))
    exact ⟨m,fun u _ v _ edge =>
      (adjacent_iff.mp edge).elim (fitsEdge (u,v)) (fun h => (fitsEdge (v,u) h).symm)⟩

def conflict (p : Cover) : Bool := (graph p).2.any fun e => e.1 == e.2

theorem conflict_exact (p : Cover) :
    conflict p = true ↔ ∃ e ∈ unequalEdges p,Merge.Walk (equalEdges p) e.1 e.2 := by
  constructor
  · intro bad
    obtain ⟨row,listed,same⟩ := List.any_eq_true.mp bad
    obtain ⟨e,used,rfl⟩ := List.mem_map.mp listed
    have ⟨a,b⟩ := unequal_scoped used
    refine ⟨e,used,(root_eq_iff _ a b).mp ?_⟩
    have eq : classOf (roots p) e.1 = classOf (roots p) e.2 := beq_iff_eq.mp same
    exact (class_root a).symm.trans (eq.trans (class_root b))
  · rintro ⟨e,used,path⟩
    have ⟨a,b⟩ := unequal_scoped used
    have z := (root_eq_iff _ a b).mpr path
    exact List.any_eq_true.mpr ⟨(classOf (roots p) e.1,classOf (roots p) e.2),
      List.mem_map_of_mem used,beq_iff_eq.mpr ((class_root a).trans (z.trans (class_root b).symm))⟩

theorem conflict_no_palette {p : Cover} (bad : conflict p = true) : ¬ ∃ m,Realizes p m := by
  rintro ⟨m,fit⟩
  obtain ⟨e,used,path⟩ := (conflict_exact p).mp bad
  obtain ⟨equalHere,apartHere⟩ := (realizes_split ..).mp fit
  exact apartHere e used (Merge.walk_eq m
    (fun a b h => h.elim (equalHere (a,b)) (fun rev => (equalHere (b,a) rev).symm)) path)

end CanonicalResidual.ColourApexFold.SignedPairs.PaletteQuotient
