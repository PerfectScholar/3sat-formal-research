import ResidualColourPalettePathsRegularized
import CslibFrontier.Algorithms.Lean.TwoSAT

namespace CanonicalResidual.ColourApexFold.PaletteBoundary

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open TwoPortProjection.Discovery (component mem_component)
open CrownSideRepair (boundary mem_boundary)
open PalettePaths (slots Trio)
open Cslib.Complexity hiding Graph

abbrev Input := Graph × Trio
abbrev Colour := Fin 3

def base (p : Input) : Nat := p.2.2.2

def graphTriangle (p : Input) : Bool :=
  (slots p.2).all p.1.1.contains && ((slots p.2).dedup.length == 3) &&
    adjacent p.1 p.2.1 p.2.2.1 && adjacent p.1 p.2.1 (base p) && adjacent p.1 p.2.2.1 (base p)

structure Triangle (p : Input) : Prop where
  listed : slots p.2 ⊆ p.1.1
  distinct : (slots p.2).Nodup
  firstSecond : adjacent p.1 p.2.1 p.2.2.1 = true
  firstBase : adjacent p.1 p.2.1 (base p) = true
  secondBase : adjacent p.1 p.2.2.1 (base p) = true

theorem triangle_test_exact {p : Input} : graphTriangle p = true ↔ Triangle p := by
  simp only [graphTriangle,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq,and_assoc]
  have size : (slots p.2).length = 3 := rfl
  rw [← size,← List.nodup_iff_length_dedup_eq]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

def fence (p : Input) (v : Nat) : Bool := (slots p.2).contains v || adjacent p.1 (base p) v
def outer (p : Input) : List Nat := p.1.1.dedup.filter (fence p)
def inner (p : Input) : List Nat := p.1.1.dedup.filter (fun v => !(fence p v))
def hidden (p : Input) : Graph := induce p.1 (inner p)
def piece (p : Input) (x : Nat) : List Nat :=
  let g := hidden p
  g.1.filter fun y => !(Cslib.Algorithms.Lean.TwoSAT.solveNat (Merge.pinned g.2 [x] [y])).isSome

theorem piece_eq_component (p : Input) (x : Nat) : piece p x = component (hidden p,x) := by
  unfold piece component TerminalCut.Ports.flood Merge.connected
  apply List.filter_congr
  intro y _
  apply congrArg Bool.not
  exact Bool.eq_iff_iff.mpr
    ((Cslib.Algorithms.Lean.TwoSAT.isSome_solveNat_iff _).trans (TwoSAT.solve_eq_true_iff_mem _).symm)
def pieces (p : Input) : List (List Nat) := ((inner p).map (piece p)).dedup
def localGraph (p : Input) (r : List Nat) : Graph := induce p.1 (r ++ boundary p.1 r)

theorem mem_outer {p : Input} {x : Nat} : x ∈ outer p ↔ x ∈ p.1.1 ∧ fence p x = true := by
  simp only [outer,List.mem_filter,List.mem_dedup]

theorem mem_inner {p : Input} {x : Nat} : x ∈ inner p ↔ x ∈ p.1.1 ∧ fence p x = false := by
  simp only [inner,List.mem_filter,List.mem_dedup,Bool.not_eq_true']

theorem piece_member {p : Input} {x y : Nat} : y ∈ piece p x ↔
    y ∈ inner p ∧ Merge.Walk (hidden p).2 x y := by
  rw [piece_eq_component]
  exact mem_component

theorem component_is_piece {p : Input} {x : Nat} (hx : x ∈ inner p) :
    piece p x ∈ pieces p := List.mem_dedup.mpr (List.mem_map_of_mem hx)

theorem piece_root {p : Input} {x : Nat} (hx : x ∈ inner p) : x ∈ piece p x :=
  piece_member.mpr ⟨hx,.refl⟩

private theorem piece_same {p : Input} {x y : Nat} (hy : y ∈ piece p x) : piece p x = piece p y := by
  rw [piece_eq_component,piece_eq_component]
  exact TerminalCut.Ports.flood_same (piece_member.mp hy).2

private theorem piece_closed {p : Input} {x y z : Nat} (hy : y ∈ piece p x) (hz : z ∈ inner p)
    (edge : adjacent p.1 y z = true) : z ∈ piece p x := by
  obtain ⟨hi,path⟩ := piece_member.mp hy
  have hit : adjacent (hidden p) y z = true := (induced_adjacent hi hz).trans edge
  exact piece_member.mpr ⟨hz,path.tail (adjacent_iff.mp hit)⟩

theorem boundary_is_outer {p : Input} {r : List Nat} (hr : r ∈ pieces p) :
    boundary p.1 r ⊆ outer p := by
  obtain ⟨seed,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  intro y hy
  obtain ⟨live,out,x,hx,link⟩ := mem_boundary.mp hy
  have edge : adjacent p.1 x y = true := (adjacent_symm ..).trans link
  have flag : fence p y = true := by
    cases h : fence p y
    · exact (out (piece_closed hx (mem_inner.mpr ⟨live,h⟩) edge)).elim
    · rfl
  exact mem_outer.mpr ⟨live,flag⟩

def Anchored (p : Input) (paint : Nat → Colour) : Prop :=
  paint p.2.1 = 0 ∧ paint p.2.2.1 = 1 ∧ paint (base p) = 2

def Extends (p : Input) (r : List Nat) (paint : Nat → Colour) : Prop :=
  ∃ fill : Nat → Colour,Proper (localGraph p r) fill ∧ ∀ v ∈ boundary p.1 r,fill v = paint v

def Factored (p : Input) (paint : Nat → Colour) : Prop :=
  Anchored p paint ∧ Proper (induce p.1 (outer p)) paint ∧ ∀ r ∈ pieces p,Extends p r paint

private theorem normalize_palette (x y z : Colour) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ m : Colour → Colour,Function.Injective m ∧ m x = 0 ∧ m y = 1 ∧ m z = 2 := by
  let f (x y c : Colour) : Colour := if c = x then 0 else if c = y then 1 else 2
  have all : ∀ a b c : Colour,a ≠ b → a ≠ c → b ≠ c →
      (∀ u v : Colour,f a b u = f a b v → u = v) ∧ f a b a = 0 ∧ f a b b = 1 ∧ f a b c = 2 := by
    dsimp [f]
    decide +kernel
  obtain ⟨inj,a,b,c⟩ := all x y z xy xz yz
  exact ⟨f x y,fun u v => inj u v,a,b,c⟩

private theorem normalized {p : Input} (tri : Triangle p) {c : Nat → Colour} (proper : Proper p.1 c) :
    ∃ a,Anchored p a ∧ Proper p.1 a := by
  have a : p.2.1 ∈ p.1.1 := tri.listed List.mem_cons_self
  have b : p.2.2.1 ∈ p.1.1 := tri.listed (List.mem_cons_of_mem _ List.mem_cons_self)
  have z : base p ∈ p.1.1 := tri.listed (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨m,inj,one,two,three⟩ := normalize_palette (c p.2.1) (c p.2.2.1) (c (base p))
    (proper _ a _ b tri.firstSecond) (proper _ a _ z tri.firstBase) (proper _ b _ z tri.secondBase)
  exact ⟨m ∘ c,⟨one,two,three⟩,fun x hx y hy edge same => proper x hx y hy edge (inj same)⟩

theorem outer_is_boolean {p : Input} (tri : Triangle p) {a : Nat → Colour}
    (fixed : Anchored p a) (proper : Proper (induce p.1 (outer p)) a)
    {v : Nat} (hv : v ∈ outer p) (nonPalette : v ∉ slots p.2) : a v = 0 ∨ a v = 1 := by
  have bz : base p ∈ slots p.2 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have live : base p ∈ outer p := mem_outer.mpr
    ⟨tri.listed bz,Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr bz))⟩
  have flag := (mem_outer.mp hv).2
  have edge : adjacent p.1 (base p) v = true := (Bool.or_eq_true_iff.mp flag).resolve_left
    (fun h => nonPalette (List.contains_iff_mem.mp h))
  have different := proper _ live _ hv ((induced_adjacent live hv).trans edge)
  rw [fixed.2.2] at different
  have all : ∀ t : Colour,t = 0 ∨ t = 1 ∨ t = 2 := by decide
  obtain zero | one | two := all (a v)
  · exact .inl zero
  · exact .inr one
  · exact (different two.symm).elim

theorem restriction {p : Input} {a : Nat → Colour} (fixed : Anchored p a) (good : Proper p.1 a) : Factored p a := by
  refine ⟨fixed,?_,?_⟩
  · exact fun x hx y hy edge => good x (mem_outer.mp hx).1 y (mem_outer.mp hy).1
      ((induced_adjacent hx hy).symm.trans edge)
  · intro r hr
    have reaches : r ⊆ p.1.1 := by
      obtain ⟨seed,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
      exact fun v hv => (mem_inner.mp (piece_member.mp hv).1).1
    have active : r ++ boundary p.1 r ⊆ p.1.1 :=
      fun _ hv => (List.mem_append.mp hv).elim (fun h => reaches h) (fun hb => (mem_boundary.mp hb).1)
    exact ⟨a,fun x hx y hy edge => good x (active hx) y (active hy) ((induced_adjacent hx hy).symm.trans edge),fun _ _ => rfl⟩

theorem glue {p : Input} {a : Nat → Colour} (facts : Factored p a) :
    ∃ c, Proper p.1 c ∧ ∀ x ∈ outer p,c x = a x := by
  classical
  let fill (r : List Nat) : Nat → Colour :=
    if hit : r ∈ pieces p then Classical.choose (facts.2.2 r hit) else a
  have extension (r : List Nat) (hr : r ∈ pieces p) :
      Proper (localGraph p r) (fill r) ∧ ∀ x ∈ boundary p.1 r,fill r x = a x := by
    rw [show fill r = Classical.choose (facts.2.2 r hr) from by simp [fill,hr]]
    exact Classical.choose_spec (facts.2.2 r hr)
  let paint (x : Nat) := if x ∈ inner p then fill (piece p x) x else a x
  have outer_unchanged {x : Nat} (hx : x ∈ outer p) : paint x = a x := by
    have ne : x ∉ inner p := fun hit => Bool.false_ne_true ((mem_inner.mp hit).2.symm.trans (mem_outer.mp hx).2)
    simp [paint,ne]
  have local_fit {x y : Nat} (hx : x ∈ inner p) (hy : y ∈ p.1.1) (edge : adjacent p.1 x y = true) :
      paint x ≠ paint y := by
    have group := component_is_piece hx
    have xIn := piece_root hx
    obtain ⟨good,agrees⟩ := extension _ group
    have left : paint x = fill (piece p x) x := by simp [paint,hx]
    have right : y ∈ piece p x ++ boundary p.1 (piece p x) ∧ paint y = fill (piece p x) y := by
      by_cases inY : y ∈ inner p
      · have same := piece_closed xIn inY edge
        exact ⟨List.mem_append_left _ same,by simp [paint,inY,← piece_same same]⟩
      · have onBoundary : y ∈ boundary p.1 (piece p x) := mem_boundary.mpr
          ⟨hy,fun h => inY ((piece_member.mp h).1),x,xIn,(adjacent_symm ..).trans edge⟩
        exact ⟨List.mem_append_right _ onBoundary,(outer_unchanged (boundary_is_outer group onBoundary)).trans
          (agrees y onBoundary).symm⟩
    rw [left,right.2]
    exact good _ (List.mem_append_left _ xIn) _ right.1
      ((induced_adjacent (List.mem_append_left _ xIn) right.1).trans edge)
  refine ⟨paint,?_,fun _ => outer_unchanged⟩
  intro x hx y hy edge
  by_cases xi : x ∈ inner p
  · exact local_fit xi hy edge
  by_cases yi : y ∈ inner p
  · exact (local_fit yi hx ((adjacent_symm ..).trans edge)).symm
  have xo : x ∈ outer p := mem_outer.mpr ⟨hx,by cases flag : fence p x; exact (xi (mem_inner.mpr ⟨hx,flag⟩)).elim; rfl⟩
  have yo : y ∈ outer p := mem_outer.mpr ⟨hy,by cases flag : fence p y; exact (yi (mem_inner.mpr ⟨hy,flag⟩)).elim; rfl⟩
  rw [outer_unchanged xo,outer_unchanged yo]
  exact facts.2.1 _ xo _ yo ((induced_adjacent xo yo).trans edge)

theorem colourable_factored {p : Input} (tri : Triangle p) : Colourable p.1 3 ↔ ∃ a,Factored p a := by
  constructor
  · rintro ⟨paint,proper⟩
    obtain ⟨new,anchored,good⟩ := normalized tri proper
    exact ⟨new,restriction anchored good⟩
  · rintro ⟨a,facts⟩
    obtain ⟨c,ok,_⟩ := glue facts
    exact ⟨c,ok⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary
