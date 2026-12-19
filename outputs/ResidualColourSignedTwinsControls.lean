import ResidualColourSignedTwinsNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedTwin.Controls

open Erase (Pattern inspect erase)
open PairBoundary (Hue allows)
open Realize (node)

set_option maxHeartbeats 7000000
set_option maxRecDepth 12000

def outsideGraph : Graph := ([0,1,2,3,4],[(0,2),(1,2),(2,3),(2,4),(3,4)])

def bankSupports (shared : Bool) : List Edge :=
  [(0,3),(1,if shared then 3 else 4),(2,3),(2,4)]

def exampleGraph (shared : Bool) : Graph := Realize.make outsideGraph (bankSupports shared)

def examplePattern (shared : Bool) : Pattern := inspect (exampleGraph shared,0)

theorem odd_signatures_agree :
    Erase.sameOpen (erase (examplePattern true)) (node 0) (node 1) = true ∧
    Erase.sameOpen (erase (examplePattern false)) (node 0) (node 1) = true := by decide +kernel

theorem full_signatures_differ :
    same (readBoundary (examplePattern true)) (node 0) (node 1) = true ∧
    same (readBoundary (examplePattern false)) (node 0) (node 1) = false := by decide +kernel

theorem simultaneous_merge :
    rep (readBoundary (examplePattern true)) (node 0) = node 0 ∧
    rep (readBoundary (examplePattern true)) (node 1) = node 0 ∧
    (execute (exampleGraph true)).1.length < (exampleGraph true).1.length := by decide +kernel

theorem layers_merge :
    let g := Realize.Layered.source 1
    let b := readBoundary (inspect (g,0))
    rep b (Realize.Layered.point 0 true) = Realize.Layered.point 0 false ∧
      rep b (Realize.Layered.point 1 true) = Realize.Layered.point 1 false := by decide +kernel

section LayerSignatures

open Realize.Layered (pattern point left right support_exact sole_odd point_injective point_ne_left point_ne_right)

private theorem layer_no_odd (d i x : Nat) (a : Bool) :
    adjacent (erase (pattern d)) (point i a) x = false := by
  apply Bool.eq_false_iff.mpr
  intro edge
  rcases adjacent_iff.mp edge with fwd | back
  · exact point_ne_left i a (Prod.mk.inj ((sole_odd d _).mp fwd)).1
  · exact point_ne_right i a (Prod.mk.inj ((sole_odd d _).mp back)).2

private theorem swap_first {d i x : Nat} {a : Bool} (b : Bool)
    (support : (point i a,x) ∈ table (pattern d)) : (point i b,x) ∈ table (pattern d) := by
  rcases (support_exact ..).mp support with ⟨_,eq⟩ | ⟨j,used,c,e,eq⟩ | ⟨_,eq⟩
  · exact (point_ne_left i a (Prod.mk.inj eq).1).elim
  · obtain ⟨head,tail⟩ := Prod.mk.inj eq
    have same := (point_injective head).1
    subst j
    exact (support_exact ..).mpr (.inr (.inl ⟨i,used,b,e,Prod.ext rfl tail⟩))
  · exact (point_ne_right i a (Prod.mk.inj eq).1).elim

private theorem swap_last {d i x : Nat} {a : Bool} (b : Bool)
    (support : (x,point i a) ∈ table (pattern d)) : (x,point i b) ∈ table (pattern d) := by
  rcases (support_exact ..).mp support with ⟨_,eq⟩ | ⟨j,used,c,_,eq⟩ | ⟨_,eq⟩
  · obtain ⟨head,tail⟩ := Prod.mk.inj eq
    have num := (point_injective tail).1
    subst i
    exact (support_exact ..).mpr (.inl ⟨b,Prod.ext head rfl⟩)
  · obtain ⟨head,tail⟩ := Prod.mk.inj eq
    have num := (point_injective tail).1
    subst i
    exact (support_exact ..).mpr (.inr (.inl ⟨j,used,c,b,Prod.ext head rfl⟩))
  · obtain ⟨head,tail⟩ := Prod.mk.inj eq
    have num := (point_injective tail).1
    subst i
    exact (support_exact ..).mpr (.inr (.inr ⟨b,Prod.ext head rfl⟩))

theorem all_layers_match (d i : Nat) (a b : Bool) :
    same (readBoundary (pattern d)) (point i a) (point i b) = true := by
  apply (same_exact ..).mpr
  intro x _
  refine ⟨(layer_no_odd d i x a).trans (layer_no_odd d i x b).symm,?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [adjacent_iff,adjacent_iff]
  exact ⟨fun h => h.imp (swap_first b) (swap_last b),fun h => h.imp (swap_first a) (swap_last a)⟩

end LayerSignatures

private def shade (shared : Bool) (x : Nat) : Hue :=
  if x = node 2 then 0 else if x = node 4 ∨ (x = node 1 ∧ shared = false) then 2 else 1

theorem both_colourable (shared : Bool) : Colourable (exampleGraph shared) 3 := by
  let p := examplePattern shared
  have live : 0 ∈ (exampleGraph shared).1 := List.mem_cons_self
  have good : shape p = true := by cases shared <;> decide +kernel
  have edgeOK : (erase p).2.all (fun e => shade shared e.1 != shade shared e.2) = true := by
    cases shared <;> decide +kernel
  have pairOK : (table p).all (fun e => (shade shared e.1 == shade shared e.2) ||
      (0 == shade shared e.1) || (0 == shade shared e.2)) = true := by cases shared <;> decide +kernel
  have proper : Proper (erase p) (shade shared) := by
    intro x _ y _ edge
    rcases adjacent_iff.mp edge with fwd | back
    · exact bne_iff_ne.mp (List.all_eq_true.mp edgeOK (x,y) fwd)
    · exact (bne_iff_ne.mp (List.all_eq_true.mp edgeOK (y,x) back)).symm
  have fits : ∀ e ∈ table p,allows (shade shared) e 0 := by
    intro e used
    have good := List.all_eq_true.mp pairOK e used
    simpa only [allows,Bool.or_eq_true_iff,beq_iff_eq,or_assoc] using good
  obtain ⟨f,good,_⟩ := (models_exact live good (shade shared)).mpr ⟨proper,0,fits⟩
  exact ⟨f,good⟩

theorem split_forces_distinct (f : Nat → Hue) (proper : Proper (exampleGraph false) f) :
    f (node 0) ≠ f (node 1) := by
  let p := examplePattern false
  have live : 0 ∈ (exampleGraph false).1 := by decide
  have tested : shape p = true := by decide +kernel
  obtain ⟨inside,h,work⟩ := (models_exact live tested f).mp ⟨f,proper,fun _ _ => rfl⟩
  have distinct (a b : Nat) (ha : node a ∈ (erase p).1) (hb : node b ∈ (erase p).1)
      (edge : adjacent (erase p) (node a) (node b) = true) : f (node a) ≠ f (node b) :=
    inside _ ha _ hb edge
  have d23 := distinct 2 3 (by decide) (by decide) (by decide)
  have d24 := distinct 2 4 (by decide) (by decide) (by decide)
  have d34 := distinct 3 4 (by decide) (by decide) (by decide)
  have d02 := distinct 0 2 (by decide) (by decide) (by decide)
  have d12 := distinct 1 2 (by decide) (by decide) (by decide)
  have edge23 := work (node 2,node 3) (by decide +kernel)
  have edge24 := work (node 2,node 4) (by decide +kernel)
  have hAt2 : h = f (node 2) := by
    rcases edge23 with equal | at2 | at3
    · exact (d23 equal).elim
    · exact at2
    · rcases edge24 with equal | at2 | at4
      · exact (d24 equal).elim
      · exact at2
      · exact (d34 (at3.symm.trans at4)).elim
  have pair03 := work (node 0,node 3) (by decide +kernel)
  have pair14 := work (node 1,node 4) (by decide +kernel)
  have a : f (node 0) = f (node 3) := by
    rcases pair03 with same | at0 | at3
    · exact same
    · exact (d02 (at0.symm.trans hAt2)).elim
    · exact (d23 (hAt2.symm.trans at3)).elim
  have b : f (node 1) = f (node 4) := by
    rcases pair14 with same | at1 | at4
    · exact same
    · exact (d12 (at1.symm.trans hAt2)).elim
    · exact (d24 (hAt2.symm.trans at4)).elim
  exact fun equal => d34 (a.symm.trans (equal.trans b))

theorem odd_only_merge_is_wrong :
    ¬ Colourable (PairQuotient.identify (PairQuotient.normalize (exampleGraph false)) (node 0,node 1)) 3 := by
  let g := exampleGraph false
  have present : node 0 ∈ (PairQuotient.normalize g).1 := by decide +kernel
  have diff : node 0 ≠ node 1 := by decide
  intro yes
  obtain ⟨f,fit,eq⟩ := (PairQuotient.identify_exact (PairQuotient.normalize_scoped g) present diff 3).mp yes
  have proper : Proper g f := fun a ha b hb edge =>
    fit a ha b hb ((PairQuotient.normalize_adjacent ha hb).trans edge)
  exact split_forces_distinct f proper eq

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedTwin.Controls
