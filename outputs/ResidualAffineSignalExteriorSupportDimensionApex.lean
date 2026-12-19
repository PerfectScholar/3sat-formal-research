import ResidualAffineSignalExteriorSupportDimension
import ResidualAffineSignalExteriorSupportTriangleNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension

open Cslib Cslib.Logic.PL Cslib.Complexity PhaseJoin BitString
open TwoTerminal (Names)
open Triangle (Edges Loopless NearBipartite Palette ContainsTriangle adjacent_models edges_loopless)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
  (Bipartite coloring recognizes_bipartite layout_colors)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pivot (drop drop_iff pivot pivot_some pivot_none)
open BinaryFrameMonomials (center)
open scoped BigOperators

set_option maxRecDepth 8500
set_option maxHeartbeats 6200000

def layout (es : Edges) : Option Palette :=
  if TwoSAT.solve (coloring es) then some (none,center (coloring es))
  else (pivot es).map fun v => (some v,center (coloring (drop es [v])))

def colourNumber (p : Palette) (x : Nat) : Nat :=
  if p.1 == some x then 2 else if p.2.contains x then 1 else 0

theorem colourNumber_lt (p : Palette) (x : Nat) : colourNumber p x < 3 := by
  unfold colourNumber
  split
  · decide
  · split <;> decide

def label (p : Palette) (x : Nat) : Fin 3 := ⟨colourNumber p x,colourNumber_lt p x⟩

theorem layout_iff (es : Edges) : (layout es).isSome = true ↔ NearBipartite es := by
  by_cases base : TwoSAT.solve (coloring es) = true
  · simp [layout,base,NearBipartite,(recognizes_bipartite _).mp base]
  · have no : ¬ Bipartite es := fun yes => base ((recognizes_bipartite _).mpr yes)
    cases found : pivot es with
    | none =>
      have impossible : ¬ NearBipartite es := fun yes => yes.elim no (fun ⟨v,used,ok⟩ => (pivot_none.mp found) v used ok)
      simp [layout,base,found,impossible]
    | some v =>
      have yes : NearBipartite es := .inr ⟨v,(pivot_some found).1,(pivot_some found).2⟩
      simp [layout,base,found,yes]

private theorem plain_injective : Function.Injective (fun b : Bool => if b then (1 : Nat) else 0) := by
  intro x y h
  cases x <;> cases y <;> simp_all

private theorem colourNumber_off {p : Palette} {x : Nat} (no : p.1 ≠ some x) :
    colourNumber p x = (if p.2.contains x then 1 else 0) := by
  have off : (p.1 == some x) = false := Bool.eq_false_iff.mpr (fun yes => no (beq_iff_eq.mp yes))
  simp [colourNumber,off]

private theorem colourNumber_at {v : Nat} {side : Names} : colourNumber (some v,side) v = 2 := by
  simp [colourNumber]

private theorem plain_ne_two (b : Bool) : (if b then (1 : Nat) else 0) ≠ 2 := by cases b <;> decide

theorem layout_proper {es : Edges} {p : Palette} (simple : Loopless es) (found : layout es = some p) : Proper es (label p) := by
  unfold layout at found
  split at found
  · rename_i bipartite
    have same := Option.some.inj found
    subst p
    intro e used equal
    apply layout_colors bipartite e used
    have numbers : colourNumber (none,center (coloring es)) e.1 = colourNumber (none,center (coloring es)) e.2 := congrArg Fin.val equal
    rw [colourNumber_off (by simp),colourNumber_off (by simp)] at numbers
    exact plain_injective numbers
  · obtain ⟨v,picked,rfl⟩ := Option.map_eq_some_iff.mp found
    have bipartite := (recognizes_bipartite _).mpr (pivot_some picked).2
    intro ⟨x,y⟩ used same
    have numbers : colourNumber (some v,center (coloring (drop es [v]))) x =
        colourNumber (some v,center (coloring (drop es [v]))) y := congrArg Fin.val same
    by_cases vx : v = x
    · subst x
      have vy := simple (v,y) used
      rw [colourNumber_at,colourNumber_off (fun eq => vy (Option.some.inj eq))] at numbers
      exact plain_ne_two _ numbers.symm
    · by_cases vy : v = y
      · subst y
        rw [colourNumber_off (fun eq => vx (Option.some.inj eq)),colourNumber_at] at numbers
        exact plain_ne_two _ numbers
      · have old : (x,y) ∈ drop es [v] := drop_iff.mpr
          ⟨used,by simpa using Ne.symm vx,by simpa using Ne.symm vy⟩
        apply layout_colors bipartite (x,y) old
        apply plain_injective
        rw [colourNumber_off (fun eq => vx (Option.some.inj eq)),colourNumber_off (fun eq => vy (Option.some.inj eq))] at numbers
        exact numbers

theorem layout_detects {q : Boundary} {p : Palette} (thin : ProjectedPins.Binary q.1) (found : layout (edges q) = some p) :
    DetectsWith q (oneHot (label p)) :=
  oneHot_detects thin (layout_proper (edges_loopless q) found)

theorem triangle_dimension_frame {ns : Names} {allowed : Edge → Bool} {k : Nat} {tag : Nat → Bits k}
    (triangle : ContainsTriangle (edges (frame ns allowed,ns)))
    (exact_ : DetectsWith (frame ns allowed,ns) tag) : 3 ≤ k := by
  obtain ⟨x,y,z,xy,xz,yz,exy,exz,eyz⟩ := triangle
  obtain ⟨hx,hy,_⟩ := (adjacent_models (frame_width ns allowed)).mp exy
  obtain ⟨_,hz,_⟩ := (adjacent_models (frame_width ns allowed)).mp exz
  let triple : Finset Nat := {x,y,z}
  have inside : triple ⊆ ns.toFinset := by
    intro w used
    simp only [triple,Finset.mem_insert,Finset.mem_singleton] at used
    rcases used with rfl | rfl | rfl <;> apply List.mem_toFinset.mpr <;> assumption
  have complete : Clique (edges (frame ns allowed,ns)) triple := by
    intro a ha b hb ne
    simp only [triple,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact (ne rfl).elim | assumption | rwa [Triangle.adjacent_swap]
  have size : triple.card = 3 := by simp [triple,xy,xz,yz]
  exact size ▸ clique_dimension inside complete exact_

theorem three_sharp_frame {ns : Names} {allowed : Edge → Bool}
    (near : NearBipartite (edges (frame ns allowed,ns))) (triangle : ContainsTriangle (edges (frame ns allowed,ns))) :
    (∃ tag : Nat → Bits 3,DetectsWith (frame ns allowed,ns) tag) ∧
      ∀ k (tag : Nat → Bits k),DetectsWith (frame ns allowed,ns) tag → 3 ≤ k := by
  obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp ((layout_iff _).mpr near)
  exact ⟨⟨_,layout_detects (frame_width ns allowed) found⟩,fun _ _ => triangle_dimension_frame triangle⟩

def colourClass (p : Palette) (i : Nat) (ns : Names) : Names := ns.filter fun x => colourNumber p x == i

private theorem sum_swap (ns : Names) (a b : Nat → Bool) :
    ((ns.filter a).map b).sum = ((ns.filter b).map a).sum := by
  induction ns with
  | nil => rfl
  | cons x rest ih => cases hx : a x <;> cases hy : b x <;> simp [hx,hy,ih,Bool.zero_eq_false]

private theorem sum_finset (ns : Names) (unique : ns.Nodup) (test : Nat → Bool) :
    bitEquiv.symm ((ns.map test).sum) = ∑ v ∈ ns.toFinset,bitEquiv.symm (test v) := by
  induction ns with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons,List.sum_cons,map_add,ih (List.nodup_cons.mp unique).2,List.toFinset_cons,
      Finset.sum_insert (fun same => (List.nodup_cons.mp unique).1 (List.mem_toFinset.mp same))]

theorem class_sum (p : Palette) (i : Fin 3) (ns : Names) (unique : ns.Nodup) (a : Nat → Bool) :
    bitEquiv.symm (((colourClass p i.val ns).map a).sum) =
      syndrome (oneHot (label p)) (support ns a).toFinset i := by
  rw [colourClass,sum_swap,sum_finset _ (unique.filter _),syndrome,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases equal : label p x = i
  · have eq := congrArg Fin.val equal
    simp [oneHot,equal,show colourNumber p x = i.val from eq]
  · have ne : colourNumber p x ≠ i.val := fun eq => equal (Fin.ext eq)
    have off : (colourNumber p x == i.val) = false := Bool.eq_false_iff.mpr (fun yes => ne (beq_iff_eq.mp yes))
    simp [oneHot,equal,off]

def query (q : Boundary) (p : Palette) (i : Nat) : State := ([⟨colourClass p i q.2,true⟩],q.1)

theorem query_iff (q : Boundary) (p : Palette) (i : Nat) : Satisfiable (query q p i) ↔
    ∃ a : Nat → Bool,q.1.eval a = true ∧ ((colourClass p i q.2).map a).sum = true := by
  simp only [query,Satisfiable,AffineSystem.Holds,List.forall_mem_singleton,AffineEquation.Holds,and_comm]

theorem colour_queries_exact {q : Boundary} {p : Palette}
    (unique : q.2.Nodup) (exact_ : DetectsWith q (oneHot (label p))) :
    (∃ i : Fin 3,Satisfiable (query q p i.val)) ↔ ∃ a : Nat → Bool,q.1.eval a = true ∧ support q.2 a ≠ [] := by
  have one (x : Bool) : bitEquiv.symm x = 1 ↔ x = true := by cases x <;> decide
  have live (a : Nat → Bool) (model : q.1.eval a = true) :
      syndrome (oneHot (label p)) (support q.2 a).toFinset = 0 ↔ support q.2 a = [] := by
    have empty_iff : (support q.2 a).toFinset = ∅ ↔ support q.2 a = [] := by
      cases support q.2 a <;> simp
    exact (exact_ _ ⟨a,model,rfl⟩).trans empty_iff
  constructor
  · rintro ⟨i,sat⟩
    obtain ⟨a,model,yes⟩ := (query_iff q p i.val).mp sat
    refine ⟨a,model,fun empty => ?_⟩
    have no : syndrome (oneHot (label p)) (support q.2 a).toFinset i = 0 := congrFun ((live a model).mpr empty) i
    rw [← class_sum p i q.2 unique a,yes,(one _).mpr rfl] at no
    exact one_ne_zero no
  · rintro ⟨a,model,some_⟩
    have not_zero := mt ((live a model).mp) some_
    have coordinate : ∃ i,syndrome (oneHot (label p)) (support q.2 a).toFinset i ≠ 0 := by
      by_contra none
      exact not_zero (funext fun i => by_contra fun no => none ⟨i,no⟩)
    obtain ⟨i,this⟩ := coordinate
    refine ⟨i,(query_iff q p i.val).mpr ⟨a,model,?_⟩⟩
    rw [← class_sum p i q.2 unique a] at this
    cases sum : ((colourClass p i.val q.2).map a).sum
    · exact (this (by rw [sum,← Bool.zero_eq_false,map_zero])).elim
    · rfl

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension
