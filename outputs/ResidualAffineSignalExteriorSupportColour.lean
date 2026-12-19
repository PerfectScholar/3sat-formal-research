import ResidualAffineSignalExteriorOneSignalAdvance
import ResidualProbeSharedSeedPairBipartiteNative

/-! On supports of cardinality at most two, two shared parity signals
detect nonempty support exactly when their nonzero columns properly color
the graph of simultaneously true pairs. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour

open Cslib Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite coloring recognizes_bipartite layout_colors)
open BinaryFrameMonomials (center)

set_option maxRecDepth 7200
set_option maxHeartbeats 3500000

abbrev Boundary := CNF Nat × Names
abbrev Edge := Nat × Nat
abbrev Code := Bool × Bool

def support (ns : Names) (a : Nat → Bool) : Names := ns.filter a

def pairs (ns : Names) : List Edge :=
  ns.flatMap fun x => (ns.filter fun y => decide (x < y)).map (x,·)

def coexists (q : CNF Nat × Edge) : Bool := ProjectedPins.viable q.1 [(q.2.1,true),(q.2.2,true)]

def edges (q : Boundary) : List Edge := (pairs q.2).filter fun e => coexists (q.1,e)

def partition (q : Boundary) : Option Names :=
  let f := coloring (edges q)
  if TwoSAT.solve f then some (center f) else none

def aggregate (tag : Nat → Code) (used : Names) : Code :=
  ((used.map fun v => (tag v).1).sum,(used.map fun v => (tag v).2).sum)

def Colouring (q : Boundary) (tag : Nat → Code) : Prop :=
  (∀ v ∈ q.2,tag v ≠ (false,false)) ∧ ∀ e ∈ edges q,tag e.1 ≠ tag e.2

def Detects (q : Boundary) (tag : Nat → Code) : Prop :=
  ∀ a : Nat → Bool,q.1.eval a = true → (aggregate tag (support q.2 a) ≠ (false,false) ↔ support q.2 a ≠ [])

theorem mem_support {ns : Names} {a : Nat → Bool} {x : Nat} : x ∈ support ns a ↔ x ∈ ns ∧ a x = true := by
  simp [support]

theorem mem_pairs {ns : Names} {x y : Nat} : (x,y) ∈ pairs ns ↔ x ∈ ns ∧ y ∈ ns ∧ x < y := by
  simp only [pairs,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨v,hv,w,hw,rfl,rfl⟩
    exact ⟨hv,hw.1,hw.2⟩
  · rintro ⟨hx,hy,order⟩
    exact ⟨x,hx,y,⟨hy,order⟩,rfl,rfl⟩

theorem mem_edges {f : CNF Nat} {ns : Names} {x y : Nat} (thin : ProjectedPins.Binary f) :
    (x,y) ∈ edges (f,ns) ↔ x ∈ ns ∧ y ∈ ns ∧ x < y ∧
      ∃ a : Nat → Bool,f.eval a = true ∧ a x = true ∧ a y = true := by
  simp only [edges,List.mem_filter,mem_pairs,coexists,ProjectedPins.viable_exact thin]
  simp [and_assoc]

theorem partition_iff (q : Boundary) : (partition q).isSome = true ↔ Bipartite (edges q) := by
  rw [← recognizes_bipartite]
  cases found : TwoSAT.solve (coloring (edges q)) <;> simp [partition,found]

theorem partition_colours {q : Boundary} {right : Names} (found : partition q = some right) :
    ∀ e ∈ edges q,right.contains e.1 ≠ right.contains e.2 := by
  dsimp only [partition] at found
  split at found
  · rename_i live
    have eq : center (coloring (edges q)) = right := Option.some.inj found
    rw [← eq]
    exact layout_colors live
  · contradiction

theorem coexistent_colours {f : CNF Nat} {ns : Names} {tag : Nat → Code}
    (thin : ProjectedPins.Binary f) (proper : Colouring (f,ns) tag) {a : Nat → Bool}
    (valid : f.eval a = true) {x y : Nat} (hx : x ∈ support ns a) (hy : y ∈ support ns a) (different : x ≠ y) :
    tag x ≠ tag y := by
  obtain ⟨xu,xt⟩ := mem_support.mp hx
  obtain ⟨yu,yt⟩ := mem_support.mp hy
  rcases lt_or_gt_of_ne different with order | order
  · exact proper.2 (x,y) ((mem_edges thin).mpr ⟨xu,yu,order,a,valid,xt,yt⟩)
  · exact (proper.2 (y,x) ((mem_edges thin).mpr ⟨yu,xu,order,a,valid,yt,xt⟩)).symm

private theorem empty_or_one_or_two (xs : Names) (small : xs.length ≤ 2) :
    xs = [] ∨ (∃ x,xs = [x]) ∨ ∃ x y,xs = [x,y] := by
  rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨x,rfl⟩)
  · exact .inr (.inr ⟨x,y,rfl⟩)
  · simp only [List.length_cons] at small
    omega

private theorem aggregate_single (tag : Nat → Code) (x : Nat) : aggregate tag [x] = tag x := by
  simp [aggregate]

private theorem aggregate_pair (tag : Nat → Code) (x y : Nat) :
    aggregate tag [x,y] ≠ (false,false) ↔ tag x ≠ tag y := by
  unfold aggregate
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rcases tag x with ⟨a,b⟩
  rcases tag y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem colour_detects {f : CNF Nat} {ns : Names} {tag : Nat → Code} (thin : ProjectedPins.Binary f)
    (distinct : ns.Nodup) (sparse : ∀ a,f.eval a = true → (support ns a).length ≤ 2)
    (proper : Colouring (f,ns) tag) : Detects (f,ns) tag := by
  intro a valid
  have unique : (support ns a).Nodup := distinct.filter _
  rcases empty_or_one_or_two _ (sparse a valid) with empty | ⟨x,one⟩ | ⟨x,y,two⟩
  · simp [empty,aggregate,Bool.zero_eq_false]
  · have used : x ∈ support ns a := one.symm ▸ List.mem_singleton_self _
    rw [one,aggregate_single]
    simp [proper.1 x (mem_support.mp used).1]
  · have hx : x ∈ support ns a := two.symm ▸ List.mem_cons_self
    have hy : y ∈ support ns a := two.symm ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have different : x ≠ y := by simpa [two] using unique
    rw [two,aggregate_pair]
    simp [coexistent_colours thin proper valid hx hy different]

theorem detects_iff_colour {f : CNF Nat} {ns : Names} {tag : Nat → Code} (thin : ProjectedPins.Binary f)
    (distinct : ns.Nodup) (sparse : ∀ a,f.eval a = true → (support ns a).length ≤ 2)
    (singles : ∀ v ∈ ns,∃ a,f.eval a = true ∧ support ns a = [v]) :
    Detects (f,ns) tag ↔ Colouring (f,ns) tag := by
  refine ⟨?_,colour_detects thin distinct sparse⟩
  intro detects
  constructor
  · intro v used
    obtain ⟨a,valid,only⟩ := singles v used
    have nonzero := (detects a valid).mpr (by simp [only])
    simpa only [only,aggregate_single] using nonzero
  · rintro ⟨x,y⟩ used
    obtain ⟨hx,hy,order,a,valid,xt,yt⟩ := (mem_edges thin).mp used
    have first : x ∈ support ns a := mem_support.mpr ⟨hx,xt⟩
    have second : y ∈ support ns a := mem_support.mpr ⟨hy,yt⟩
    rcases empty_or_one_or_two _ (sparse a valid) with empty | ⟨u,one⟩ | ⟨u,v,two⟩
    · rw [empty] at first
      exact (List.not_mem_nil first).elim
    · rw [one,List.mem_singleton] at first second
      exact (order.ne (first.trans second.symm)).elim
    · have nonzero := (detects a valid).mpr (by simp [two])
      have different := (aggregate_pair tag u v).mp (by simpa only [two] using nonzero)
      simp only [two,List.mem_cons,List.not_mem_nil,or_false] at first second
      rcases first with rfl | rfl <;> rcases second with rfl | rfl
      · exact (lt_irrefl _ order).elim
      · exact different
      · exact different.symm
      · exact (lt_irrefl _ order).elim

def bitCode (right : Names) (v : Nat) : Code := (!(right.contains v),right.contains v)

theorem partition_detects {f : CNF Nat} {ns right : Names} (thin : ProjectedPins.Binary f)
    (distinct : ns.Nodup) (found : partition (f,ns) = some right) : Detects (f,ns) (bitCode right) := by
  have colour := partition_colours found
  have proper : Colouring (f,ns) (bitCode right) := by
    constructor
    · intro v _
      unfold bitCode
      cases right.contains v <;> decide
    · intro e used same
      exact colour e used (congrArg Prod.snd same)
  apply colour_detects thin distinct _ proper
  intro a valid
  cases ls : support ns a with
  | nil => decide
  | cons x tail =>
    cases tail with
    | nil => exact Nat.le_succ 1
    | cons y tail =>
      cases tail with
      | nil => exact Nat.le_refl 2
      | cons z rest =>
        have unique : (x :: y :: z :: rest).Nodup := ls ▸ distinct.filter _
        have xy : x ≠ y := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ List.mem_cons_self)
        have xz : x ≠ z := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ List.mem_cons_of_mem y List.mem_cons_self)
        have yz : y ≠ z := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1 (eq ▸ List.mem_cons_self)
        have hx : x ∈ support ns a := ls.symm ▸ List.mem_cons_self
        have hy : y ∈ support ns a := ls.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have hz : z ∈ support ns a := ls.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have apart {u v : Nat} (hu : u ∈ support ns a) (hv : v ∈ support ns a) (ne : u ≠ v) :
            right.contains u ≠ right.contains v := by
          intro eq
          exact coexistent_colours thin proper valid hu hv ne (Prod.ext (congrArg (fun b : Bool => !b) eq) eq)
        have impossible (u v w : Bool) : ¬ (u ≠ v ∧ u ≠ w ∧ v ≠ w) := by
          cases u <;> cases v <;> cases w <;> decide
        exact (impossible _ _ _ ⟨apart hx hy xy,apart hx hz xz,apart hy hz yz⟩).elim

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour
