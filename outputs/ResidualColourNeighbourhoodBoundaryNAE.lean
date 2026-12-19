import ResidualColourNeighbourhoodBoundaryJoinNative
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Edge Proper adjacent adjacent_iff shadows)
open ColourApexFold.SquareParityPadding (Scoped)

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

abbrev Triple := Nat × Nat × Nat

def ports (p : Triple) : List Nat := [p.1,p.2.1,p.2.2]

def IsPort (x : Nat) : Prop := x % 3 ≠ 2

def triangleSite (p : Triple) : Site :=
  ((ports p ++ [2,5,8,11,14,17],
    [(2,5),(5,8),(8,2),(2,p.1),(5,p.2.1),(8,p.2.2),(2,11),(5,14),(8,17)]),ports p)

def palette (names : List Nat) : Site := ((names,[]),names)

def wire (u v : Nat) : Site := (([u,v],[(u,v)]),[u,v])

private theorem proper_edges {g : Graph} (scope : Scoped g) (f : Nat → Fin 3) :
    Proper g f ↔ ∀ e ∈ g.2, f e.1 ≠ f e.2 := by
  constructor
  · intro fit e used
    exact fit _ (scope e used).1 _ (scope e used).2 (adjacent_iff.mpr (Or.inl used))
  · intro fit u _ v _ link
    exact (adjacent_iff.mp link).elim (fit (u,v)) (fun edge => (fit (v,u) edge).symm)

theorem triangle_legal (p : Triple) :
    Scoped (triangleSite p).1 ∧ (triangleSite p).2 ⊆ (triangleSite p).1.1 := by
  refine ⟨?_,fun _ hv => List.mem_append_left _ hv⟩
  rintro e used
  simp only [triangleSite,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [triangleSite,ports]

theorem palette_legal (ns : List Nat) :
    Scoped (palette ns).1 ∧ (palette ns).2 ⊆ (palette ns).1.1 :=
  ⟨fun _ h => (List.not_mem_nil h).elim,fun _ h => h⟩

theorem wire_legal (u v : Nat) : Scoped (wire u v).1 ∧ (wire u v).2 ⊆ (wire u v).1.1 := by
  refine ⟨?_,fun _ h => h⟩
  intro e used
  obtain rfl := List.mem_singleton.mp used
  simp [wire]

def LocalFit (site : Site) (a : Nat → Fin 3) : Prop :=
  ∃ third ∈ [] :: NeighbourhoodThird.rootCandidates site.1, Extends ((site.1,third),site.2) a

theorem palette_exact (ns : List Nat) (a : Nat → Fin 3) :
    LocalFit (palette ns) a ↔ ∀ v ∈ ns, a v ≠ 2 := by
  have empty : NeighbourhoodThird.rootCandidates (palette ns).1 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro third used
    obtain ⟨nonempty,v,_,shape⟩ := NeighbourhoodThird.mem_root_candidates.mp used
    exact nonempty (shape.symm.trans (by simp [shadows,palette,adjacent]))
  constructor
  · rintro ⟨third,used,paint,_,shade,agrees⟩ v live two
    have eq : third = [] := List.mem_singleton.mp (show third ∈ [[]] by rwa [empty] at used)
    subst third
    exact List.not_mem_nil ((shade v live).mp ((agrees v live).trans two))
  · intro binary
    have proper : Proper (palette ns).1 a := (proper_edges (palette_legal ns).1 a).mpr
      (fun _ h => (List.not_mem_nil h).elim)
    exact ⟨[],List.mem_cons_self,a,proper,fun v used => iff_of_false (binary v used) List.not_mem_nil,fun _ _ => rfl⟩

theorem wire_exact {u v : Nat} {a : Nat → Fin 3} (left : a u ≠ 2) (right : a v ≠ 2) :
    LocalFit (wire u v) a ↔ a u ≠ a v := by
  constructor
  · rintro ⟨_,_,paint,proper,_,agrees⟩ eq
    have apart := (proper_edges (wire_legal u v).1 paint).mp proper (u,v) List.mem_cons_self
    exact apart (((agrees u (by simp [wire])).trans eq).trans (agrees v (by simp [wire])).symm)
  · intro apart
    refine ⟨[],List.mem_cons_self,a,(proper_edges (wire_legal u v).1 a).mpr ?_,?_,fun _ _ => rfl⟩
    · intro e used
      obtain rfl := List.mem_singleton.mp used
      exact apart
    · intro x used
      rcases List.mem_cons.mp used with rfl | endName
      · exact iff_of_false left List.not_mem_nil
      · obtain rfl := List.mem_singleton.mp endName
        exact iff_of_false right List.not_mem_nil

private theorem finite_triangle : ∀ a b c : Fin 3, a ≠ 2 → b ≠ 2 → c ≠ 2 →
    (¬ (a = b ∧ b = c) ↔
      ∃ x y z : Fin 3, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x ≠ a ∧ y ≠ b ∧ z ≠ c) := by decide

private def thirdName (x y : Fin 3) : Nat := if x = 2 then 2 else if y = 2 then 5 else 8

private theorem finite_third : ∀ x y z : Fin 3, x ≠ y → y ≠ z → z ≠ x →
    (x = 2 ↔ 2 = thirdName x y) ∧ (y = 2 ↔ 5 = thirdName x y) ∧
      (z = 2 ↔ 8 = thirdName x y) := by decide

private theorem port_ne_private {p : Triple} (safe : ∀ x ∈ ports p, IsPort x)
    {a b : Nat} (live : a ∈ ports p) (internal : b % 3 = 2) : a ≠ b :=
  fun eq => safe a live (eq.symm ▸ internal)

private theorem leaf_candidate (p : Triple) (safe : ∀ v ∈ ports p, IsPort v) {t : Nat}
    (one : t ∈ [2,5,8]) : [t] ∈ NeighbourhoodThird.rootCandidates (triangleSite p).1 := by
  have portApart {v : Nat} (inPorts : v ∈ ports p) (n : Nat) (r : n % 3 = 2) : v ≠ n :=
    port_ne_private safe inPorts r
  have endpoints (v : Nat) : adjacent (triangleSite p).1 (t+9) v = true ↔ v = t := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at one
    have a (n) (hn : n % 3 = 2) := portApart (show p.1 ∈ ports p by simp [ports]) n hn
    have b (n) (hn : n % 3 = 2) := portApart (show p.2.1 ∈ ports p by simp [ports]) n hn
    have c (n) (hn : n % 3 = 2) := portApart (show p.2.2 ∈ ports p by simp [ports]) n hn
    rcases one with rfl | rfl | rfl <;>
      simp [adjacent_iff,triangleSite,Ne.symm (a 11 (by decide)),Ne.symm (a 14 (by decide)),
        Ne.symm (a 17 (by decide)),Ne.symm (b 11 (by decide)),Ne.symm (b 14 (by decide)),
        Ne.symm (b 17 (by decide)),Ne.symm (c 11 (by decide)),Ne.symm (c 14 (by decide)),
        Ne.symm (c 17 (by decide))]
  have occurs : t+9 ∈ (triangleSite p).1.1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at one
    rcases one with rfl | rfl | rfl <;> simp [triangleSite]
  have shade : shadows (triangleSite p).1 (t+9) = [t] := by
    unfold shadows
    have replace : adjacent (triangleSite p).1 (t+9) = fun v => v == t := by
      funext v
      exact Bool.eq_iff_iff.mpr ((endpoints v).trans beq_iff_eq.symm)
    rw [replace]
    have absent : (ports p).filter (· == t) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v used
      obtain ⟨live,equal⟩ := List.mem_filter.mp used
      have privateName : t % 3 = 2 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at one
        rcases one with rfl | rfl | rfl <;> decide
      exact portApart live t privateName (beq_iff_eq.mp equal)
    change ((ports p ++ [2,5,8,11,14,17]).filter (· == t)) = [t]
    rw [List.filter_append,absent,List.nil_append]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at one
    rcases one with rfl | rfl | rfl <;> decide
  exact NeighbourhoodThird.mem_root_candidates.mpr ⟨by simp,t+9,occurs,shade⟩

private def spare (a : Fin 3) : Fin 3 := if a = 0 then 1 else 0

private theorem spare_facts : ∀ a : Fin 3, a ≠ spare a ∧ spare a ≠ 2 := by decide

private def extendTriangle (a : Nat → Fin 3) (x y z : Fin 3) (v : Nat) : Fin 3 :=
  if v % 3 = 2 then ([x,y,z,spare x,spare y,spare z] : List (Fin 3)).getD (v/3) 0 else a v

theorem triangle_exact {p : Triple} {a : Nat → Fin 3}
    (safe : ∀ v ∈ ports p, IsPort v) (binary : ∀ v ∈ ports p, a v ≠ 2) :
    LocalFit (triangleSite p) a ↔ ¬ (a p.1 = a p.2.1 ∧ a p.2.1 = a p.2.2) := by
  have aLive : p.1 ∈ ports p := by simp [ports]
  have bLive : p.2.1 ∈ ports p := by simp [ports]
  have cLive : p.2.2 ∈ ports p := by simp [ports]
  rw [finite_triangle _ _ _ (binary _ aLive) (binary _ bLive) (binary _ cLive)]
  constructor
  · rintro ⟨_,_,f,proper,_,agrees⟩
    have edges := (proper_edges (triangle_legal p).1 f).mp proper
    refine ⟨f 2,f 5,f 8, edges (2,5) (by simp [triangleSite]),edges (5,8) (by simp [triangleSite]),
      edges (8,2) (by simp [triangleSite]),?_⟩
    have one := edges (2,p.1) (by simp [triangleSite])
    have two := edges (5,p.2.1) (by simp [triangleSite])
    have three := edges (8,p.2.2) (by simp [triangleSite])
    exact ⟨(agrees p.1 aLive) ▸ one,(agrees p.2.1 bLive) ▸ two,(agrees p.2.2 cLive) ▸ three⟩
  · rintro ⟨x,y,z,xy,yz,zx,ax,by',cz⟩
    let f := extendTriangle a x y z
    have outward (v : Nat) (live : v ∈ ports p) : f v = a v := by
      change extendTriangle a x y z v = a v
      rw [extendTriangle,ite_eq_right (safe v live)]
    have labels : f 2 = x ∧ f 5 = y ∧ f 8 = z ∧ f 11 = spare x ∧ f 14 = spare y ∧ f 17 = spare z :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨p2,p5,p8,p11,p14,p17⟩ := labels
    obtain ⟨mark2,mark5,mark8⟩ := finite_third x y z xy yz zx
    let t := thirdName x y
    have seen : thirdName x y ∈ [2,5,8] := by
      by_cases first : x = 2 <;> by_cases second : y = 2 <;> simp [thirdName,first,second]
    have tag : t % 3 = 2 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
      change thirdName x y % 3 = 2
      rcases seen with eq | eq | eq <;> rw [eq]
    refine ⟨[t],List.mem_cons_of_mem _ (leaf_candidate p safe seen),f,?_,?_,outward⟩
    · apply (proper_edges (triangle_legal p).1 f).mpr
      intro e used
      simp only [triangleSite,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [p2,p5] using xy
      · simpa only [p5,p8] using yz
      · simpa only [p8,p2] using zx
      · simpa only [p2,outward _ aLive] using ax
      · simpa only [p5,outward _ bLive] using by'
      · simpa only [p8,outward _ cLive] using cz
      · simpa only [p2,p11] using (spare_facts x).1
      · simpa only [p5,p14] using (spare_facts y).1
      · simpa only [p8,p17] using (spare_facts z).1
    · intro v used
      change v ∈ ports p ++ [2,5,8,11,14,17] at used
      rw [List.mem_singleton]
      rcases List.mem_append.mp used with atPort | inside
      · exact iff_of_false (fun eq => binary _ atPort ((outward _ atPort).symm.trans eq))
          (port_ne_private safe atPort tag)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [p2] using mark2
      · simpa only [p5] using mark5
      · simpa only [p8] using mark8
      · rw [p11]
        exact iff_of_false (spare_facts x).2 (by omega)
      · rw [p14]
        exact iff_of_false (spare_facts y).2 (by omega)
      · rw [p17]
        exact iff_of_false (spare_facts z).2 (by omega)

#print axioms triangle_exact
#print axioms palette_exact
#print axioms wire_exact

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier
