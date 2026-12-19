import ResidualColourNeighbourhoodBoundaryNAEImage

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage

open Cslib.Logic.PL
open ColourApexFold (Graph Edge Proper adjacent adjacent_iff shadows)
open ColourApexFold.SquareParityPadding (Scoped)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

/-- Reserve four names for the reference site and six per clause occurrence. -/
def name (i x : Nat) : Nat := if x % 3 = 2 then 3*(4 + 6*i + x/3)+2 else x

theorem name_port (i : Nat) {x : Nat} (port : IsPort x) : name i x = x :=
  ite_eq_right port

private theorem name_injective (i : Nat) : Function.Injective (name i) := by
  intro x y same
  by_cases hx : x % 3 = 2 <;> by_cases hy : y % 3 = 2 <;>
    simp only [name,hx,hy,ite_true,ite_false] at same <;> omega

def onEdge (r : Nat → Nat) (e : Edge) : Edge := (r e.1,r e.2)

def relabel (r : Nat → Nat) (p : Site) : Site :=
  ((p.1.1.map r,p.1.2.map (onEdge r)),p.2.map r)

private theorem adj_relabel {r : Nat → Nat} (injective : Function.Injective r)
    (p : Site) (u v : Nat) :
    adjacent (relabel r p).1 (r u) (r v) = adjacent p.1 u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent_iff]
  have read (a b : Nat) : (r a,r b) ∈ (relabel r p).1.2 ↔ (a,b) ∈ p.1.2 := by
    constructor
    · intro seen
      obtain ⟨⟨x,y⟩,used,eq⟩ := List.mem_map.mp seen
      have hx : x = a := injective (congrArg Prod.fst eq)
      have hy : y = b := injective (congrArg Prod.snd eq)
      simpa [hx,hy] using used
    · exact fun used => List.mem_map_of_mem used
  rw [read u v,read v u]

private theorem shadows_relabel {r : Nat → Nat} (injective : Function.Injective r) (p : Site) (x : Nat) :
    shadows (relabel r p).1 (r x) = (shadows p.1 x).map r := by
  change ((p.1.1.map r).filter (adjacent (relabel r p).1 (r x))) =
    (p.1.1.filter (adjacent p.1 x)).map r
  rw [List.filter_map]
  simp only [Function.comp_def,adj_relabel injective p]

private theorem map_in {α β : Type} {r : α → β} (injective : Function.Injective r) {s : List α} {x : α} :
    r x ∈ s.map r ↔ x ∈ s := by
  simp [List.mem_map,injective.eq_iff]

private theorem candidates_relabel {r : Nat → Nat} (injective : Function.Injective r) (p : Site)
    {t : List Nat} :
    t ∈ [] :: NeighbourhoodThird.rootCandidates (relabel r p).1 ↔
      ∃ s ∈ [] :: NeighbourhoodThird.rootCandidates p.1, s.map r = t := by
  simp only [List.mem_cons,NeighbourhoodThird.mem_root_candidates]
  constructor
  · rintro (rfl | ⟨live,v,hv,atV⟩)
    · exact ⟨[],Or.inl rfl,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    rw [shadows_relabel injective] at atV
    exact ⟨shadows p.1 w,Or.inr ⟨fun h => live (atV.symm.trans (by simp [h])),w,hw,rfl⟩,atV⟩
  · rintro ⟨s,(rfl | ⟨live,w,hw,atW⟩),rfl⟩
    · exact Or.inl rfl
    exact Or.inr ⟨by simpa using live,r w,List.mem_map_of_mem hw,by rw [shadows_relabel injective,atW]⟩

theorem relabel_legal {r : Nat → Nat} {p : Site}
    (legal : Scoped p.1 ∧ p.2 ⊆ p.1.1) :
    Scoped (relabel r p).1 ∧ (relabel r p).2 ⊆ (relabel r p).1.1 := by
  refine ⟨?_,?_⟩
  · intro edge seen
    obtain ⟨e,used,rfl⟩ := List.mem_map.mp seen
    exact ⟨List.mem_map_of_mem (legal.1 e used).1,List.mem_map_of_mem (legal.1 e used).2⟩
  · intro x seen
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp seen
    exact List.mem_map_of_mem (legal.2 hv)

/-- Private vertex renaming preserves the full boundary relation, including the candidate rule. -/
theorem relabel_local {r : Nat → Nat} (injective : Function.Injective r) (p : Site)
    (a : Nat → Fin 3) : LocalFit (relabel r p) a ↔ LocalFit p (fun v => a (r v)) := by
  constructor
  · rintro ⟨t,listed,q,proper,shades,agrees⟩
    obtain ⟨s,used,rfl⟩ := (candidates_relabel injective p).mp listed
    refine ⟨s,used,fun x => q (r x),?_,?_,?_⟩
    · intro u hu v hv edge
      exact proper _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv)
        ((adj_relabel injective p u v).trans edge)
    · intro x hx
      exact (shades _ (List.mem_map_of_mem hx)).trans (map_in injective)
    · exact fun x hx => agrees _ (List.mem_map_of_mem hx)
  · classical
    rintro ⟨s,used,q,proper,shades,agrees⟩
    let paint (y : Nat) : Fin 3 :=
      if h : ∃ x, r x = y then q (Classical.choose h) else 0
    have read (x : Nat) : paint (r x) = q x := by
      dsimp [paint]
      rw [dite_eq_left (show ∃ v, r v = r x from ⟨x,rfl⟩)]
      exact congrArg q (injective (Classical.choose_spec (show ∃ v, r v = r x from ⟨x,rfl⟩)))
    refine ⟨s.map r,(candidates_relabel injective p).mpr ⟨s,used,rfl⟩,paint,?_,?_,?_⟩
    · intro u hu v hv edge
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      rw [read,read]
      exact proper x hx y hy ((adj_relabel injective p x y).symm.trans edge)
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      rw [read,map_in injective]
      exact shades x hx
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact (read x).trans (agrees x hx)

def privateTriangle (i : Nat) (row : Clause Nat) : Site :=
  relabel (name i) (triangleSite (clausePorts row))

theorem private_triangle_local (i : Nat) (row : Clause Nat) (a : Nat → Fin 3) :
    LocalFit (privateTriangle i row) a ↔ LocalFit (triangleSite (clausePorts row)) a := by
  rw [privateTriangle,relabel_local (name_injective i)]
  constructor <;> rintro ⟨t,used,q,proper,shades,agrees⟩ <;>
    exact ⟨t,used,q,proper,shades,fun x hx => by
      have port := name_port i (clause_ports_safe row x hx)
      simpa only [port] using agrees x hx⟩

theorem private_triangle_legal (i : Nat) (row : Clause Nat) :
    Scoped (privateTriangle i row).1 ∧ (privateTriangle i row).2 ⊆ (privateTriangle i row).1.1 :=
  relabel_legal (triangle_legal _)

theorem private_triangle_boundary (i : Nat) (row : Clause Nat) :
    (privateTriangle i row).2 = ports (clausePorts row) := by
  change (ports (clausePorts row)).map (name i) = _
  calc
    _ = (ports (clausePorts row)).map id :=
      List.map_congr_left (fun x used => name_port i (clause_ports_safe row x used))
    _ = _ := List.map_id _

private theorem three_cannot_avoid_one :
    ∀ (a b c d : Fin 3), a ≠ b → b ≠ c → c ≠ a → a ≠ d → b ≠ d → c ≠ d → False := by decide

theorem private_triangle_fit_of_proper (i : Nat) (r : Clause Nat) {a : Nat → Fin 3}
    (proper : Proper (privateTriangle i r).1 a)
    (binary : ∀ v ∈ ports (clausePorts r), a v ≠ 2) : LocalFit (privateTriangle i r) a := by
  let p := clausePorts r
  have colours (u v : Nat) (used : (u,v) ∈ (triangleSite p).1.2) :
      a (name i u) ≠ a (name i v) := by
    obtain ⟨hu,hv⟩ := (triangle_legal p).1 (u,v) used
    exact proper _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv)
      ((adj_relabel (name_injective i) (triangleSite p) u v).trans (adjacent_iff.mpr (Or.inl used)))
  apply (private_triangle_local i r a).mpr
  apply (triangle_exact (clause_ports_safe r) binary).mpr
  intro same
  have h₁ : a (name i p.1) = a p.1 := congrArg a (name_port i (clause_ports_safe r _ (by simp [p,ports])))
  have h₂ : a (name i p.2.1) = a p.2.1 := congrArg a (name_port i (clause_ports_safe r _ (by simp [p,ports])))
  have h₃ : a (name i p.2.2) = a p.2.2 := congrArg a (name_port i (clause_ports_safe r _ (by simp [p,ports])))
  change (a p.1 = a p.2.1 ∧ a p.2.1 = a p.2.2) at same
  have x := colours 2 p.1 (by simp [triangleSite])
  have y := colours 5 p.2.1 (by simp [triangleSite])
  have z := colours 8 p.2.2 (by simp [triangleSite])
  rw [h₁] at x
  rw [h₂,← same.1] at y
  rw [h₃,← same.2,← same.1] at z
  exact three_cannot_avoid_one _ _ _ _ (colours 2 5 (by simp [triangleSite]))
    (colours 5 8 (by simp [triangleSite])) (colours 8 2 (by simp [triangleSite])) x y z

def reference (ns : List Nat) : Site :=
  (([2,5] ++ ns,(2,5) :: ns.map (fun x => (2,x))),ns)

theorem reference_legal (ns : List Nat) : Scoped (reference ns).1 ∧ (reference ns).2 ⊆ (reference ns).1.1 := by
  refine ⟨?_,fun _ hx => List.mem_append_right _ hx⟩
  intro e used
  rcases List.mem_cons.mp used with rfl | ports
  · simp [reference]
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ports
    exact ⟨by simp [reference],List.mem_append_right _ hx⟩

def bank (f : CNF Nat) : Bank :=
  reference (sourcePalette f) :: palette (sourcePalette f) ::
    (f.distinctVars.map sourceWire ++ f.zipIdx.map (fun (r,i) => privateTriangle i r))

def graph (sites : Bank) : Graph := (sites.flatMap (·.1.1),sites.flatMap (·.1.2))

#print axioms relabel_local
#print axioms private_triangle_local

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage
