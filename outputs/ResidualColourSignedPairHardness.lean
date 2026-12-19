import ResidualColourSignedPairProjectionNative
import ResidualColourOrientationFeedbackNative

/-! The palette constraints already contain arbitrary three-colouring on parallel strands. -/
namespace CanonicalResidual.ColourApexFold.SignedPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def uniform (sign : Bool) (g : Graph) : Cover :=
  (g.1,g.2.map fun e => (e.1,e.2,sign))

def withoutRungs (p : Cover) : Graph :=
  ((build p).1,(openLinks p).flatMap strands)

theorem parallel_recovers_base {g : Graph} {paint : Nat → Fin 3}
    (fit : Proper (withoutRungs (uniform false g)) paint) :
    Proper g (fun v => paint (vertex v false)) := by
  have forward (u v : Nat) (left : u ∈ g.1) (right : v ∈ g.1) (edge : (u,v) ∈ g.2) :
      paint (vertex u false) ≠ paint (vertex v false) := by
    have s : (u,v,false) ∈ openLinks (uniform false g) :=
      open_link.mpr ⟨List.mem_map_of_mem (f := fun e : Edge => (e.1,e.2,false)) edge,left,right⟩
    have strand : (vertex u false,vertex v false) ∈ (withoutRungs (uniform false g)).2 :=
      List.mem_flatMap.mpr ⟨(u,v,false),s,by simp [strands]⟩
    exact fit _ (vertex_visible (p := uniform false g) left false) _
      (vertex_visible (p := uniform false g) right false) (adjacent_iff.mpr (.inl strand))
  intro u left v right edge
  exact (adjacent_iff.mp edge).elim (forward u v left right) (fun h => (forward v u right left h).symm)

theorem parallel_exact (g : Graph) : Colourable (build (uniform false g)) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,fit⟩
    have bare : Proper (withoutRungs (uniform false g)) paint := by
      intro u hu v hv hit
      apply fit u hu v hv
      exact adjacent_iff.mpr ((adjacent_iff.mp hit).imp
        (List.mem_append_right _) (List.mem_append_right _))
    exact ⟨_,parallel_recovers_base bare⟩
  · rintro ⟨paint,fit⟩
    apply (colourable_exact ..).mpr
    refine ⟨paint,fun _ => false,?_⟩
    intro e used
    obtain ⟨linked,first,last⟩ := open_link.mp used
    obtain ⟨uv,inGraph,rfl⟩ := List.mem_map.mp linked
    have off := fit _ first _ last (adjacent_iff.mpr (.inl inGraph))
    simp [off]

theorem crossed_exact (g : Graph) : Colourable (build (uniform true g)) 3 := by
  apply (colourable_exact ..).mpr
  refine ⟨fun _ => 2,fun _ => false,?_⟩
  intro e used
  obtain ⟨uv,_,rfl⟩ := List.mem_map.mp (open_link.mp used).1
  rfl

theorem crossed_bare_two_colours (g : Graph) : Colourable (withoutRungs (uniform true g)) 2 := by
  let paint (v : Nat) : Fin 2 := ⟨v%2,Nat.mod_lt _ (by decide)⟩
  have fits (e : Edge) (inside : e ∈ (withoutRungs (uniform true g)).2) :
      paint e.1 ≠ paint e.2 := by
    obtain ⟨link,used,shape⟩ := List.mem_flatMap.mp inside
    obtain ⟨base,_,rfl⟩ := List.mem_map.mp (open_link.mp used).1
    have neighbours : e = (vertex base.1 false,vertex base.2 true) ∨
        e = (vertex base.1 true,vertex base.2 false) := by
      simpa only [strands,Prod.fst,Prod.snd,Bool.not_true,List.mem_cons,List.not_mem_nil,or_false] using shape
    rcases neighbours with rfl | rfl <;> intro equal <;>
      have sides := congrArg Fin.val equal <;> unfold paint vertex at sides <;> simp at sides
  refine ⟨paint,fun u _ v _ hit => ?_⟩
  exact (adjacent_iff.mp hit).elim (fits (u,v)) (fun h => (fits (v,u) h).symm)

theorem uniform_poly (sign : Bool) :
    ComputableInPolyTime (uniform sign) TileKeys.encNetwork encCover := by
  let raw := fst (encList encNat) (encList TileKeys.encPorts)
  let old := snd (encList encNat) (encList TileKeys.encPorts)
  let edge := snd TileKeys.encNetwork TileKeys.encPorts
  let decorate := edge.fst'.prod (edge.snd'.prod (const (encOut := encBool) sign))
  exact raw.prod (mapWithInput (f := fun (_ : Graph) e => (e.1,e.2,sign)) old decorate)

def fromCNF (f : CNF Nat) : Cover := uniform false (OrientationFeedback.compile f)

theorem from_cnf_exact (f : CNF Nat) :
    f.Satisfiable ↔ Colourable (build (fromCNF f)) 3 :=
  (OrientationFeedback.compile_exact f).symm.trans (parallel_exact _).symm

theorem from_cnf_poly : ComputableInPolyTime fromCNF encCNF encCover :=
  (uniform_poly false).comp OrientationFeedback.compile_poly

theorem from_cnf_graph_poly :
    ComputableInPolyTime (build ∘ fromCNF) encCNF TileKeys.encNetwork :=
  build_poly.comp from_cnf_poly

theorem from_cnf_palette_exact (f : CNF Nat) :
    f.Satisfiable ↔
      ∃ m,(projection (fromCNF f) []).Holds (valuation (stride (fromCNF f)) m (fun _ => false)) :=
  (from_cnf_exact f).trans (palettes_exact _)

def summaryFromCNF (f : CNF Nat) : Summary := preparation (fromCNF f,[])

attribute [local irreducible] projection stride fromCNF in
theorem summary_from_cnf_exact (f : CNF Nat) :
    f.Satisfiable ↔ ∃ m,(summaryFromCNF f).2.Holds
      (valuation (summaryFromCNF f).1 m (fun _ => false)) :=
  from_cnf_palette_exact f

attribute [local irreducible] preparation fromCNF in
theorem summary_from_cnf_poly : ComputableInPolyTime summaryFromCNF encCNF encSummary :=
  preparation_poly.comp (from_cnf_poly.prod (const (encOut := encList encNat) []))

end CanonicalResidual.ColourApexFold.SignedPairs
