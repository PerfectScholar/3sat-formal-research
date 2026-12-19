import ResidualColourNeighbourhoodBoundaryNAEGraph

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage

open Cslib.Logic.PL
open ColourApexFold (Graph Edge Proper Colourable adjacent adjacent_iff shadows)
open ColourApexFold.SquareParityPadding (Scoped)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem signed_name_port (l : Literal Nat) : IsPort (signedName l) := by
  obtain ⟨x,b⟩ := l
  cases b <;> simp [signedName,IsPort]

theorem source_palette_ports {f : CNF Nat} {v : Nat} (used : v ∈ sourcePalette f) : IsPort v := by
  obtain ⟨x,_,edge⟩ := List.mem_flatMap.mp used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at edge
  rcases edge with rfl | rfl <;> apply signed_name_port

private theorem reference_edge_iff (ns : List Nat) (e : Edge) :
    e ∈ (reference ns).1.2 ↔ e.1 = 2 ∧ (e.2 = 5 ∨ e.2 ∈ ns) := by
  obtain ⟨a,b⟩ := e
  change (a,b) ∈ (2,5) :: ns.map (fun x => (2,x)) ↔ a = 2 ∧ (b = 5 ∨ b ∈ ns)
  simp only [List.mem_cons,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨x,hx,rfl,rfl⟩)
    · exact ⟨rfl,Or.inl rfl⟩
    · exact ⟨rfl,Or.inr hx⟩
  · rintro ⟨rfl,rfl | hx⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨_,hx,rfl,rfl⟩

theorem reference_fit {ns : List Nat} (safe : ∀ v ∈ ns, IsPort v) {a : Nat → Fin 3}
    (binary : ∀ v ∈ ns, a v ≠ 2) : LocalFit (reference ns) a := by
  have off (v : Nat) (hv : v ∈ ns) (w : Nat) (h : w % 3 = 2) : v ≠ w :=
    fun eq => safe v hv (eq ▸ h)
  have leaf : shadows (reference ns).1 5 = [2] := by
    have adjacent_leaf (v : Nat) : adjacent (reference ns).1 5 v = (v == 2) := by
      apply Bool.eq_iff_iff.mpr
      simp [adjacent_iff,reference_edge_iff]
    change ([2,5] ++ ns).filter (adjacent (reference ns).1 5) = _
    rw [funext adjacent_leaf,List.filter_append]
    have absent : ns.filter (· == 2) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v present
      obtain ⟨hv,eq⟩ := List.mem_filter.mp present
      exact off v hv 2 rfl (beq_iff_eq.mp eq)
    simp [absent]
  let paint (v : Nat) : Fin 3 := if v = 2 then 2 else if v = 5 then 0 else a v
  have atApex : paint 2 = 2 := rfl
  have atLeaf : paint 5 = 0 := rfl
  have onPorts (v : Nat) (hv : v ∈ ns) : paint v = a v :=
    by simp [paint,off v hv 2 rfl,off v hv 5 rfl]
  have separated (e : Edge) (used : e ∈ (reference ns).1.2) : paint e.1 ≠ paint e.2 := by
    obtain ⟨top,other⟩ := (reference_edge_iff ns e).mp used
    rw [top,atApex]
    rcases other with eq | hv
    · rw [eq,atLeaf]
      decide
    · rw [onPorts _ hv]
      exact Ne.symm (binary _ hv)
  refine ⟨[2],List.mem_cons_of_mem _ (NeighbourhoodThird.mem_root_candidates.mpr
    ⟨by simp,5,by simp [reference],leaf⟩),paint,?_,?_,onPorts⟩
  · intro u _ v _ link
    exact (adjacent_iff.mp link).elim (separated (u,v)) (fun h => (separated (v,u) h).symm)
  · intro v inside
    change paint v = 2 ↔ v ∈ [2]
    rcases List.mem_append.mp inside with localName | port
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at localName
      rcases localName with rfl | rfl
      · simp [atApex]
      · rw [atLeaf]
        decide
    · rw [onPorts _ port,List.mem_singleton]
      exact iff_of_false (binary _ port) (off _ port 2 rfl)

theorem bank_origin {f : CNF Nat} {p : Site} (used : p ∈ bank f) :
    p = reference (sourcePalette f) ∨ p = palette (sourcePalette f) ∨
      (∃ x ∈ f.distinctVars,p = sourceWire x) ∨
      ∃ r i, f[i]? = some r ∧ p = privateTriangle i r := by
  simp only [bank,List.mem_cons,List.mem_append,List.mem_map] at used
  rcases used with rfl | rfl | ⟨x,hx,rfl⟩ | ⟨⟨r,i⟩,seen,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨x,hx,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r,i,List.mem_zipIdx_iff_getElem?.mp seen,rfl⟩))

theorem indexed_site {f : CNF Nat} {r : Clause Nat} {i : Nat} (atIndex : f[i]? = some r) :
    privateTriangle i r ∈ bank f := by
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
  have used : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atIndex
  exact List.mem_map_of_mem used

theorem bank_legal {f : CNF Nat} {p : Site} (used : p ∈ bank f) :
    Scoped p.1 ∧ p.2 ⊆ p.1.1 := by
  rcases bank_origin used with rfl | rfl | ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩
  · exact reference_legal _
  · exact palette_legal _
  · exact wire_legal ..
  · exact private_triangle_legal ..

private theorem local_name {f : CNF Nat} {p : Site} (used : p ∈ bank f) {v : Nat}
    (inside : v ∈ p.1.1) :
    (v ∈ p.2 ∧ IsPort v) ∨
    (p = reference (sourcePalette f) ∧ v % 3 = 2 ∧ v < 14) ∨
    ∃ r i j, f[i]? = some r ∧ p = privateTriangle i r ∧ j < 6 ∧ v = 3*(4 + 6*i + j)+2 := by
  rcases bank_origin used with rfl | rfl | ⟨x,_,rfl⟩ | ⟨r,i,index,rfl⟩
  · rcases List.mem_append.mp inside with hv | hv
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;> exact Or.inr (Or.inl ⟨rfl,by decide,by decide⟩)
    · exact Or.inl ⟨hv,source_palette_ports hv⟩
  · exact Or.inl ⟨inside,source_palette_ports inside⟩
  · change v ∈ [signedName (x,true),signedName (x,false)] at inside
    refine Or.inl ⟨inside,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl <;> exact signed_name_port _
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp inside
    rcases List.mem_append.mp hw with port | privateName
    · have safe := clause_ports_safe r w port
      rw [name_port i safe,private_triangle_boundary]
      exact Or.inl ⟨port,safe⟩
    · have tag : w % 3 = 2 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at privateName
        rcases privateName with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have small : w / 3 < 6 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at privateName
        rcases privateName with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact Or.inr (Or.inr ⟨r,i,w/3,index,rfl,small,ite_eq_left tag⟩)

theorem actual_site_cover (f : CNF Nat) : SiteCover (graph (bank f)) (bank f) := by
  refine ⟨fun _ hp => bank_legal hp,?_,?_,?_,?_⟩
  · exact fun p hp v hv => List.mem_flatMap.mpr ⟨p,hp,hv⟩
  · exact fun p hp e he => List.mem_flatMap.mpr ⟨p,hp,he⟩
  · exact fun _ he => List.mem_flatMap.mp he
  · intro p hp q hq apart v inP inQ
    rcases local_name hp inP with ⟨boundaryP,safeP⟩ | ⟨refP,modP,lowP⟩ | ⟨r,i,j,atP,eqP,smallP,addressP⟩ <;>
      rcases local_name hq inQ with ⟨boundaryQ,safeQ⟩ | ⟨refQ,modQ,lowQ⟩ | ⟨s,k,l,atQ,eqQ,smallQ,addressQ⟩
    · exact ⟨boundaryP,boundaryQ⟩
    · exact (safeP modQ).elim
    · exact (safeP (by omega)).elim
    · exact (safeQ modP).elim
    · exact (apart (refP.trans refQ.symm)).elim
    · omega
    · exact (safeQ (by omega)).elim
    · omega
    · have sameIndex : i = k := by omega
      subst k
      have sameRow : r = s := Option.some.inj (atP.symm.trans atQ)
      subst s
      exact (apart (eqP.trans eqQ.symm)).elim

theorem represented_bank_iff (f : CNF Nat) : Represented (bank f) ↔ Represented (image f) := by
  constructor
  · rintro ⟨a,model⟩
    refine ⟨a,fun p used => ?_⟩
    rcases List.mem_cons.mp used with rfl | rest
    · exact model _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases List.mem_append.mp rest with wires | rows
    · exact model _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ wires)))
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rows
      obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp hr
      exact (private_triangle_local i r a).mp (model _ (indexed_site atIndex))
  · rintro ⟨a,model⟩
    have paletteModel := (palette_exact (sourcePalette f) a).mp (model _ List.mem_cons_self)
    refine ⟨a,fun p used => ?_⟩
    rcases bank_origin used with rfl | rfl | ⟨x,hx,rfl⟩ | ⟨r,i,atIndex,rfl⟩
    · exact reference_fit (fun _ => source_palette_ports) paletteModel
    · exact model _ List.mem_cons_self
    · exact model _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hx)))
    · have row : r ∈ f := List.mem_iff_getElem?.mpr ⟨i,atIndex⟩
      exact (private_triangle_local i r a).mpr
        (model _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem row))))

private theorem palette_has_var {f : CNF Nat} {v : Nat} (used : v ∈ f.distinctVars) (b : Bool) :
    signedName (v,b) ∈ sourcePalette f :=
  List.mem_flatMap.mpr ⟨v,used,by cases b <;> simp⟩

private theorem palette_has_literal {f : CNF Nat} {r : Clause Nat} (row : r ∈ f) {l : Literal Nat}
    (literal : l ∈ r) : signedName l ∈ sourcePalette f :=
  palette_has_var (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,row,l.2,literal⟩)) l.2

private theorem clause_ports_in_palette {f : CNF Nat} (width : f.IsExactThreeDistinct) {r : Clause Nat}
    (row : r ∈ f) : ports (clausePorts r) ⊆ sourcePalette f := by
  obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp (width r row).1
  intro v used
  change v ∈ [signedName l,signedName m,signedName n] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> exact palette_has_literal row (by simp)

private theorem proper_site {g : Graph} {sites : Bank} (cover : SiteCover g sites) {a : Nat → Fin 3}
    (proper : Proper g a) {p : Site} (used : p ∈ sites) : Proper p.1 a := by
  intro u hu v hv adj
  exact proper u (cover.names p used hu) v (cover.names p used hv)
    (adjacent_iff.mpr ((adjacent_iff.mp adj).imp
      (fun h => cover.edges p used h) (fun h => cover.edges p used h)))

/-- A global three-colouring can always be normalized to the candidate colour classes. -/
theorem proper_graph_represented {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    Colourable (graph (bank f)) 3 ↔ Represented (bank f) := by
  have cover := actual_site_cover f
  constructor
  · rintro ⟨a,proper⟩
    let p (v : Nat) := Equiv.swap (a 2) 2 (a v)
    have apex : p 2 = 2 := Equiv.swap_apply_left _ _
    have normalized : Proper (graph (bank f)) p := by
      intro u hu v hv adj eq
      exact proper u hu v hv adj ((Equiv.swap (a 2) 2).injective eq)
    have onStar : Proper (reference (sourcePalette f)).1 p :=
      proper_site cover normalized List.mem_cons_self
    have binary (v : Nat) (hv : v ∈ sourcePalette f) : p v ≠ 2 := by
      have edge : (2,v) ∈ (reference (sourcePalette f)).1.2 :=
        (reference_edge_iff ..).mpr ⟨rfl,Or.inr hv⟩
      have different := onStar 2 (by simp [reference]) v (List.mem_append_right _ hv)
        (adjacent_iff.mpr (Or.inl edge))
      exact fun eq => different (apex.trans eq.symm)
    refine ⟨p,fun site used => ?_⟩
    rcases bank_origin used with rfl | rfl | ⟨v,hv,rfl⟩ | ⟨r,i,index,rfl⟩
    · exact reference_fit (fun _ => source_palette_ports) binary
    · exact (palette_exact ..).mpr binary
    · have wireProper := proper_site cover normalized used
      apply (wire_exact (binary _ (palette_has_var hv true)) (binary _ (palette_has_var hv false))).mpr
      exact wireProper _ (by simp [sourceWire,wire]) _ (by simp [sourceWire,wire])
        (adjacent_iff.mpr (Or.inl List.mem_cons_self))
    · exact private_triangle_fit_of_proper i r (proper_site cover normalized used)
        (fun v hv => binary v (clause_ports_in_palette width (List.mem_iff_getElem?.mpr ⟨i,index⟩) hv))
  · rintro model
    obtain ⟨p,proper,_⟩ := (represented_glues cover).mp model
    exact ⟨p,proper⟩

theorem graph_exact {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    Colourable (graph (bank f)) 3 ↔ f.NAESatisfiable :=
  (proper_graph_represented width).trans ((represented_bank_iff f).trans (image_exact width))

#print axioms reference_fit
#print axioms actual_site_cover
#print axioms represented_bank_iff
#print axioms proper_graph_represented
#print axioms graph_exact

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage
