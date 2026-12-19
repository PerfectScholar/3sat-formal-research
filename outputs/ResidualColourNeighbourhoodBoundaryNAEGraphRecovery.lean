import ResidualColourNeighbourhoodBoundaryNAEGraphCover

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery

open Cslib.Logic.PL
open Cslib.Complexity (EUThreeSAT)
open ColourApexFold (Graph Edge Proper Colourable adjacent adjacent_iff adjacent_symm sameMembers)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

/-- Edge orientation, list order, and repeated entries do not affect this comparison. -/
structure SameGraph (g h : Graph) : Prop where
  names : ∀ v, v ∈ g.1 ↔ v ∈ h.1
  links : ∀ u v, adjacent g u v = adjacent h u v

theorem SameGraph.colourable {g h : Graph} (same : SameGraph g h) :
    Colourable g 3 ↔ Colourable h 3 := by
  constructor <;> rintro ⟨a,proper⟩ <;> refine ⟨a,fun u hu v hv edge => ?_⟩
  · exact proper u ((same.names u).mpr hu) v ((same.names v).mpr hv) ((same.links u v).trans edge)
  · exact proper u ((same.names u).mp hu) v ((same.names v).mp hv) ((same.links u v).symm.trans edge)

def edgesCovered (g h : Graph) : Bool := g.2.all (fun (u,v) => adjacent h u v)

def compare (g h : Graph) : Bool := sameMembers g.1 h.1 && (edgesCovered g h && edgesCovered h g)

theorem compare_exact (g h : Graph) : compare g h = true ↔ SameGraph g h := by
  simp only [compare,Bool.and_eq_true,ColourApexFold.same_members_iff,edgesCovered,List.all_eq_true]
  constructor
  · rintro ⟨⟨names₁,names₂⟩,edges₁,edges₂⟩
    refine ⟨fun _ => ⟨fun h => names₁ h,fun h => names₂ h⟩,fun u v => Bool.eq_iff_iff.mpr ⟨?_,?_⟩⟩
    · intro edge
      rcases adjacent_iff.mp edge with hv | hv
      · exact edges₁ (u,v) hv
      · exact (adjacent_symm h u v).trans (edges₁ (v,u) hv)
    · intro edge
      rcases adjacent_iff.mp edge with hv | hv
      · exact edges₂ (u,v) hv
      · exact (adjacent_symm g u v).trans (edges₂ (v,u) hv)
  · intro same
    refine ⟨⟨fun v h => (same.names v).mp h,fun v h => (same.names v).mpr h⟩,?_,?_⟩
    · exact fun (u,v) used => (same.links u v).symm.trans (adjacent_iff.mpr (Or.inl used))
    · exact fun (u,v) used => (same.links u v).trans (adjacent_iff.mpr (Or.inl used))

def slot (i j : Nat) : Nat := 18*i+14+3*j

private theorem name_slot (i j : Nat) : name i (3*j+2) = slot i j := by
  rw [name,ite_eq_left (by omega)]
  unfold slot
  omega

def marked (v : Nat) : Bool := v % 18 == 14

private theorem marker_port {v : Nat} (port : IsPort v) : marked v = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have rem := beq_iff_eq.mp h
  exact port (by omega)

private theorem slot_marker (i j : Nat) (small : j < 6) : marked (slot i j) = true ↔ j = 0 := by
  change (slot i j % 18 == 14) = true ↔ _
  rw [beq_iff_eq]
  unfold slot
  omega

def starts (g : Graph) : List Nat := (g.1.filter marked).dedup

private theorem start_at {f : CNF Nat} {i : Nat} (hi : i < f.length) :
    slot i 0 ∈ starts (graph (bank f)) := by
  have index : f[i]? = some f[i] := List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩
  have seen : name i 2 ∈ (privateTriangle i f[i]).1.1 := List.mem_map_of_mem (by simp [triangleSite])
  rw [show name i 2 = slot i 0 from name_slot i 0] at seen
  exact List.mem_dedup.mpr (List.mem_filter.mpr
    ⟨(actual_site_cover f).names _ (indexed_site index) seen,(slot_marker i 0 (by decide)).mpr rfl⟩)

private theorem starts_members (f : CNF Nat) (v : Nat) :
    v ∈ starts (graph (bank f)) ↔ v ∈ (List.range f.length).map (fun i => slot i 0) := by
  constructor
  · intro used
    obtain ⟨inGraph,tag⟩ := List.mem_filter.mp (List.mem_dedup.mp used)
    obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp inGraph
    rcases bank_origin hp with rfl | rfl | ⟨x,_,rfl⟩ | ⟨r,i,index,rfl⟩
    · rcases List.mem_append.mp inside with tiny | rail
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at tiny
        rcases tiny with rfl | rfl <;> contradiction
      · exact (Bool.false_ne_true ((marker_port (source_palette_ports rail)).symm.trans tag)).elim
    · exact (Bool.false_ne_true ((marker_port (source_palette_ports inside)).symm.trans tag)).elim
    · change v ∈ [signedName (x,true),signedName (x,false)] at inside
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl <;>
        exact (Bool.false_ne_true ((marker_port (signed_name_port _)).symm.trans tag)).elim
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp inside
      rcases List.mem_append.mp hw with port | privateName
      · rw [name_port i (clause_ports_safe r w port)] at tag
        exact (Bool.false_ne_true ((marker_port (clause_ports_safe r w port)).symm.trans tag)).elim
      have address : ∃ j < 6, w = 3*j+2 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at privateName
        rcases privateName with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0,by decide,rfl⟩
        · exact ⟨1,by decide,rfl⟩
        · exact ⟨2,by decide,rfl⟩
        · exact ⟨3,by decide,rfl⟩
        · exact ⟨4,by decide,rfl⟩
        · exact ⟨5,by decide,rfl⟩
      obtain ⟨j,small,rfl⟩ := address
      rw [name_slot,(slot_marker i j small).mp (by simpa only [name_slot] using tag)]
      exact List.mem_map_of_mem (List.mem_range.mpr (List.getElem?_eq_some_iff.mp index).1)
  · intro used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    exact start_at (List.mem_range.mp hi)

theorem number_of_starts {g : Graph} {f : CNF Nat} (same : SameGraph g (graph (bank f))) :
    (starts g).length = f.length := by
  have tagMembers (v : Nat) : v ∈ starts g ↔ v ∈ starts (graph (bank f)) := by
    simp only [starts,List.mem_dedup,List.mem_filter,same.names v]
  have unique : ((List.range f.length).map (fun i => slot i 0)).Nodup :=
    List.nodup_range.map (fun i j eq => by unfold slot at eq; omega)
  have perm := (List.perm_ext_iff_of_nodup (List.nodup_dedup _) unique).mpr
    (fun v => (tagMembers v).trans (starts_members f v))
  simpa [starts] using perm.length_eq

def signedNeighbor (g : Graph) (u v : Nat) : Bool := (v % 3 != 2) && adjacent g u v

def decodedLiteral (v : Nat) : Literal Nat := (v/3,v % 3 == 0)

private theorem literal_round_trip (l : Literal Nat) : decodedLiteral (signedName l) = l := by
  obtain ⟨v,b⟩ := l
  have h (k : Nat) (small : k < 3) : (3*v+k)/3 = v ∧ (3*v+k)%3 = k := by omega
  cases b
  · simp [decodedLiteral,signedName,(h 1 (by decide)).1,(h 1 (by decide)).2]
  · change ((3*v+0)/3,(3*v+0)%3 == 0) = (v,true)
    simp

private abbrev literalAt (r : Clause Nat) (j : Nat) : Literal Nat := r.getD j (0,false)

private theorem local_port_exists (i j : Nat) (r : Clause Nat) (small : j < 3) :
    (slot i j,signedName (literalAt r j)) ∈ (privateTriangle i r).1.2 := by
  have port := name_port i (signed_name_port (literalAt r j))
  rw [← name_slot i j,← port]
  change onEdge (name i) (3*j+2,signedName (literalAt r j)) ∈
    ((triangleSite (clausePorts r)).1.2.map (onEdge (name i)))
  apply List.mem_map_of_mem
  interval_cases j <;> simp [triangleSite,clausePorts]

private theorem local_edge_data (r : Clause Nat) (e : Edge) (used : e ∈ (triangleSite (clausePorts r)).1.2) :
    ∃ k < 3, e.1 = 3*k+2 ∧ (e.2 % 3 = 2 ∨ e.2 = signedName (literalAt r k)) := by
  simp only [triangleSite,clausePorts,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,by decide,rfl,Or.inl rfl⟩
  · exact ⟨1,by decide,rfl,Or.inl rfl⟩
  · exact ⟨2,by decide,rfl,Or.inl rfl⟩
  · exact ⟨0,by decide,rfl,Or.inr rfl⟩
  · exact ⟨1,by decide,rfl,Or.inr rfl⟩
  · exact ⟨2,by decide,rfl,Or.inr rfl⟩
  · exact ⟨0,by decide,rfl,Or.inl rfl⟩
  · exact ⟨1,by decide,rfl,Or.inl rfl⟩
  · exact ⟨2,by decide,rfl,Or.inl rfl⟩

private theorem name_keeps_tag (i x : Nat) : name i x % 3 = x % 3 := by
  by_cases h : x % 3 = 2
  · rw [name,ite_eq_left h,h]
    omega
  · rw [name,ite_eq_right h]

private theorem canonical_spoke_unique {f : CNF Nat} {i j : Nat} {r : Clause Nat} {v : Nat}
    (index : f[i]? = some r) (small : j < 3) (safe : IsPort v)
    (edge : adjacent (graph (bank f)) (slot i j) v = true) : v = signedName (literalAt r j) := by
  have tagged : slot i j % 3 = 2 := by unfold slot; omega
  have high : 14 ≤ slot i j := by unfold slot; omega
  have due (e : Edge) (h : e ∈ (graph (bank f)).2) :
      (e = (slot i j,v) ∨ e = (v,slot i j)) → v = signedName (literalAt r j) := by
    obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp h
    rcases bank_origin hp with rfl | rfl | ⟨x,_,rfl⟩ | ⟨s,m,atM,rfl⟩
    · rcases List.mem_cons.mp used with rfl | tail
      · intro orient
        rcases orient with eq | eq
        · have a := congrArg Prod.fst eq
          simp only at a
          omega
        · have a : 2 = v := congrArg Prod.fst eq
          exact (safe (a ▸ (show 2%3 = 2 from rfl))).elim
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp tail
        intro orient
        rcases orient with eq | eq
        · have a := congrArg Prod.fst eq
          simp only at a
          omega
        · have a : 2 = v := congrArg Prod.fst eq
          exact (safe (a ▸ (show 2%3 = 2 from rfl))).elim
    · exact (List.not_mem_nil used).elim
    · obtain rfl := List.mem_singleton.mp used
      rintro (eq | eq)
      · have a : signedName (x,true) = slot i j := congrArg Prod.fst eq
        exact (signed_name_port (x,true) (a.symm ▸ tagged)).elim
      · have a : signedName (x,false) = slot i j := congrArg Prod.snd eq
        exact (signed_name_port (x,false) (a.symm ▸ tagged)).elim
    · obtain ⟨old,was,rfl⟩ := List.mem_map.mp used
      obtain ⟨k,lim,atK,kind⟩ := local_edge_data s old was
      have left : name m old.1 = slot m k := by rw [atK,name_slot]
      rintro (eq | eq)
      · have same : slot m k = slot i j := left.symm.trans (congrArg Prod.fst eq)
        have idx : m = i := by unfold slot at same; omega
        have col : k = j := by unfold slot at same; omega
        subst m
        subst k
        have rows : s = r := Option.some.inj (atM.symm.trans index)
        subst s
        have right : name i old.2 = v := congrArg Prod.snd eq
        rcases kind with tag | link
        · exact (safe (right ▸ (name_keeps_tag i old.2).trans tag)).elim
        · rw [link,name_port i (signed_name_port _)] at right
          exact right.symm
      · have onV : slot m k = v := left.symm.trans (congrArg Prod.fst eq)
        exact (safe (onV ▸ (show slot m k % 3 = 2 by unfold slot; omega))).elim
  exact (adjacent_iff.mp edge).elim (fun h => due (slot i j,v) h (Or.inl rfl))
    (fun h => due (v,slot i j) h (Or.inr rfl))

def readLiteral (g : Graph) (vertex : Nat) : Literal Nat :=
  decodedLiteral ((g.1.find? (signedNeighbor g vertex)).getD 0)

theorem read_literal_image {g : Graph} {f : CNF Nat} (same : SameGraph g (graph (bank f)))
    {i j : Nat} {r : Clause Nat} (index : f[i]? = some r) (small : j < 3) :
    readLiteral g (slot i j) = literalAt r j := by
  let l := literalAt r j
  have localEdge := local_port_exists i j r small
  have cover := actual_site_cover f
  have present := indexed_site index
  have used : signedName l ∈ g.1 :=
    (same.names _).mpr (cover.names _ present ((cover.legal _ present).1 _ localEdge).2)
  have adj : adjacent g (slot i j) (signedName l) = true :=
    (same.links ..).trans (adjacent_iff.mpr (Or.inl (cover.edges _ present localEdge)))
  have good : signedNeighbor g (slot i j) (signedName l) = true :=
    Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (signed_name_port l),adj⟩
  cases found : g.1.find? (signedNeighbor g (slot i j)) with
  | none => exact ((List.find?_eq_none.mp found _ used) good).elim
  | some x =>
    have checked := List.find?_some found
    obtain ⟨safe,edge⟩ := Bool.and_eq_true_iff.mp checked
    have chosen : x = signedName l :=
      canonical_spoke_unique index small (bne_iff_ne.mp safe) ((same.links ..).symm.trans edge)
    rw [readLiteral,found,Option.getD_some,chosen,literal_round_trip]

def readRow (g : Graph) (i : Nat) : Clause Nat :=
  [readLiteral g (slot i 0),readLiteral g (slot i 1),readLiteral g (slot i 2)]

def reconstruct (g : Graph) : CNF Nat := (List.range (starts g).length).map (readRow g)

theorem reconstruct_image {g : Graph} {f : CNF Nat} (width : f.IsExactThreeDistinct)
    (same : SameGraph g (graph (bank f))) : reconstruct g = f := by
  have run := number_of_starts same
  have size : (reconstruct g).length = f.length := by simpa [reconstruct] using run
  apply List.ext_getElem size
  intro i hi hi'
  have atIndex : f[i]? = some f[i] := List.getElem?_eq_some_iff.mpr ⟨hi',rfl⟩
  have row : f[i] ∈ f := List.getElem_mem hi'
  have three : (f[i]).length = 3 := (width _ row).1
  have reads (j : Nat) (small : j < 3) := read_literal_image same atIndex small
  simp only [reconstruct,List.getElem_map,List.getElem_range]
  rw [readRow,reads 0 (by decide),reads 1 (by decide),reads 2 (by decide)]
  revert three
  generalize f[i] = c
  intro three
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp three
  rfl

def recover (g : Graph) : Option (CNF Nat) :=
  let f := reconstruct g
  if EUThreeSAT.syntaxCheck f && compare g (graph (bank f)) then some f else none

theorem recover_exact {g : Graph} {f : CNF Nat} :
    recover g = some f ↔ f.IsExactThreeDistinct ∧ SameGraph g (graph (bank f)) := by
  constructor
  · intro result
    change (if EUThreeSAT.syntaxCheck (reconstruct g) && compare g (graph (bank (reconstruct g)))
      then some (reconstruct g) else none) = some f at result
    split at result
    · rename_i pass
      obtain rfl := Option.some.inj result
      obtain ⟨correct,same⟩ := Bool.and_eq_true_iff.mp pass
      exact ⟨(EUThreeSAT.syntaxCheck_iff _).mp correct,(compare_exact ..).mp same⟩
    · simp at result
  · rintro ⟨width,same⟩
    simp [recover,reconstruct_image width same,(EUThreeSAT.syntaxCheck_iff _).mpr width,(compare_exact ..).mpr same]

theorem recovered_colour_iff {g : Graph} {f : CNF Nat} (found : recover g = some f) :
    Colourable g 3 ↔ f.NAESatisfiable := by
  obtain ⟨width,same⟩ := recover_exact.mp found
  exact same.colourable.trans (graph_exact width)

#print axioms number_of_starts
#print axioms read_literal_image
#print axioms reconstruct_image
#print axioms recover_exact
#print axioms recovered_colour_iff

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery
