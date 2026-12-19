import ResidualTransversalThreePorts

/-! Replace each old triple by five triples with at most one old vertex apiece. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open CanonicalResidual.ConflictTransversal

def portPairs : List (Nat × Nat) := [(2,4),(6,8),(0,10)]

def emitPort (key : Nat) (p : V × Nat) : List (Added V Nat) :=
  let pair := (portPairs[p.2]?).getD (2,4)
  [.inl p.1,fresh key pair.1,fresh key pair.2]

def emitEnds (key : Nat) : List (List (Added V Nat)) :=
  [[fresh key 1,fresh key 5,fresh key 9],[fresh key 3,fresh key 7,fresh key 11]]

def emitGroup (p : List V × Nat) : List (List (Added V Nat)) :=
  p.1.zipIdx.map (emitPort p.2) ++ emitEnds p.2

def privateCells (g : Instance V) : List (Cell (Added V Nat)) :=
  g.1.zipIdx.flatMap (fun p => threePortCells.map (mapCell (fresh p.2)))

def splitGroups (g : Instance V) : Instance (Added V Nat) :=
  (g.1.zipIdx.flatMap emitGroup,g.2.map (Padding.mapEdge Sum.inl) ++ edges (privateCells g))

def portMap (u v w : V) (key n : Nat) : Added V Nat :=
  if n = 12 then .inl u else if n = 13 then .inl v else if n = 14 then .inl w else fresh key n

theorem portMap_inner (u v w : V) (key : Nat) {n : Nat} (bound : n < 12) :
    portMap u v w key n = fresh key n := by
  have a : n ≠ 12 := by omega
  have b : n ≠ 13 := by omega
  have c : n ≠ 14 := by omega
  simp [portMap,a,b,c]

theorem emitGroup_map (u v w : V) (key : Nat) :
    emitGroup ([u,v,w],key) = threePortRows.map (List.map (portMap u v w key)) := rfl

theorem privateEdges (g : Instance V) : edges (privateCells g) =
    g.1.zipIdx.flatMap (fun p => threeSquares.map (Padding.mapEdge (fresh p.2))) := by
  rw [edges,privateCells,List.flatMap_assoc]
  apply List.flatMap_congr
  intro p _
  change edges (threePortCells.map (mapCell (fresh p.2))) = _
  rw [map_edges,threePort_edges]

private theorem innerEdge (e : Nat × Nat) (inside : e ∈ threeSquares) : e.1 < 12 ∧ e.2 < 12 :=
  (show ∀ e ∈ threeSquares, e.1 < 12 ∧ e.2 < 12 from by decide) e inside

theorem triple_of_length {B : List V} (width : B.length = 3) : ∃ u v w : V, B = [u,v,w] := by
  rcases B with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,xs⟩⟩⟩⟩ <;> simp at width
  exact ⟨u,v,w,rfl⟩

private def extend (blocks : List (List V)) (old : V → Bool) (x : Added V Nat) : Bool :=
  x.elim old (fun p =>
    let bits := ((blocks[p.1]?).getD []).map old
    threePortPick (bits[0]?.getD false) (bits[1]?.getD false) (bits[2]?.getD false) p.2)

private theorem extend_fresh {blocks : List (List V)} {i : Nat} {u v w : V} (found : blocks[i]? = some [u,v,w])
    (old : V → Bool) (n : Nat) : extend blocks old (fresh i n) = threePortPick (old u) (old v) (old w) n := by
  simp [extend,fresh,found]

private theorem extend_port {blocks : List (List V)} {i : Nat} {u v w : V} (found : blocks[i]? = some [u,v,w])
    (old : V → Bool) (n : Nat) : extend blocks old (portMap u v w i n) = threePortPick (old u) (old v) (old w) n := by
  by_cases a : n = 12
  · subst n
    rfl
  by_cases b : n = 13
  · subst n
    rfl
  by_cases c : n = 14
  · subst n
    rfl
  simpa [portMap,a,b,c] using extend_fresh found old n

theorem splitGroups_exact (g : Instance V) (width : ∀ B ∈ g.1, B.length = 3) :
    HasTransversal (splitGroups g) ↔ HasTransversal g := by
  constructor
  · rintro ⟨pick,hits,independent⟩
    refine ⟨fun v => pick (.inl v),?_,?_⟩
    · intro B used
      obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp used
      obtain ⟨u,v,w,rfl⟩ := triple_of_length (width B used)
      have indexed : ([u,v,w],i) ∈ g.1.zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
      let q (n : Nat) := pick (portMap u v w i n)
      have localHits : Meets q threePortRows := by
        intro T known
        have mapped : T.map (portMap u v w i) ∈ (splitGroups g).1 :=
          List.mem_flatMap.mpr ⟨([u,v,w],i),indexed,by rw [emitGroup_map]; exact List.mem_map_of_mem known⟩
        obtain ⟨z,inRow,on⟩ := hits _ mapped
        obtain ⟨n,inT,rfl⟩ := List.mem_map.mp inRow
        exact ⟨n,inT,on⟩
      have localIndependent : Independent q threeSquares := by
        intro e inEdges on
        obtain ⟨l,r⟩ := innerEdge e inEdges
        have mapped : Padding.mapEdge (fresh (V := V) i) e ∈ edges (privateCells g) := by
          rw [privateEdges]
          exact List.mem_flatMap.mpr ⟨([u,v,w],i),indexed,List.mem_map_of_mem inEdges⟩
        have old := independent (Padding.mapEdge (fresh i) e) (List.mem_append_right _ mapped)
        change pick (fresh i e.1) = true → pick (fresh i e.2) = false at old
        simpa only [q,portMap_inner _ _ _ _ r] using old (by simpa only [q,portMap_inner _ _ _ _ l] using on)
      rcases threePort_requires localHits localIndependent with left | mid | right
      · exact ⟨u,by simp,left⟩
      · exact ⟨v,by simp,mid⟩
      · exact ⟨w,by simp,right⟩
    · intro e used on
      exact independent (Padding.mapEdge Sum.inl e) (List.mem_append_left _ (List.mem_map_of_mem used)) on
  · rintro ⟨old,hits,independent⟩
    refine ⟨extend g.1 old,?_,?_⟩
    · intro T used
      obtain ⟨⟨B,i⟩,present,inG⟩ := List.mem_flatMap.mp used
      have found := List.mem_zipIdx_iff_getElem?.mp present
      have seen := List.mem_of_getElem? found
      obtain ⟨u,v,w,rfl⟩ := triple_of_length (width B seen)
      rw [emitGroup_map] at inG
      obtain ⟨L,known,rfl⟩ := List.mem_map.mp inG
      obtain ⟨x,inB,on⟩ := hits _ seen
      have allowed : old u = true ∨ old v = true ∨ old w = true := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at inB
        rcases inB with rfl | rfl | rfl
        · exact Or.inl on
        · exact Or.inr (Or.inl on)
        · exact Or.inr (Or.inr on)
      obtain ⟨n,inL,picked⟩ := threePortPick_meets allowed L known
      exact ⟨portMap u v w i n,List.mem_map_of_mem inL,(extend_port found old n).trans picked⟩
    · intro e used on
      rcases List.mem_append.mp used with prior | extra
      · obtain ⟨source,inG,rfl⟩ := List.mem_map.mp prior
        exact independent source inG on
      · rw [privateEdges] at extra
        obtain ⟨⟨B,i⟩,present,inG⟩ := List.mem_flatMap.mp extra
        obtain ⟨edge,seen,rfl⟩ := List.mem_map.mp inG
        have found := List.mem_zipIdx_iff_getElem?.mp present
        obtain ⟨u,v,w,rfl⟩ := triple_of_length (width B (List.mem_of_getElem? found))
        have chosen : threePortPick (old u) (old v) (old w) edge.1 = true :=
          (extend_fresh found old _).symm.trans on
        exact (extend_fresh found old _).trans (threePortPick_independent (old u) (old v) (old w) edge seen chosen)

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.splitGroups_exact
