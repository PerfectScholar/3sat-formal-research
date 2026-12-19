import ResidualHornSharedProductFactoredTransversalFansScan

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseLearning (pin)
open AffineClauseVolume (deny)

set_option maxRecDepth 19000
set_option maxHeartbeats 4500000

def conflictEdges (ms : List Mark) : Graph :=
  ms.flatMap fun l => (ms.filter (opposed l)).map fun r => (l.1,r.1)

def packed (f : CNF Nat) : Graph :=
  [(0,1),(0,2)] ++ ((marks f).map fun l => (0,l.1)) ++ conflictEdges (marks f)

theorem packed_query (f : CNF Nat) : query f (packed f) = source (encode f) := by
  simp [query,packed,conflictEdges,source,encode,ordinary,conflicts,
    List.map_flatMap,List.map_map,Function.comp_def]

private theorem mark_valid {f : CNF Nat} {l : Mark} (hit : l ∈ marks f) :
    l.1 / 3 < f.length+1 := by
  obtain ⟨⟨c,i⟩,hi,j,hj,rfl⟩ := mark_mem.mp hit
  have live := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hi)).1
  change slot (i+1) j/3 < f.length+1
  rw [slot_block (i+1) hj]
  omega

private theorem conflict_edges_mem {ms : List Mark} {u v : Nat} :
    (u,v) ∈ conflictEdges ms ↔
    ∃ l ∈ ms, ∃ r ∈ ms, opposed l r = true ∧ l.1 = u ∧ r.1 = v := by
  simp only [conflictEdges,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨l,hl,r,⟨hr,test⟩,a,b⟩
    exact ⟨l,hl,r,hr,test,a,b⟩
  · rintro ⟨l,hl,r,hr,test,a,b⟩
    exact ⟨l,hl,r,⟨hr,test⟩,a,b⟩

theorem packed_shape (f : CNF Nat) : Shaped f (packed f) := by
  rintro ⟨u,v⟩ used
  rcases List.mem_append.mp used with pads | linked
  · rcases List.mem_append.mp pads with tiny | anchors
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at tiny
      rcases tiny with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    · obtain ⟨l,hl,eq⟩ := List.mem_map.mp anchors
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨by have := mark_lower hl; omega,by omega,mark_valid hl⟩
  · obtain ⟨l,hl,r,hr,opp,rfl,rfl⟩ := conflict_edges_mem.mp linked
    have apart := (Bool.and_eq_true_iff.mp opp).1
    exact ⟨by simpa [bne_iff_ne] using apart,mark_valid hl,mark_valid hr⟩

theorem anchor_fan {f : CNF Nat} (nonempty : f ≠ []) : Fan f (packed f) 0 := by
  cases f with
  | nil => contradiction
  | cons r rs =>
    refine ⟨1,by simp,by decide,?_⟩
    intro j small
    have hit : (r,0) ∈ (r::rs).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr rfl
    have marked : mark (r,0) j ∈ marks (r::rs) := mark_mem.mpr ⟨(r,0),hit,j,small,rfl⟩
    exact .inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem marked)))

private theorem attached_one {f : CNF Nat} {u : Nat} (h : Adj (packed f) u 1) : u = 0 := by
  have forward {l r : Nat} (used : (l,r) ∈ packed f) :
      (l = 1 → r = 0) ∧ (r = 1 → l = 0) := by
    rcases List.mem_append.mp used with pads | linked
    · rcases List.mem_append.mp pads with tiny | anchors
      · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at tiny
        rcases tiny with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      · obtain ⟨m,hm,eq⟩ := List.mem_map.mp anchors
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simp
    · obtain ⟨l',hl,r',hr,_,rfl,rfl⟩ := conflict_edges_mem.mp linked
      have left := mark_lower hl
      have right := mark_lower hr
      exact ⟨by omega,by omega⟩
  exact h.elim (fun used => (forward used).2 rfl) (fun used => (forward used).1 rfl)

private theorem external_conflict {f : CNF Nat} {u v : Nat} (zero : u ≠ 0) (far : 3 ≤ v)
    (used : Adj (packed f) u v) :
    ∃ l ∈ marks f, ∃ r ∈ marks f,l.1 = u ∧ r.1 = v ∧ l.2.1 = r.2.1 := by
  have forward {x y : Nat} (h : (x,y) ∈ packed f) (hx : x ≠ 0) :
      ∃ l ∈ marks f, ∃ r ∈ marks f,l.1 = x ∧ r.1 = y ∧ l.2.1 = r.2.1 := by
    rcases List.mem_append.mp h with pads | linked
    · rcases List.mem_append.mp pads with tiny | anchors
      · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at tiny
        rcases tiny with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> contradiction
      · obtain ⟨m,_,eq⟩ := List.mem_map.mp anchors
        exact (hx (Prod.mk.inj eq).1.symm).elim
    · obtain ⟨l,hl,r,hr,opp,a,b⟩ := conflict_edges_mem.mp linked
      have flip := beq_iff_eq.mp (Bool.and_eq_true_iff.mp opp).2
      have sameVar : l.2.1 = (AffineClauseVolume.opposite r.2).1 :=
        congrArg (fun s : Literal Nat => s.1) flip
      exact ⟨l,hl,r,hr,a,b,sameVar⟩
  have nonzero : v ≠ 0 := by omega
  rcases used with h | h
  · exact forward h zero
  · obtain ⟨r,hr,l,hl,a,b,eq⟩ := forward h nonzero
    exact ⟨l,hl,r,hr,b,a,eq.symm⟩

theorem only_anchor_fan {f : CNF Nat} (shape : f.IsExactThreeDistinct) {u : Nat}
    (fan : Fan f (packed f) u) : u = 0 := by
  by_contra zero
  obtain ⟨i,live,_,near⟩ := fan
  cases i with
  | zero => exact zero (attached_one (near 1 (by decide)))
  | succ i =>
    have fits : i < f.length := by omega
    let c := f[i]
    have hit : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem fits)
    have part (j : Nat) (hj : j < 3) :
        ∃ l ∈ marks f,l.1 = u ∧ l.2.1 = (c.getD j (0,false)).1 := by
      have far : 3 ≤ slot (i+1) j := by dsimp [slot]; omega
      obtain ⟨l,hl,r,hr,a,b,eq⟩ := external_conflict zero far (near j hj)
      have marked : mark (c,i) j ∈ marks f := mark_mem.mpr ⟨(c,i),hit,j,hj,rfl⟩
      have same := unique_label hr marked b
      exact ⟨l,hl,a,eq.trans (congrArg (fun m : Mark => m.2.1) same)⟩
    obtain ⟨l,hl,lu,literal0⟩ := part 0 (by decide)
    obtain ⟨r,hr,ru,literal1⟩ := part 1 (by decide)
    have read : (c.getD 0 (0,false)).1 = (c.getD 1 (0,false)).1 :=
      literal0.symm.trans ((congrArg (fun m : Mark => m.2.1) (unique_label hl hr (lu.trans ru.symm))).trans literal1)
    have cls := shape c (List.getElem_mem fits)
    obtain ⟨a,b,d,eq,distinct,_,_⟩ := Clause.isExactThreeDistinct_iff.mp cls
    rw [eq] at read
    exact distinct read

theorem packed_centres {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nonempty : f ≠ []) :
    centres (f,packed f) = [0] := by
  have c0 : 0 ∈ centres (f,packed f) :=
    (centres_exact (packed_shape f) 0).mpr (anchor_fan nonempty)
  have only : ∀ u ∈ centres (f,packed f),u = 0 := fun u hu =>
    only_anchor_fan shape ((centres_exact (packed_shape f) u).mp hu)
  have unique : (centres (f,packed f)).Nodup :=
    (List.nodup_range).filter _
  cases h : centres (f,packed f) with
  | nil => simp [h] at c0
  | cons u rest =>
    have eq := only u (by simp [h])
    subst u
    have absent := (List.nodup_cons.mp (h ▸ unique)).1
    have empty : rest = [] := List.eq_nil_iff_forall_not_mem.mpr (fun v hv =>
      absent ((only v (by simp [h,hv])) ▸ hv))
    simp [empty]

theorem packed_compile {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nonempty : f ≠ []) :
    compile (f,packed f) =
      (board f ++ [pin (0,false)],(conflicts (marks f)).map deny) := by
  have survivors :
      ((conflictEdges (marks f)).filter (keep [0])) = conflictEdges (marks f) := by
    apply List.filter_eq_self.mpr
    rintro ⟨u,v⟩ used
    obtain ⟨l,hl,r,hr,_,rfl,rfl⟩ := conflict_edges_mem.mp used
    have positiveL := mark_lower hl
    have positiveR := mark_lower hr
    have nonzeroL : l.1 ≠ 0 := by omega
    have nonzeroR : r.1 ≠ 0 := by omega
    simp [keep,nonzeroL,nonzeroR]
  have edges : ((packed f).filter (keep [0])) = conflictEdges (marks f) := by
    unfold packed
    rw [List.filter_append,List.filter_append,survivors]
    simp [List.filter_map,keep]
  unfold compile
  rw [show centres (f,packed f) = [0] from packed_centres shape nonempty]
  change (board f ++ [pin (0,false)],
    ((packed f).filter (keep [0])).map (fun e => deny (edge e.1 e.2))) = _
  rw [edges]
  simp [conflictEdges,conflicts,List.map_flatMap,List.map_map,Function.comp_def]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans
