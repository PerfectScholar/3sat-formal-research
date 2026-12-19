import ResidualNAEQuadraticCliqueOddTriplesRetract

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples

set_option maxHeartbeats 2100000

private theorem allocation_nonneg (r : Coupling) (v : Nat) : 0 ≤ allocation r v := by
  unfold allocation
  split <;> split <;> omega

private theorem allocation_sum_nonneg (es : List Coupling) (v : Nat) :
    0 ≤ (es.map (fun r => allocation r v)).sum := by
  induction es with
  | nil => simp
  | cons r rs ih => exact add_nonneg (allocation_nonneg r v) ih

theorem diagonal_positive (es : List Coupling) (v : Nat) : 0 < diagonalWeight es v := by
  unfold diagonalWeight
  have h := allocation_sum_nonneg es v
  omega

theorem diagonal_gt_row {es : List Coupling} {r : Coupling} (seen : r ∈ es) {v : Nat}
    (hit : v = r.1.1 ∨ v = r.1.2) : (r.2.natAbs : Int) < diagonalWeight es v := by
  have one : (r.2.natAbs : Int) ≤ allocation r v := by
    unfold allocation
    split <;> split <;> omega
  have amount : allocation r v ≤ (es.map (fun r => allocation r v)).sum := by
    induction es with
    | nil => simp at seen
    | cons s ss ih =>
      rcases List.mem_cons.mp seen with same | later
      · subst s
        exact le_add_of_nonneg_right (allocation_sum_nonneg ss v)
      · exact le_trans (ih later) (le_add_of_nonneg_left (allocation_nonneg s v))
  unfold diagonalWeight
  omega

private theorem find_key {es : List Coupling} {u v : Nat} {r : Coupling}
    (hit : es.find? (fun s => s.1 == edge u v) = some r) : r.1 = edge u v :=
  beq_iff_eq.mp (List.find?_some (p := fun (s : Coupling) => s.1 == edge u v) hit)

theorem diagonal_gt_lookup (es : List Coupling) (u v : Nat) :
    ((TwoClasses.lookupWeight es u v).natAbs : Int) < diagonalWeight es u := by
  cases found : es.find? (fun r => r.1 == edge u v) with
  | none => simpa [TwoClasses.lookupWeight,found] using diagonal_positive es u
  | some row =>
    have h := find_key found
    have endpoint : u = row.1.1 ∨ u = row.1.2 := by rw [h]; unfold edge; split <;> simp
    simpa [TwoClasses.lookupWeight,found] using diagonal_gt_row (List.mem_of_find?_eq_some found) endpoint

private theorem abs_lookup_cons {r : Coupling} {rs : List Coupling}
    (fresh : r.1 ∉ rs.map Prod.fst) (u v : Nat) :
    ((TwoClasses.lookupWeight (r::rs) u v).natAbs : Int) =
      ((TwoClasses.lookupWeight rs u v).natAbs : Int) +
        if r.1 = edge u v then (r.2.natAbs : Int) else 0 := by
  by_cases found : r.1 = edge u v
  · have miss : rs.find? (fun s => s.1 == edge u v) = none := by
      apply List.find?_eq_none.mpr
      intro s seen hit
      exact fresh (List.mem_map.mpr ⟨s,seen,(beq_iff_eq.mp hit).trans found.symm⟩)
    simp [TwoClasses.lookupWeight,found,miss]
  · simp [TwoClasses.lookupWeight,found]

private theorem single_mass {ns : List Nat} (nd : ns.Nodup) {v : Nat} (live : v ∈ ns) (w : Int) :
    (ns.map (fun u => if u = v then w else 0)).sum = w := by
  induction ns with
  | nil => simp at live
  | cons u us ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    by_cases h : u = v
    · subst u
      have onlyZeros : (us.map fun a => if a = v then w else 0) = us.map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro a liveA
        have ne : a ≠ v := fun same => outside (same ▸ liveA)
        simp [ne]
      simp [onlyZeros]
    · simp [h,ih tail ((List.mem_cons.mp live).resolve_left (Ne.symm h))]

private theorem row_incident_sum {ns : List Nat} (nd : ns.Nodup) (r : Coupling) (v : Nat)
    (order : r.1.1 < r.1.2) (left : r.1.1 ∈ ns) (right : r.1.2 ∈ ns) :
    (ns.map fun u => if r.1 = edge v u then (r.2.natAbs : Int) else 0).sum = allocation r v := by
  have key (u : Nat) : r.1 = edge v u ↔
      (v = r.1.1 ∧ u = r.1.2) ∨ (v = r.1.2 ∧ u = r.1.1) := by
    rcases r with ⟨⟨x,y⟩,w⟩
    change x < y at order
    change (x,y) = edge v u ↔ (v = x ∧ u = y) ∨ (v = y ∧ u = x)
    unfold edge
    split <;> simp only [Prod.mk.injEq] <;> omega
  simp only [key]
  by_cases first : v = r.1.1
  · simpa [first,order.ne,allocation] using single_mass nd right (r.2.natAbs : Int)
  · by_cases second : v = r.1.2
    · simpa [second,order.ne',allocation] using single_mass nd left (r.2.natAbs : Int)
    · simp [first,second,allocation]

theorem strict_budget {es : List Coupling} (canon : Fixed.Canonical es) (v : Nat) :
    diagonalWeight es v =
      1 + ((liveNames es).map (fun u => ((TwoClasses.lookupWeight es v u).natAbs : Int))).sum := by
  have eq (rows : List Coupling) (ns : List Nat) (clean : Fixed.Canonical rows) (nd : ns.Nodup)
      (cover : ∀ r ∈ rows, r.1.1 ∈ ns ∧ r.1.2 ∈ ns) :
      (ns.map (fun r => ((TwoClasses.lookupWeight rows v r).natAbs : Int))).sum =
        (rows.map (fun r => allocation r v)).sum := by
    induction rows with
    | nil => simp [TwoClasses.lookupWeight]
    | cons r rs ih =>
      obtain ⟨fresh,only⟩ := List.nodup_cons.mp clean.1
      have canonTail : Fixed.Canonical rs := ⟨only,fun s hs => clean.2 s (List.mem_cons_of_mem r hs)⟩
      have tail := ih canonTail (fun s hs => cover s (List.mem_cons_of_mem r hs))
      have head := cover r List.mem_cons_self
      have split : (ns.map (fun u => ((TwoClasses.lookupWeight (r::rs) v u).natAbs : Int))) =
          (ns.map fun u => ((TwoClasses.lookupWeight rs v u).natAbs : Int) +
            if r.1 = edge v u then (r.2.natAbs : Int) else 0) :=
        List.map_congr_left (fun u _ => abs_lookup_cons fresh v u)
      rw [split,List.sum_map_add,tail,row_incident_sum nd r v (clean.2 r List.mem_cons_self).1 head.1 head.2]
      simp [add_comm]
  rw [diagonalWeight,eq es (liveNames es) canon (Iteration.live_nodup _) (fun r hr =>
    ⟨Iteration.live_hit.mpr ⟨r,hr,Or.inl rfl⟩,Iteration.live_hit.mpr ⟨r,hr,Or.inr rfl⟩⟩)]

private theorem internal_mem {e : Energy} {x y : Nat} (order : x < y) (same : x/3 = y/3)
    (seen : x/3 ∈ liveNames e.2) : ((x,y),diagonalWeight e.2 (x/3)) ∈ (expandCore e).2 := by
  apply List.mem_append.mpr
  left
  apply List.mem_flatMap.mpr
  refine ⟨x/3,seen,?_⟩
  rw [internal_rows]
  have opts : (x,y) = (3*(x/3),3*(x/3)+1) ∨ (x,y) = (3*(x/3),3*(x/3)+2) ∨
      (x,y) = (3*(x/3)+1,3*(x/3)+2) := by
    simp only [Prod.mk.injEq]
    omega
  simpa using opts

private theorem across_mem {e : Energy} {x y : Nat} {r : Coupling} (seen : r ∈ e.2)
    (key : r.1 = (x/3,y/3)) (order : r.1.1 < r.1.2) : ((x,y),r.2) ∈ (expandCore e).2 := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨r,seen,?_⟩
  rw [crossing_rows order,key]
  refine List.mem_flatMap.mpr ⟨x%3,?_,List.mem_map.mpr ⟨y%3,?_,?_⟩⟩
  · simp; omega
  · simp; omega
  · simp only [Prod.mk.injEq,and_true]
    omega

private theorem row_read {e : Energy} (canon : Fixed.Canonical e.2) {r : Coupling}
    (seen : r ∈ (expandCore e).2) : r.1.1 < r.1.2 ∧
      r.1.1/3 ∈ liveNames e.2 ∧ r.1.2/3 ∈ liveNames e.2 ∧
      (if r.1.1/3 = r.1.2/3 then r.2 = diagonalWeight e.2 (r.1.1/3)
        else ∃ s ∈ e.2, s.1 = (r.1.1/3,r.1.2/3) ∧ s.2 = r.2) := by
  rcases List.mem_append.mp seen with inside | bridge
  · obtain ⟨v,present,hit⟩ := List.mem_flatMap.mp inside
    rw [internal_rows] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    have h0 : 3*v/3 = v := by omega
    have h1 : (3*v+1)/3 = v := by omega
    have h2 : (3*v+2)/3 = v := by omega
    rcases hit with rfl | rfl | rfl <;>
      simp [h0,h1,h2,present,show 3*v < 3*v+1 by omega,show 3*v < 3*v+2 by omega,
        show 3*v+1 < 3*v+2 by omega]
  · obtain ⟨s,hs,hit⟩ := List.mem_flatMap.mp bridge
    have order := (canon.2 s hs).1
    rw [crossing_rows order] at hit
    obtain ⟨i,hi,inMap⟩ := List.mem_flatMap.mp hit
    obtain ⟨j,hj,row⟩ := List.mem_map.mp inMap
    subst r
    have ib : i < 3 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have jb : j < 3 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
    have p : (3*s.1.1+i)/3 = s.1.1 := by omega
    have q : (3*s.1.2+j)/3 = s.1.2 := by omega
    have left : s.1.1 ∈ liveNames e.2 := Iteration.live_hit.mpr ⟨s,hs,Or.inl rfl⟩
    have right : s.1.2 ∈ liveNames e.2 := Iteration.live_hit.mpr ⟨s,hs,Or.inr rfl⟩
    simp only [p,q]
    simp only [order.ne,↓reduceIte]
    exact ⟨by omega,left,right,s,hs,rfl,rfl⟩

theorem live_iff_owner {e : Energy} (canon : Fixed.Canonical e.2) (x : Nat) :
    x ∈ liveNames (expandCore e).2 ↔ x/3 ∈ liveNames e.2 := by
  constructor
  · intro live
    obtain ⟨r,seen,atEnd⟩ := Iteration.live_hit.mp live
    have h := row_read canon seen
    rcases atEnd with h' | h' <;> rw [h']
    · exact h.2.1
    · exact h.2.2.1
  · intro live
    by_cases h : x % 3 = 0
    · have same : x/3 = (x+1)/3 := by omega
      exact Iteration.live_hit.mpr ⟨_,internal_mem (by omega : x < x+1) same live,Or.inl rfl⟩
    · have order : 3*(x/3) < x := by omega
      have same : (3*(x/3))/3 = x/3 := by omega
      exact Iteration.live_hit.mpr ⟨_,internal_mem order same (same.symm ▸ live),Or.inr rfl⟩

private theorem lookup_ordered {e : Energy} (canon : Fixed.Canonical e.2) {x y : Nat}
    (order : x < y) (live : x/3 ∈ liveNames e.2) :
    TwoClasses.lookupWeight (expandCore e).2 x y =
      if x/3 = y/3 then diagonalWeight e.2 (x/3) else TwoClasses.lookupWeight e.2 (x/3) (y/3) := by
  let rows := (expandCore e).2
  have xy : edge x y = (x,y) := by simp [edge,order.le]
  have key (r : Coupling) : (r.1 == edge x y) = true ↔ r.1 = (x,y) := by simp [xy]
  by_cases same : x/3 = y/3
  · have existsRow := internal_mem order same live
    cases found : rows.find? (fun r => r.1 == edge x y) with
    | none => exact ((List.find?_eq_none.mp found) _ existsRow ((key _).mpr rfl)).elim
    | some r =>
      have hk : r.1 = (x,y) := (find_key found).trans xy
      have ⟨_,_,_,weight⟩ := row_read canon (List.mem_of_find?_eq_some found)
      rw [hk] at weight
      change ((rows.find? _).map Prod.snd).getD 0 = _
      simpa [found,same] using weight
  · have order' : x/3 < y/3 := by omega
    have baseKey (r : Coupling) : (r.1 == edge (x/3) (y/3)) = true ↔ r.1 = (x/3,y/3) := by
      simp [edge,order'.le]
    cases outer : rows.find? (fun r => r.1 == edge x y) with
    | none =>
      cases inner : e.2.find? (fun r => r.1 == edge (x/3) (y/3)) with
      | none =>
        change ((rows.find? _).map Prod.snd).getD 0 = _
        simp [outer,same,TwoClasses.lookupWeight,inner]
      | some s =>
        have seen := List.mem_of_find?_eq_some inner
        have matchKey : s.1 = (x/3,y/3) := (find_key inner).trans (by simp [edge,order'.le])
        have hit := across_mem seen matchKey (canon.2 s seen).1
        exact ((List.find?_eq_none.mp outer) _ hit ((key _).mpr rfl)).elim
    | some r =>
      have hk : r.1 = (x,y) := (find_key outer).trans xy
      have ⟨_,_,_,weight⟩ := row_read canon (List.mem_of_find?_eq_some outer)
      rw [hk] at weight
      simp only [same,↓reduceIte] at weight
      obtain ⟨s,hs,sk,sw⟩ := weight
      cases inner : e.2.find? (fun r => r.1 == edge (x/3) (y/3)) with
      | none => exact ((List.find?_eq_none.mp inner) s hs ((baseKey _).mpr sk)).elim
      | some t =>
        have tk : t.1 = (x/3,y/3) := (find_key inner).trans (by simp [edge,order'.le])
        have unique := List.inj_on_of_nodup_map canon.1 hs (List.mem_of_find?_eq_some inner) (sk.trans tk.symm)
        change ((rows.find? _).map Prod.snd).getD 0 = _
        simp [outer,same,TwoClasses.lookupWeight,inner,← unique,sw]

theorem lookup_clones {e : Energy} (canon : Fixed.Canonical e.2) {x y : Nat} (off : x ≠ y)
    (liveX : x ∈ liveNames (expandCore e).2) (liveY : y ∈ liveNames (expandCore e).2) :
    TwoClasses.lookupWeight (expandCore e).2 x y =
      if x/3 = y/3 then diagonalWeight e.2 (x/3) else TwoClasses.lookupWeight e.2 (x/3) (y/3) := by
  rcases lt_or_gt_of_ne off with less | more
  · exact lookup_ordered canon less ((live_iff_owner canon x).mp liveX)
  · rw [TwoClasses.lookup_comm _ x y,lookup_ordered canon more ((live_iff_owner canon y).mp liveY)]
    by_cases same : x/3 = y/3
    · simp [same]
    · simp [same,Ne.symm same,TwoClasses.lookup_comm e.2 (y/3) (x/3)]

theorem twins_exact {e : Energy} (canon : Fixed.Canonical e.2) {x y : Nat}
    (liveX : x ∈ liveNames (expandCore e).2) (liveY : y ∈ liveNames (expandCore e).2) :
    TwoClasses.twins (expandCore e).2 (liveNames (expandCore e).2) x y = true ↔ x/3 = y/3 := by
  have makeOther : ∃ z, z ≠ x ∧ z/3 = x/3 := by
    by_cases h : x%3 = 0
    · exact ⟨x+1,by omega,by omega⟩
    · exact ⟨3*(x/3),by omega,by omega⟩
  constructor
  · intro trueTwin
    by_contra apart
    obtain ⟨z,zx,owner⟩ := makeOther
    have zy : z ≠ y := fun h => apart (owner.symm.trans (congrArg (· / 3) h))
    have liveZ := (live_iff_owner canon z).mpr (owner.symm ▸ (live_iff_owner canon x).mp liveX)
    have equal := TwoClasses.twins_iff.mp trueTwin z liveZ zx zy
    rw [lookup_clones canon (Ne.symm zx) liveX liveZ,lookup_clones canon (Ne.symm zy) liveY liveZ] at equal
    rw [owner] at equal
    simp only [↓reduceIte,Ne.symm apart] at equal
    rw [TwoClasses.lookup_comm e.2 (y/3) (x/3)] at equal
    have lt := diagonal_gt_lookup e.2 (x/3) (y/3)
    rw [← equal,Int.natAbs_of_nonneg (diagonal_positive _ _).le] at lt
    exact (lt_irrefl _ lt)
  · intro same
    apply TwoClasses.twins_iff.mpr
    intro z liveZ zx zy
    rw [lookup_clones canon (Ne.symm zx) liveX liveZ,lookup_clones canon (Ne.symm zy) liveY liveZ,same]

private theorem copies_members {v x : Nat} : x ∈ copies v ↔ x/3 = v := by
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem filter_copies {e : Energy} (canon : Fixed.Canonical e.2) {u : Nat}
    (live : u ∈ liveNames (expandCore e).2) :
    ((liveNames (expandCore e).2).filter (TwoClasses.twins (expandCore e).2 (liveNames (expandCore e).2) u)).Perm
      (copies (u/3)) := by
  have nd : (copies (u/3)).Nodup := by
    simp [copies]
  apply (List.perm_ext_iff_of_nodup ((Iteration.live_nodup _).sublist List.filter_sublist) nd).mpr
  intro x
  rw [List.mem_filter,copies_members]
  constructor
  · intro ⟨hx,pass⟩
    exact ((twins_exact canon live hx).mp pass).symm
  · intro h
    have hx := (live_iff_owner canon x).mpr (h.symm ▸ (live_iff_owner canon u).mp live)
    exact ⟨hx,(twins_exact canon live hx).mpr h.symm⟩

theorem classes_are_triples {e : Energy} (canon : Fixed.Canonical e.2) :
    (∀ c ∈ classes (expandCore e).2 (liveNames (expandCore e).2),
      ∃ v ∈ liveNames e.2, c.Perm (copies v)) ∧
    (∀ v ∈ liveNames e.2, ∃ c ∈ classes (expandCore e).2 (liveNames (expandCore e).2), c.Perm (copies v)) := by
  constructor
  · intro c seen
    obtain ⟨u,live,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp seen)
    exact ⟨u/3,(live_iff_owner canon u).mp live,filter_copies canon live⟩
  · intro v live
    have coordinate : (3*v)/3 = v := by omega
    have root := (live_iff_owner canon (3*v)).mpr (coordinate.symm ▸ live)
    have hf := filter_copies canon root
    rw [coordinate] at hf
    exact ⟨_,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨3*v,root,rfl⟩),hf⟩

#print axioms diagonal_gt_lookup
#print axioms strict_budget
#print axioms live_iff_owner
#print axioms lookup_clones
#print axioms twins_exact
#print axioms classes_are_triples

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples
