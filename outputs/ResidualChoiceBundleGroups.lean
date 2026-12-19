import ResidualChoiceHallInduced
import ResidualChoiceMaximumRepair

/-! Each exceptional pair gives a group of two rows. The other rows are singleton groups. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection

open ConflictTransversal ConflictTransversal.ClassRelaxation

abbrev Group := Nat × Option Nat
abbrev Bundle := List Color

def rows (g : Group) : List Nat := g.1 :: g.2.toList

def owner (e : Pair) : Group := (e.1.1,some e.2.1)

def paired (q : Input) : List Group := ((pool q).map owner).dedup

def groups (q : Input) : List Group :=
  paired q ++ ((List.range q.1.1.length).filter (fun r =>
    !((paired q).flatMap rows).contains r)).map (·,none)

def wellGrouped (q : Input) : Bool := distinctList ((groups q).flatMap rows)

def RowAligned (q : Input) : Prop :=
  ∀ r ∈ q.1.1, ∀ v ∈ r, ∀ w ∈ r, v.1 = w.1

theorem labeled_aligned (f : Cslib.Logic.PL.CNF Nat) : RowAligned (labeled f) := by
  intro r member v hv w hw
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (show r ∈ (f.zipIdx.map ConflictTransversal.block) from member)
  exact (block_iff.mp hv).1.trans (block_iff.mp hw).1.symm

theorem project_aligned {q : Input} (aligned : RowAligned q) (indices : List Nat) :
    RowAligned (HallProbe.Induced.project q indices) := by
  intro r found
  obtain ⟨e,seen,rfl⟩ := List.mem_map.mp found
  have present : e ∈ q.1.1.zipIdx := (List.mem_filter.mp seen).1
  obtain ⟨b,atRow⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp present)
  exact aligned e.1 (atRow ▸ List.getElem_mem b)

private theorem in_pair {q : Input} {g : Group} : g ∈ paired q ↔ ∃ e ∈ pool q, owner e = g := by
  simp [paired]

private theorem span_exact {q : Input} {g : Group} (listed : g ∈ groups q) :
    (∃ e ∈ pool q, owner e = g) ∨
      (g.2 = none ∧ g.1 < q.1.1.length ∧ g.1 ∉ (paired q).flatMap rows) := by
  unfold groups at listed
  rcases List.mem_append.mp listed with pair | single
  · exact Or.inl (in_pair.mp pair)
  · obtain ⟨r,filtered,rfl⟩ := List.mem_map.mp single
    obtain ⟨idx,off⟩ := List.mem_filter.mp filtered
    exact Or.inr ⟨rfl,List.mem_range.mp idx,fun h => by
      have no : ((paired q).flatMap rows).contains r = false := by
        simpa only [Bool.not_eq_true'] using off
      exact Bool.false_ne_true (no.symm.trans (List.contains_iff_mem.mpr h))⟩

theorem all_rows_grouped (q : Input) {r : Nat} (inside : r < q.1.1.length) :
    ∃ g ∈ groups q, r ∈ rows g := by
  by_cases seen : r ∈ (paired q).flatMap rows
  · obtain ⟨g,hg,edge⟩ := List.mem_flatMap.mp seen
    exact ⟨g,List.mem_append_left _ hg,edge⟩
  · refine ⟨(r,none),List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_range.mpr inside,by simp [seen]⟩)),by simp [rows]⟩

private theorem pair_info {q : Input} (shape : Shape q) {e : Pair} (listed : e ∈ pool q) :
    Exception q (key e) e.1.2.1 e.2.2.1 := by
  have p := pool_exact.mp listed
  obtain ⟨i,first⟩ := (marked_exact shape _).mp p.1
  obtain ⟨j,second⟩ := (marked_exact shape _).mp p.2.1
  have label : HasColor q e.2.2.1 e.1.2.2 := by
    rw [p.2.2.2.1]
    exact second.2.1
  refine ⟨?_,first.2.1,label,p.2.2.2.2⟩
  intro eq
  have row := MaximumRepair.vertex_row_unique shape first.1 (eq.symm ▸ second.1)
  exact Nat.ne_of_lt p.2.2.1 (congrArg Fin.val row)

private theorem endpoint {q : Input} (shape : Shape q) {e : Pair} (listed : e ∈ pool q)
    {a : Mark} (hit : a ∈ [e.1,e.2]) : a ∈ marked q ∧
      SeparateRows.Endpoint q a.2.1 ∧ a.2.2 = key e := by
  have p := pool_exact.mp listed
  have ex := pair_info shape listed
  rcases List.mem_cons.mp hit with rfl | remaining
  · exact ⟨p.1,⟨_,_,ex⟩,rfl⟩
  · obtain rfl := List.mem_singleton.mp remaining
    exact ⟨p.2.1,⟨_,_,ex.1.symm,ex.2.2.1,ex.2.1,fun edge => ex.2.2.2 (Or.symm edge)⟩,p.2.2.2.1.symm⟩

private theorem endpoint_same_color {q : Input} (shape : Shape q) (aligned : RowAligned q)
    (separate : SeparateRows.Separated q) {a b : Mark} (ar : a ∈ marked q) (br : b ∈ marked q)
    (ae : SeparateRows.Endpoint q a.2.1) (be : SeparateRows.Endpoint q b.2.1) (same : a.1 = b.1) :
    a.2.2 = b.2.2 := by
  obtain ⟨i,first⟩ := (marked_exact shape a).mp ar
  obtain ⟨j,second⟩ := (marked_exact shape b).mp br
  have side : b.2.1 ∈ q.1.1[a.1] := by simpa only [same] using second.1
  have sameRow := aligned _ (List.getElem_mem i) a.2.1 first.1 b.2.1 side
  have eq := separate sameRow ae be
  have tagged : HasColor q a.2.1 b.2.2 := by rw [eq]; exact second.2.1
  exact shape.labels_unique first.2.1 tagged

private theorem row_of_equal_vertices {q : Input} (shape : Shape q) {a b : Mark}
    (ar : a ∈ marked q) (br : b ∈ marked q) (same : a.2.1 = b.2.1) : a.1 = b.1 := by
  obtain ⟨i,first⟩ := (marked_exact shape a).mp ar
  obtain ⟨j,second⟩ := (marked_exact shape b).mp br
  exact congrArg Fin.val (MaximumRepair.vertex_row_unique shape first.1 (same.symm ▸ second.1))

private theorem pair_overlap {q : Input} (shape : Shape q) (aligned : RowAligned q)
    (separate : SeparateRows.Separated q) {e f : Pair} (he : e ∈ pool q) (hf : f ∈ pool q)
    {r : Nat} (atE : r ∈ rows (owner e)) (atF : r ∈ rows (owner f)) : owner e = owner f := by
  have each (p : Pair) : rows (owner p) = [p.1.1,p.2.1] := rfl
  rw [each] at atE atF
  have endpointsE : r ∈ ([e.1,e.2] : List Mark).map Prod.fst := atE
  have endpointsF : r ∈ ([f.1,f.2] : List Mark).map Prod.fst := atF
  obtain ⟨a,ha,ar⟩ := List.mem_map.mp endpointsE
  obtain ⟨b,hb,br⟩ := List.mem_map.mp endpointsF
  obtain ⟨am,ae,ak⟩ := endpoint shape he ha
  obtain ⟨bm,be,bk⟩ := endpoint shape hf hb
  have same := ak.symm.trans ((endpoint_same_color shape aligned separate am bm ae be (ar.trans br.symm)).trans bk)
  have ex := pair_info shape he
  have fx : Exception q (key e) f.1.2.1 f.2.2.1 := same.symm ▸ pair_info shape hf
  have pe := pool_exact.mp he
  have pf := pool_exact.mp hf
  rcases shape.one_exception ex fx with direct | swapped
  · have left := row_of_equal_vertices shape pe.1 pf.1 direct.1
    have right := row_of_equal_vertices shape pe.2.1 pf.2.1 direct.2
    simp [owner,left,right]
  · have left := row_of_equal_vertices shape pe.1 pf.2.1 swapped.1
    have right := row_of_equal_vertices shape pe.2.1 pf.1 swapped.2
    have before := pe.2.2.1
    have after := pf.2.2.1
    omega

theorem every_group_row_in_bounds {q : Input} (shape : Shape q) {g : Group}
    (found : g ∈ groups q) : ∀ r ∈ rows g, r < q.1.1.length := by
  intro r seen
  rcases span_exact found with ⟨e,he,rfl⟩ | ⟨none,bound,_⟩
  · have p := pool_exact.mp he
    change r ∈ [e.1.1,e.2.1] at seen
    rcases List.mem_cons.mp seen with rfl | tail
    · exact ((marked_exact shape _).mp p.1).choose
    · obtain rfl := List.mem_singleton.mp tail
      exact ((marked_exact shape _).mp p.2.1).choose
  · simpa [rows,none] using (show r = g.1 from by simpa [rows,none] using seen).symm ▸ bound

private theorem group_rows_nodup {q : Input} {g : Group} (found : g ∈ groups q) : (rows g).Nodup := by
  rcases span_exact found with ⟨e,he,rfl⟩ | ⟨none,_,_⟩
  · have ne := Nat.ne_of_lt (pool_exact.mp he).2.2.1
    simp [rows,owner,ne]
  · simp [rows,none]

theorem groups_nodup (q : Input) : (groups q).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨List.nodup_dedup _,?_,?_⟩
  · exact (List.filter_sublist.nodup List.nodup_range).map (fun _ _ h => congrArg Prod.fst h)
  · rw [List.disjoint_left]
    intro g pair one
    obtain ⟨e,_,rfl⟩ := in_pair.mp pair
    obtain ⟨r,_,impossible⟩ := List.mem_map.mp one
    cases congrArg Prod.snd impossible

private theorem unique_of_aligned {q : Input} (shape : Shape q) (aligned : RowAligned q)
    (separate : SeparateRows.Separated q) {g h : Group} (first : g ∈ groups q) (second : h ∈ groups q)
    {r : Nat} (left : r ∈ rows g) (right : r ∈ rows h) : g = h := by
  rcases span_exact first with ⟨e,he,rfl⟩ | ⟨noneG,_,offG⟩
  · rcases span_exact second with ⟨f,hf,rfl⟩ | ⟨noneH,_,offH⟩
    · exact pair_overlap shape aligned separate he hf left right
    · have same : r = h.1 := by simpa [rows,noneH] using right
      exact (offH (same ▸ List.mem_flatMap.mpr ⟨owner e,in_pair.mpr ⟨e,he,rfl⟩,left⟩)).elim
  · rcases span_exact second with ⟨f,hf,rfl⟩ | ⟨noneH,_,_⟩
    · have same : r = g.1 := by simpa [rows,noneG] using left
      exact (offG (same ▸ List.mem_flatMap.mpr ⟨owner f,in_pair.mpr ⟨f,hf,rfl⟩,right⟩)).elim
    · have a : r = g.1 := by simpa [rows,noneG] using left
      have b : r = h.1 := by simpa [rows,noneH] using right
      exact Prod.ext (a.symm.trans b) (noneG.trans noneH.symm)

theorem wellGrouped_aligned {q : Input} (shape : Shape q) (aligned : RowAligned q)
    (separate : SeparateRows.Separated q) : wellGrouped q = true := by
  apply beq_iff_eq.mpr
  apply List.nodup_iff_length_dedup_eq.mp
  apply List.nodup_flatMap.mpr
  exact ⟨fun _ listed => group_rows_nodup listed,
    (groups_nodup q).imp_of_mem (fun hg hh distinct =>
      List.disjoint_left.mpr fun _ left right => distinct (unique_of_aligned shape aligned separate hg hh left right))⟩

theorem unique_group {q : Input} (checked : wellGrouped q = true)
    {g h : Group} (left : g ∈ groups q) (right : h ∈ groups q) {r : Nat}
    (here : r ∈ rows g) (there : r ∈ rows h) : g = h := by
  have flat : ((groups q).flatMap rows).Nodup := by
    simpa only [wellGrouped,distinctList,beq_iff_eq,List.nodup_iff_length_dedup_eq] using checked
  by_contra different
  obtain ⟨i,atI,getI⟩ := List.mem_iff_getElem.mp left
  obtain ⟨j,atJ,getJ⟩ := List.mem_iff_getElem.mp right
  have ne : i ≠ j := by
    intro eq
    subst j
    exact different (getI.symm.trans getJ)
  have hi : i < ((groups q).map rows).length := by simpa using atI
  have hj : j < ((groups q).map rows).length := by simpa using atJ
  have disjointRows := (List.nodup_flatten.mp (by simpa [List.flatMap] using flat :
    (((groups q).map rows).flatten).Nodup)).2
  rcases lt_or_gt_of_ne ne with ij | ji
  · have d := disjointRows.rel_getElem_of_lt hi hj ij
    exact (List.disjoint_left.mp d) (by simpa only [List.getElem_map,getI] using here)
      (by simpa only [List.getElem_map,getJ] using there)
  · have d := disjointRows.rel_getElem_of_lt hj hi ji
    exact (List.disjoint_left.mp d) (by simpa only [List.getElem_map,getJ] using there)
      (by simpa only [List.getElem_map,getI] using here)


theorem owner_in_groups {q : Input} {e : Pair} (used : e ∈ pool q) : owner e ∈ groups q :=
  List.mem_append_left _ (in_pair.mpr ⟨e,used,rfl⟩)

theorem pair_group_order {q : Input} {i j : Nat} (used : (i,some j) ∈ groups q) : i < j := by
  rcases span_exact used with ⟨e,he,same⟩ | ⟨bad,_,_⟩
  · have first : e.1.1 = i := congrArg Prod.fst same
    have last : e.2.1 = j := Option.some.inj (congrArg Prod.snd same)
    rw [← first,← last]
    exact (pool_exact.mp he).2.2.1
  · contradiction

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection
