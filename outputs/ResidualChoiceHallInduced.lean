import ResidualChoiceHallProbe
import ResidualTransversalSeparateRows

/-! Induce the conflict instance on selected row occurrences, keeping the supplied colors. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Induced

open ConflictTransversal ConflictTransversal.ClassRelaxation
open HallCore

def indexed (q : Input) (rows : List Nat) : List (List Vertex × Nat) :=
  q.1.1.zipIdx.filter (fun p => rows.contains p.2)

def blocks (q : Input) (rows : List Nat) : List (List Vertex) := (indexed q rows).map Prod.fst

def project (q : Input) (rows : List Nat) : Input :=
  let inside := blocks q rows
  let live := inside.flatten
  ((inside,q.1.2.filter (fun e => live.contains e.1 && live.contains e.2)),
    q.2.filter (fun tag => live.contains tag.1))

private theorem blocks_sublist (q : Input) (rows : List Nat) : List.Sublist (blocks q rows) q.1.1 := by
  have sub : (indexed q rows).Sublist q.1.1.zipIdx := by
    unfold indexed
    exact List.filter_sublist
  have lifted : (blocks q rows).Sublist (q.1.1.zipIdx.map Prod.fst) := sub.map Prod.fst
  rw [List.zipIdx_map_fst] at lifted
  exact lifted

private theorem original_tag {q : Input} {rows : List Nat} {v : Vertex} {c : Color} :
    HasColor (project q rows) v c ↔ HasColor q v c ∧ v ∈ (blocks q rows).flatten := by
  simp [HasColor,project]

private theorem edge_exact {q : Input} {rows : List Nat} {e : Vertex × Vertex} :
    e ∈ (project q rows).1.2 ↔ e ∈ q.1.2 ∧ e.1 ∈ (blocks q rows).flatten ∧ e.2 ∈ (blocks q rows).flatten := by
  simp [project]

theorem adjacency_exact {q : Input} {rows : List Nat} {v w : Vertex}
    (hv : v ∈ (blocks q rows).flatten) (hw : w ∈ (blocks q rows).flatten) :
    Adjacent (project q rows).1.2 v w ↔ Adjacent q.1.2 v w := by
  simp only [Adjacent,edge_exact,hv,hw,and_true]

theorem exception_lifts {q : Input} {rows : List Nat} {c : Color} {v w : Vertex}
    (e : Exception (project q rows) c v w) : Exception q c v w := by
  have hv := original_tag.mp e.2.1
  have hw := original_tag.mp e.2.2.1
  exact ⟨e.1,hv.1,hw.1,fun conflict => e.2.2.2 ((adjacency_exact hv.2 hw.2).mpr conflict)⟩

theorem project_shape {q : Input} (shape : Shape q) (rows : List Nat) : Shape (project q rows) := by
  have sub := blocks_sublist q rows
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro B used
    exact shape.bounded.width B (sub.subset used)
  · exact shape.bounded.partition.sublist sub.flatten
  · intro e used
    exact (edge_exact.mp used).2
  · intro v
    obtain ⟨ns,size,covers⟩ := shape.bounded.degree v
    refine ⟨ns,size,fun w adjacent => ?_⟩
    rcases adjacent with left | right
    · exact covers w (Or.inl (edge_exact.mp left).1)
    · exact covers w (Or.inr (edge_exact.mp right).1)
  · intro v
    constructor
    · intro live
      obtain ⟨c,tag⟩ := (shape.labels_exact v).mp (sub.flatten.subset live)
      exact ⟨c,original_tag.mpr ⟨tag,live⟩⟩
    · rintro ⟨c,tag⟩
      exact (original_tag.mp tag).2
  · intro v c d a b
    exact shape.labels_unique (original_tag.mp a).1 (original_tag.mp b).1
  · intro v w c d a b edge
    have av := original_tag.mp a
    have bw := original_tag.mp b
    exact shape.within_class av.1 bw.1 ((adjacency_exact av.2 bw.2).mp edge)
  · intro c v w x y a b
    exact shape.one_exception (exception_lifts a) (exception_lifts b)

theorem project_separated {q : Input} (separated : SeparateRows.Separated q) (rows : List Nat) :
    SeparateRows.Separated (project q rows) := by
  rintro v w same ⟨c,x,a⟩ ⟨d,y,b⟩
  exact separated same ⟨c,x,exception_lifts a⟩ ⟨d,y,exception_lifts b⟩

private theorem indexed_exact {q : Input} {rows : List Nat} {p : List Vertex × Nat} :
    p ∈ indexed q rows ↔ q.1.1[p.2]? = some p.1 ∧ p.2 ∈ rows := by
  simp only [indexed,List.mem_filter,List.contains_iff_mem,List.mem_zipIdx_iff_getElem?]

private theorem indexed_bound {q : Input} {rows : List Nat} {p : List Vertex × Nat}
    (hp : p ∈ indexed q rows) : p.2 < q.1.1.length :=
  (List.getElem?_eq_some_iff.mp (indexed_exact.mp hp).1).choose

def index (q : Input) (rows : List Nat) (i : At (project q rows)) : At q :=
  let p := (indexed q rows)[i.val]'(by simpa [project,blocks] using i.isLt)
  ⟨p.2,indexed_bound (List.getElem_mem _)⟩

theorem index_injective (q : Input) (rows : List Nat) : Function.Injective (index q rows) := by
  have unique : ((indexed q rows).map Prod.snd).Nodup := by
    have full : (q.1.1.zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range' _
    exact full.sublist ((List.filter_sublist (p := fun p => rows.contains p.2) (l := q.1.1.zipIdx)).map _)
  intro i j equal
  have hi : i.val < ((indexed q rows).map Prod.snd).length := by simpa [project,blocks] using i.isLt
  have hj : j.val < ((indexed q rows).map Prod.snd).length := by simpa [project,blocks] using j.isLt
  have codes : ((indexed q rows).map Prod.snd)[i.val]'hi = ((indexed q rows).map Prod.snd)[j.val]'hj := by
    rw [List.getElem_map,List.getElem_map]
    exact congrArg (fun a : At q => a.val) equal
  exact Fin.ext (unique.getElem_inj_iff.mp codes)

theorem index_range {q : Input} {rows : List Nat} (i : At q) :
    i.val ∈ rows ↔ ∃ j, index q rows j = i := by
  constructor
  · intro included
    have used : (q.1.1[i.val],i.val) ∈ indexed q rows :=
      indexed_exact.mpr ⟨List.getElem?_eq_getElem i.isLt,included⟩
    obtain ⟨n,hn,value⟩ := List.mem_iff_getElem.mp used
    let j : At (project q rows) := ⟨n,by simpa [project,blocks] using hn⟩
    exact ⟨j,Fin.ext (congrArg Prod.snd value)⟩
  · rintro ⟨j,rfl⟩
    exact (indexed_exact.mp (List.getElem_mem (l := indexed q rows) (n := j.val)
      (by simpa [project,blocks] using j.isLt))).2

theorem project_all {q : Input} (shape : Shape q) {rows : List Nat}
    (all : ∀ i : At q, i.val ∈ rows) : project q rows = q := by
  have live : indexed q rows = q.1.1.zipIdx := List.filter_eq_self.mpr (by
    intro p seen
    have h : p.2 < q.1.1.length := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp seen)).choose
    exact List.contains_iff_mem.mpr (all ⟨p.2,h⟩))
  have whole : blocks q rows = q.1.1 := by rw [blocks,live,List.zipIdx_map_fst]
  have edges : (q.1.2.filter (fun e => q.1.1.flatten.contains e.1 && q.1.1.flatten.contains e.2)) = q.1.2 := by
    apply List.filter_eq_self.mpr
    intro e seen
    obtain ⟨a,b⟩ := shape.bounded.endpoints e seen
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr a,List.contains_iff_mem.mpr b⟩
  have tags : (q.2.filter (fun c => q.1.1.flatten.contains c.1)) = q.2 := by
    apply List.filter_eq_self.mpr
    intro c seen
    exact List.contains_iff_mem.mpr ((shape.labels_exact c.1).mpr ⟨c.2,seen⟩)
  unfold project
  dsimp only
  rw [whole,edges,tags]

theorem index_row {q : Input} {rows : List Nat} (j : At (project q rows)) :
    (project q rows).1.1[j.val] = q.1.1[(index q rows j).val] := by
  have h : j.val < (indexed q rows).length := by simpa [project,blocks] using j.isLt
  let entry := (indexed q rows)[j.val]
  have row := (indexed_exact.mp (List.getElem_mem h)).1
  change q.1.1[entry.2]? = some entry.1 at row
  have inMap : j.val < ((indexed q rows).map Prod.fst).length := by simpa using h
  have left : (project q rows).1.1[j.val] = entry.1 := by
    change ((indexed q rows).map Prod.fst)[j.val]'inMap = _
    exact List.getElem_map _
  exact left.trans ((List.getElem?_eq_some_iff.mp row).choose_spec).symm

theorem index_option {q : Input} (shape : Shape q) {rows : List Nat} (j : At (project q rows))
    (x : OptionLabel) : (system (project q rows) (project_shape shape rows)).offers j x ↔
      (system q shape).offers (index q rows j) x := by
  let B := (project q rows).1.1[j.val]
  have Bmem : B ∈ (blocks q rows) := List.getElem_mem j.isLt
  have keep (h : x.1 ∈ B) : x.1 ∈ (blocks q rows).flatten := List.mem_flatten.mpr ⟨B,Bmem,h⟩
  have row : B = q.1.1[(index q rows j).val] := index_row j
  change (x.1 ∈ B ∧ HasColor (project q rows) x.1 x.2 ∧ ¬ Adjacent (project q rows).1.2 x.1 x.1) ↔
    (x.1 ∈ q.1.1[(index q rows j).val] ∧ HasColor q x.1 x.2 ∧ ¬ Adjacent q.1.2 x.1 x.1)
  rw [← row]
  constructor
  · rintro ⟨used,tag,unblocked⟩
    exact ⟨used,(original_tag.mp tag).1,fun e => unblocked ((adjacency_exact (keep used) (keep used)).mpr e)⟩
  · rintro ⟨used,tag,unblocked⟩
    exact ⟨used,original_tag.mpr ⟨tag,keep used⟩,fun e => unblocked ((adjacency_exact (keep used) (keep used)).mp e)⟩

private theorem colors_iff {q : Input} (shape : Shape q) (i : At q) (c : Color) :
    c ∈ colors q i ↔ ∃ x : OptionLabel, (system q shape).offers i x ∧ x.2 = c := by
  simp only [colors,List.mem_toFinset,List.mem_map,menu_exact shape]

theorem index_colors {q : Input} (shape : Shape q) {rows : List Nat} (j : At (project q rows)) :
    colors (project q rows) j = colors q (index q rows j) := by
  ext c
  exact (colors_iff (project_shape shape rows) j c).trans ((exists_congr fun x =>
    and_congr_left' (index_option shape j x)).trans (colors_iff shape (index q rows j) c).symm)

theorem gap_project {q : Input} (shape : Shape q) (rows : List Nat) (s : Finset (At (project q rows))) :
    gap (colors (project q rows)) s = gap (colors q) (s.image (index q rows)) := by
  have same : neighbors (colors (project q rows)) s = neighbors (colors q) (s.image (index q rows)) := by
    unfold neighbors
    rw [Finset.image_biUnion]
    exact congrArg (s.biUnion ·) (funext (index_colors shape))
  rw [gap,gap,same,Finset.card_image_of_injective _ (index_injective q rows)]

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Induced
