import ResidualChoiceHallInduced

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Induced

open ConflictTransversal ConflictTransversal.ClassRelaxation
open HallCore Finset

private theorem realized_color {q : Input} (shape : Shape q) (i : At q) {c : Color}
    (used : c ∈ colors q i) : ∃ x : OptionLabel, (system q shape).offers i x ∧ x.2 = c := by
  simpa only [colors,List.mem_toFinset,List.mem_map,menu_exact shape] using used

private theorem conflict_iff {q : Input} (shape : Shape q) {rows : List Nat}
    {i j : At (project q rows)} {x y : OptionLabel}
    (a : (system (project q rows) (project_shape shape rows)).offers i x)
    (b : (system (project q rows) (project_shape shape rows)).offers j y) :
    (system (project q rows) (project_shape shape rows)).conflict x y ↔ (system q shape).conflict x y := by
  have first : x.1 ∈ (blocks q rows).flatten := List.mem_flatten.mpr
    ⟨(project q rows).1.1[i.val],List.getElem_mem i.isLt,a.1⟩
  have second : y.1 ∈ (blocks q rows).flatten := List.mem_flatten.mpr
    ⟨(project q rows).1.1[j.val],List.getElem_mem j.isLt,b.1⟩
  have oldX := (index_option shape i x).mp a
  have oldY := (index_option shape j y).mp b
  change (_ ∧ _ ∧ Adjacent (project q rows).1.2 x.1 y.1) ↔ (_ ∧ _ ∧ Adjacent q.1.2 x.1 y.1)
  exact ⟨fun h => ⟨oldX.2.1,oldY.2.1,(adjacency_exact first second).mp h.2.2⟩,
    fun h => ⟨a.2.1,b.2.1,(adjacency_exact first second).mpr h.2.2⟩⟩

theorem project_exact {q : Input} (shape : Shape q) {rows : List Nat} {s : Finset (At q)} {d : Int}
    (sites : ∀ i : At q, i.val ∈ rows ↔ i ∈ s) (upper : ∀ u, gap (colors q) u ≤ d)
    (maximal : gap (colors q) s = d) : HasTransversal (project q rows).1 ↔ HasTransversal q.1 := by
  classical
  let p := system q shape
  let restricted := project_shape shape rows
  let p' := system (project q rows) restricted
  rw [← valid_iff_transversal restricted,← valid_iff_transversal shape]
  constructor
  · rintro ⟨w,model⟩
    have back (i : {i : At q // i ∈ s}) : ∃ j, index q rows j = i.val :=
      (index_range i.val).mp ((sites i.val).mpr i.property)
    let insideIndex (i : {i : At q // i ∈ s}) := Classical.choose (back i)
    have indexAt (i : {i : At q // i ∈ s}) : index q rows (insideIndex i) = i.val := Classical.choose_spec (back i)
    obtain ⟨reserve,inj,free⟩ := outside_matching upper maximal
    have offered (i : {i : At q // i ∉ s}) := realized_color shape i.val (mem_sdiff.mp (free i)).1
    let exterior (i : {i : At q // i ∉ s}) := Classical.choose (offered i)
    have extSpec (i : {i : At q // i ∉ s}) := Classical.choose_spec (offered i)
    have extColor (i : {i : At q // i ∉ s}) : (exterior i).2 = reserve i := (extSpec i).2
    let pick (i : At q) : OptionLabel := if h : i ∈ s then w (insideIndex ⟨i,h⟩) else exterior ⟨i,h⟩
    have coreColor (i : {i : At q // i ∈ s}) : (w (insideIndex i)).2 ∈ neighbors (colors q) s := by
      have used := (index_option shape (insideIndex i) (w (insideIndex i))).mp (model.1 (insideIndex i))
      rw [indexAt i] at used
      exact mem_biUnion.mpr ⟨i.val,i.property,offered_color shape _ used⟩
    refine ⟨pick,fun i => ?_,fun i j neq bad => ?_⟩
    · by_cases h : i ∈ s
      · have ok := (index_option shape _ _).mp (model.1 (insideIndex ⟨i,h⟩))
        have atRow : index q rows (insideIndex ⟨i,h⟩) = i := indexAt ⟨i,h⟩
        rw [atRow] at ok
        simpa only [pick,dite_eq_left h] using ok
      · simpa [pick,h] using (extSpec ⟨i,h⟩).1
    · have same := p.withinColor bad
      change (pick i).2 = (pick j).2 at same
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · have badOld : p.conflict (w (insideIndex ⟨i,hi⟩)) (w (insideIndex ⟨j,hj⟩)) := by
          simpa [pick,hi,hj] using bad
        have diff : insideIndex ⟨i,hi⟩ ≠ insideIndex ⟨j,hj⟩ := fun eq => neq
          ((indexAt ⟨i,hi⟩).symm.trans ((congrArg (index q rows) eq).trans (indexAt ⟨j,hj⟩)))
        exact model.2 _ _ diff ((conflict_iff shape (model.1 _) (model.1 _)).mpr badOld)
      · simp only [pick,dite_eq_left hi,dite_eq_right hj,extColor] at same
        exact (mem_sdiff.mp (free ⟨j,hj⟩)).2 (same ▸ coreColor ⟨i,hi⟩)
      · simp only [pick,dite_eq_right hi,dite_eq_left hj,extColor] at same
        exact (mem_sdiff.mp (free ⟨i,hi⟩)).2 (same.symm ▸ coreColor ⟨j,hj⟩)
      · simp only [pick,dite_eq_right hi,dite_eq_right hj,extColor] at same
        exact neq (congrArg Subtype.val (inj same))
  · rintro ⟨w,model⟩
    have fit (i : At (project q rows)) : p'.offers i (w (index q rows i)) :=
      (index_option shape i _).mpr (model.1 _)
    exact ⟨w ∘ index q rows,fit,fun i j neq bad =>
      model.2 _ _ (fun eq => neq (index_injective q rows eq)) ((conflict_iff shape (fit i) (fit j)).mp bad)⟩

theorem project_gap_max {q : Input} (shape : Shape q) {rows : List Nat} {s : Finset (At q)} {d : Int}
    (sites : ∀ i : At q, i.val ∈ rows ↔ i ∈ s) (upper : ∀ u, gap (colors q) u ≤ d)
    (maximal : gap (colors q) s = d) (least : ∀ u, gap (colors q) u = d → s ⊆ u) :
    gap (colors (project q rows)) univ = d ∧ (∀ u, gap (colors (project q rows)) u ≤ d) ∧
      ∀ u, gap (colors (project q rows)) u = d → u = univ := by
  have image : (univ : Finset (At (project q rows))).image (index q rows) = s := by
    ext i
    simp only [mem_image,mem_univ,true_and,← index_range,sites]
  refine ⟨?_,fun u => (gap_project shape rows u).symm ▸ upper _,fun u hu => ?_⟩
  · rw [gap_project shape rows,image,maximal]
  · have maxImage : gap (colors q) (u.image (index q rows)) = d := (gap_project shape rows u).symm.trans hu
    apply eq_univ_of_forall
    intro j
    have good := least _ maxImage (show index q rows j ∈ s from image ▸ mem_image_of_mem _ (mem_univ j))
    obtain ⟨i,hi,eq⟩ := mem_image.mp good
    exact index_injective q rows eq ▸ hi

def trim (q : Input) : Input := project q (fullCore q)

def CoreOnly (q : Input) : Prop := ∀ i : At q, i.val ∈ fullCore q

private theorem support {q : Input} (shape : Shape q) :
    ∃ d : Nat, ∃ s : Finset (At q), (∀ u, gap (colors q) u ≤ (d : Int)) ∧ gap (colors q) s = (d : Int) ∧
      (∀ u, gap (colors q) u = (d : Int) → s ⊆ u) ∧ ∀ i : At q, i.val ∈ fullCore q ↔ i ∈ s := by
  obtain ⟨m,largest⟩ := exists_maximum shape
  have maximum := ordinary_gap shape m largest
  obtain ⟨s,hit,least⟩ := exists_least maximum
  exact ⟨_,s,maximum.1,hit,least,fun i => by
    rw [fullCore_eq shape m largest]
    exact core_exact maximum.1 hit least i⟩

theorem trim_exact {q : Input} (shape : Shape q) : HasTransversal (trim q).1 ↔ HasTransversal q.1 := by
  obtain ⟨d,s,upper,hit,_,sites⟩ := support shape
  exact project_exact shape sites upper hit

theorem trim_shape {q : Input} (shape : Shape q) : Shape (trim q) := project_shape shape _

theorem trim_keeps_deficit {q : Input} (shape : Shape q)
    (m : Matching (system q shape)) (largest : ∀ a : Matching (system q shape), a.colors.card ≤ m.colors.card)
    (m' : Matching (system (trim q) (trim_shape shape)))
    (largest' : ∀ a : Matching (system (trim q) (trim_shape shape)), a.colors.card ≤ m'.colors.card) :
    (trim q).1.1.length - m'.colors.card = q.1.1.length - m.colors.card := by
  have old := ordinary_gap shape m largest
  obtain ⟨s,hit,least⟩ := exists_least old
  have fit (i : At q) : i.val ∈ fullCore q ↔ i ∈ s := by
    rw [fullCore_eq shape m largest]
    exact core_exact old.1 hit least i
  obtain ⟨full,upper,_⟩ := project_gap_max shape fit old.1 hit least
  have new := ordinary_gap (trim_shape shape) m' largest'
  obtain ⟨u,attained⟩ := new.2
  have left := upper u
  have right := new.1 univ
  change gap (colors (trim q)) u ≤ ((q.1.1.length - m.colors.card : Nat) : Int) at left
  change gap (colors (trim q)) univ = ((q.1.1.length - m.colors.card : Nat) : Int) at full
  rw [attained] at left
  rw [full] at right
  exact_mod_cast le_antisymm left right

theorem trim_core {q : Input} (shape : Shape q) : CoreOnly (trim q) := by
  obtain ⟨d,s,upper,hit,least,sites⟩ := support shape
  obtain ⟨top,bounded,unique⟩ := project_gap_max shape sites upper hit least
  obtain ⟨m,largest⟩ := exists_maximum (trim_shape shape)
  let d' := (trim q).1.1.length - m.colors.card
  have maximum := ordinary_gap (trim_shape shape) m largest
  have eq : (d' : Int) = d := by
    obtain ⟨rows,hit'⟩ := maximum.2
    have left := bounded rows
    have right := maximum.1 univ
    change gap (colors (trim q)) rows = (d' : Int) at hit'
    change gap (colors (trim q)) univ ≤ (d' : Int) at right
    exact le_antisymm (hit' ▸ left) (top ▸ right)
  intro i
  rw [fullCore_eq (trim_shape shape) m largest]
  have full : gap (colors (trim q)) univ = (d' : Int) := top.trans eq.symm
  have minimal : ∀ u, gap (colors (trim q)) u = (d' : Int) → univ ⊆ u := fun u h => by
    rw [unique u (h.trans eq)]
    intro j hj
    exact hj
  exact (core_exact maximum.1 full minimal i).mpr (mem_univ i)

theorem trim_idempotent {q : Input} (shape : Shape q) : trim (trim q) = trim q :=
  project_all (trim_shape shape) (trim_core shape)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Induced
