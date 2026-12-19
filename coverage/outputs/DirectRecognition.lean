
import DirectShapeCoverage

namespace CanonicalResidual.Coverage.DirectRecognition

open ConflictTransversal ConflictTransversal.ClassRelaxation DirectShape

def adjacentB (g : Instance Vertex) (v w : Vertex) : Bool :=
  g.2.contains (v,w) || g.2.contains (w,v)

theorem adjacentB_exact {g : Instance Vertex} {v w : Vertex} :
    adjacentB g v w = true ↔ Adjacent g.2 v w := by
  simp [adjacentB,Adjacent]

def near (g : Instance Vertex) (v : Vertex) : List Vertex :=
  g.1.flatten.filter (adjacentB g v)

def close (g : Instance Vertex) (s : List Vertex) : List Vertex :=
  (s ++ s.flatMap (near g)).dedup

def radius2 (g : Instance Vertex) (v : Vertex) : List Vertex :=
  close g (close g [v])

def radius3 (g : Instance Vertex) (v : Vertex) : List Vertex :=
  close g (radius2 g v)

theorem mem_close {g : Instance Vertex} {s : List Vertex} {w : Vertex} :
    w ∈ close g s ↔ w ∈ s ∨ ∃ v ∈ s, w ∈ g.1.flatten ∧ Adjacent g.2 v w := by
  simp only [close,List.mem_dedup,List.mem_append,List.mem_flatMap,near,List.mem_filter,adjacentB_exact]

private theorem close_sub (g : Instance Vertex) (s : List Vertex) : s ⊆ close g s :=
  fun _ hw => mem_close.mpr (Or.inl hw)

private theorem adjacent_live {g : Instance Vertex}
    (endpoints : ∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten)
    {v w : Vertex} (edge : Adjacent g.2 v w) :
    v ∈ g.1.flatten ∧ w ∈ g.1.flatten :=
  edge.elim (fun e => endpoints _ e) (fun e => (endpoints _ e).symm)

private def Closed (g : Instance Vertex) (s : List Vertex) : Prop :=
  ∀ v ∈ s, ∀ w, Adjacent g.2 v w → w ∈ s

private theorem close_of_closed {g : Instance Vertex} {s : List Vertex} (h : Closed g s) :
    close g s ⊆ s := by
  intro v hv
  rcases mem_close.mp hv with old | ⟨w,hw,_,edge⟩
  · exact old
  · exact h w hw v edge

private theorem close_closed_of_back {g : Instance Vertex} {s : List Vertex}
    (endpoints : ∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten)
    (back : close g s ⊆ s) : Closed g s :=
  fun v hv _w edge => back (mem_close.mpr (Or.inr ⟨v,hv,(adjacent_live endpoints edge).2,edge⟩))

private theorem lifted_closed {g : Instance Vertex} {s : List Vertex} (closed : Closed g s) :
    Closed g (close g s) :=
  fun v hv w edge => close_sub g s (closed v (close_of_closed closed hv) w edge)

private theorem strict_length {s t : List Vertex} (sane : s.Nodup) (good : t.Nodup)
    (inc : s ⊆ t) (larger : ¬ t ⊆ s) : s.length < t.length := by
  classical
  have st : s.toFinset ⊆ t.toFinset :=
    fun _ hv => List.mem_toFinset.mpr (inc (List.mem_toFinset.mp hv))
  have not : ¬ t.toFinset ⊆ s.toFinset := by
    intro ts
    exact larger (fun _ hv => List.mem_toFinset.mp (ts (List.mem_toFinset.mpr hv)))
  have h := Finset.card_lt_card (ssubset_of_subset_not_subset st not)
  simpa only [List.toFinset_card_of_nodup sane,List.toFinset_card_of_nodup good] using h

private theorem radius2_verified {g : Instance Vertex}
    (endpoints : ∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten)
    (v : Vertex) (cap : (radius3 g v).length ≤ 3) :
    Closed g (radius2 g v) := by
  by_cases first : close g [v] ⊆ [v]
  · exact lifted_closed (lifted_closed (close_closed_of_back endpoints first))
  by_cases second : radius2 g v ⊆ close g [v]
  · exact lifted_closed (close_closed_of_back endpoints second)
  by_cases third : radius3 g v ⊆ radius2 g v
  · exact close_closed_of_back endpoints third
  have a := strict_length (s := [v]) (t := close g [v]) (by simp)
    (List.nodup_dedup _) (close_sub g [v]) first
  have b := strict_length (s := close g [v]) (t := radius2 g v)
    (List.nodup_dedup _) (List.nodup_dedup _) (close_sub g _) second
  have c := strict_length (s := radius2 g v) (t := radius3 g v)
    (List.nodup_dedup _) (List.nodup_dedup _) (close_sub g _) third
  simp only [List.length_singleton] at a
  omega

private theorem radius3_small {g : Instance Vertex} (small : SmallComponents g) (v : Vertex) :
    (radius3 g v).length ≤ 3 := by
  obtain ⟨s,live,sz,closed⟩ := small v
  have seed : [v] ⊆ s := fun _ mem => List.mem_singleton.mp mem ▸ live
  have monotone {a : List Vertex} (sub : a ⊆ s) : close g a ⊆ s := by
    intro w hw
    rcases mem_close.mp hw with old | ⟨x,hx,_,edge⟩
    · exact sub old
    · exact closed x (sub hx) w edge
  exact ((List.nodup_dedup _).length_le_of_subset (monotone (monotone (monotone seed)))).trans sz

def hasEndpoints (g : Instance Vertex) : Bool :=
  g.2.all (fun e => g.1.flatten.contains e.1 && g.1.flatten.contains e.2)

def check (g : Instance Vertex) : Bool :=
  g.1.all (fun row => decide (row.length ≤ 3)) && decide g.1.flatten.Nodup && hasEndpoints g &&
  g.1.flatten.all (fun v => decide ((near g v).length ≤ 2) && decide ((radius3 g v).length ≤ 3))

theorem check_exact (g : Instance Vertex) :
    check g = true ↔ Bounded g ∧ SmallComponents g := by
  simp only [check,hasEndpoints,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨width,nd⟩,endpoints⟩,nearBounds⟩
    have aside (v : Vertex) (off : v ∉ g.1.flatten) (w : Vertex) : ¬ Adjacent g.2 v w :=
      fun h => off (adjacent_live endpoints h).1
    refine ⟨⟨width,nd,endpoints,?_⟩,?_⟩
    · intro v
      by_cases live : v ∈ g.1.flatten
      · exact ⟨near g v,(nearBounds v live).1,fun w e => List.mem_filter.mpr
          ⟨(adjacent_live endpoints e).2,adjacentB_exact.mpr e⟩⟩
      · exact ⟨[],by simp,fun w e => (aside v live w e).elim⟩
    · intro v
      by_cases live : v ∈ g.1.flatten
      · have cap := (nearBounds v live).2
        exact ⟨radius2 g v,close_sub g _ (close_sub g _ (by simp)),
          ((List.nodup_dedup _).length_le_of_subset (close_sub g _)).trans cap,
          radius2_verified endpoints v cap⟩
      · refine ⟨[v],by simp,by simp,?_⟩
        intro x hx w e
        have eq : x = v := List.mem_singleton.mp hx
        exact (aside v live w (eq ▸ e)).elim
  · rintro ⟨bound,small⟩
    refine ⟨⟨⟨bound.width,bound.partition⟩,bound.endpoints⟩,fun v _ => ⟨?_,radius3_small small v⟩⟩
    obtain ⟨ns,sz,hit⟩ := bound.degree v
    exact ((bound.partition.filter _).length_le_of_subset (fun _ w =>
      hit _ (adjacentB_exact.mp (List.mem_filter.mp w).2))).trans sz

private theorem close_reachable {g : Instance Vertex} {s : List Vertex} {v : Vertex}
    (paths : ∀ u ∈ s, Reach g v u) {w : Vertex} (hit : w ∈ close g s) : Reach g v w := by
  rcases mem_close.mp hit with old | ⟨u,hu,_,edge⟩
  · exact paths w old
  · exact (paths u hu).tail edge

theorem radius2_exact {g : Instance Vertex} (ok : check g = true) (v w : Vertex) :
    w ∈ radius2 g v ↔ Reach g v w := by
  constructor
  · exact close_reachable (fun _ h => close_reachable
      (fun x hx => (List.mem_singleton.mp hx).symm ▸ Relation.ReflTransGen.refl) h)
  · have bounds := (check_exact g).mp ok
    intro path
    have reach_closed : Closed g (radius2 g v) := by
      by_cases live : v ∈ g.1.flatten
      · exact radius2_verified bounds.1.endpoints v (radius3_small bounds.2 v)
      · exact lifted_closed (lifted_closed (by
          intro x hx y e
          obtain rfl := List.mem_singleton.mp hx
          exact (live (adjacent_live bounds.1.endpoints e).1).elim))
    induction path with
    | refl => exact close_sub g _ (close_sub g _ (by simp))
    | tail _ edge ih => exact reach_closed _ ih _ edge

def pickLabel (g : Instance Vertex) (v : Vertex) : Vertex :=
  (g.1.flatten.find? (radius2 g v).contains).getD v

def tagged (g : Instance Vertex) : Input :=
  (g,g.1.flatten.map (fun v => (v,Sum.inr (pickLabel g v))))

theorem tagged_exact {g : Instance Vertex} (ok : check g = true) :
    tagged g = DirectShape.labeled g := by
  classical
  unfold tagged DirectShape.labeled
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [pickLabel,componentKey]
  congr 3
  apply List.find?_congr
  intro w _
  exact Bool.eq_iff_iff.mpr (by rw [List.contains_iff_mem,radius2_exact ok,decide_eq_true_eq])

def recognize (g : Instance Vertex) : Option Input :=
  if check g then some (tagged g) else none

theorem recognized_shape {g : Instance Vertex} {q : Input} (hit : recognize g = some q) :
    q.1 = g ∧ Shape q := by
  by_cases ok : check g = true
  · have eq : tagged g = q := by simpa [recognize,ok] using hit
    have b := (check_exact g).mp ok
    exact ⟨eq ▸ rfl,eq ▸ (tagged_exact ok ▸ of_small_components b.1 b.2)⟩
  · simp [recognize,ok] at hit

theorem none_iff (g : Instance Vertex) :
    recognize g = none ↔ ¬ ∃ labels : Labels, Shape (g,labels) := by
  rw [DirectShape.shape_iff,← check_exact]
  cases h : check g <;> simp [recognize,h]

end CanonicalResidual.Coverage.DirectRecognition

#print axioms CanonicalResidual.Coverage.DirectRecognition.recognized_shape
#print axioms CanonicalResidual.Coverage.DirectRecognition.none_iff



