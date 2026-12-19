import ResidualProbeSharedSeedPairCoverAvoidingTriangleNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.TriangleFreeHard

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)
open FactoredRewrite.Partial.Closure

def home (v : Nat) : Nat := 5*v

def slot (i lane : Nat) : Nat := 5*i+lane

def path (i : Nat) (e : Nat × Nat) : Edges :=
  [(home e.1,slot i 1),(slot i 1,slot i 2),(slot i 2,slot i 3),
    (slot i 3,slot i 4),(slot i 4,home e.2)]

def graphFrom (i : Nat) (g : Edges) : Edges :=
  (g.zipIdx i).flatMap fun p => path p.2 p.1

theorem graphFrom_cons (i : Nat) (e : Nat × Nat) (g : Edges) :
    graphFrom i (e::g) = path i e ++ graphFrom (i+1) g := by
  simp [graphFrom,List.zipIdx_cons,List.flatMap_cons]

theorem graphFrom_length (i : Nat) (g : Edges) : (graphFrom i g).length = 5*g.length := by
  induction g generalizing i with
  | nil => rfl
  | cons e g ih =>
    rw [graphFrom_cons,List.length_append,ih]
    simp [path,Nat.mul_succ,Nat.add_comm]

def interior (i : Nat) : Finset Nat := {slot i 1,slot i 2,slot i 3,slot i 4}

private theorem slot_mem_interior (i lane : Nat) (lo : 1 ≤ lane) (hi : lane ≤ 4) :
    slot i lane ∈ interior i := by
  interval_cases lane <;> simp [interior]

private theorem home_not_interior (i x : Nat) : home x ∉ interior i := by
  simp only [interior,Finset.mem_insert,Finset.mem_singleton]
  unfold home slot
  omega

private theorem later_slot_not_interior {i j lane : Nat} (later : i < j) (lo : 1 ≤ lane) :
    slot j lane ∉ interior i := by
  simp only [interior,Finset.mem_insert,Finset.mem_singleton]
  unfold slot
  omega

private theorem tail_disjoint {i : Nat} {g : Edges} {e : Nat × Nat} (he : e ∈ graphFrom (i+1) g) :
    e.1 ∉ interior i ∧ e.2 ∉ interior i := by
  obtain ⟨p,hp,member⟩ := List.mem_flatMap.mp he
  have later : i < p.2 := List.le_snd_of_mem_zipIdx hp
  simp only [path,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    all_goals first | exact home_not_interior i p.1.1 | exact home_not_interior i p.1.2 | (apply later_slot_not_interior later; decide)

private theorem extend_path {g : Edges} {e : Nat × Nat} {i : Nat} {s t : Finset Nat}
    (hit : edgeCover (e::g) s) (holds : ∀ x ∈ s, home x ∈ t) :
    ∃ fill : Finset Nat, fill.card ≤ 2 ∧ edgeCover (path i e) (t ∪ fill) := by
  have edge := hit e (List.mem_cons_self ..)
  by_cases left : e.1 ∈ s
  · refine ⟨{slot i 2,slot i 4},?_,?_⟩
    · exact (Finset.card_insert_le ..).trans (by simp)
    · intro row hr
      simp only [path,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact .inl (Finset.mem_union_left _ (holds _ left))
      · exact .inr (Finset.mem_union_right _ (by simp))
      · exact .inl (Finset.mem_union_right _ (by simp))
      · exact .inr (Finset.mem_union_right _ (by simp))
      · exact .inl (Finset.mem_union_right _ (by simp))
  · have right := edge.resolve_left left
    refine ⟨{slot i 1,slot i 3},?_,?_⟩
    · exact (Finset.card_insert_le ..).trans (by simp)
    · intro row hr
      simp only [path,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact .inr (Finset.mem_union_right _ (by simp))
      · exact .inl (Finset.mem_union_right _ (by simp))
      · exact .inr (Finset.mem_union_right _ (by simp))
      · exact .inl (Finset.mem_union_right _ (by simp))
      · exact .inr (Finset.mem_union_left _ (holds _ right))

theorem extend {g : Edges} {s : Finset Nat} (hit : edgeCover g s) (i : Nat) :
    ∃ t : Finset Nat, edgeCover (graphFrom i g) t ∧
      (∀ x ∈ s, home x ∈ t) ∧ t.card ≤ s.card + 2*g.length := by
  induction g generalizing i with
  | nil =>
    refine ⟨s.image home,?_,fun x hx => Finset.mem_image_of_mem _ hx,?_⟩
    · simp [graphFrom,edgeCover]
    · simpa using (Finset.card_image_le (s := s) (f := home))
  | cons e g ih =>
    obtain ⟨t,covers,houses,cheap⟩ := ih (fun row mem => hit row (List.mem_cons_of_mem _ mem)) (i+1)
    obtain ⟨fill,two,filled⟩ := extend_path (i := i) hit houses
    refine ⟨t ∪ fill,?_,fun x hx => Finset.mem_union_left _ (houses x hx),?_⟩
    · rw [graphFrom_cons]
      intro row mem
      rcases List.mem_append.mp mem with first | later
      · exact filled row first
      · exact (covers row later).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · have bound := Finset.card_union_le t fill
      simp only [List.length_cons]
      omega

private theorem pair_cost {i a b : Nat} {s : Finset Nat}
    (aRange : 1 ≤ a ∧ a ≤ 4) (bRange : 1 ≤ b ∧ b ≤ 4) (apart : a ≠ b)
    (aPaid : slot i a ∈ s) (bPaid : slot i b ∈ s) :
    2 ≤ (s ∩ interior i).card := by
  have incl : ({slot i a,slot i b} : Finset Nat) ⊆ s ∩ interior i :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨aPaid,slot_mem_interior i a aRange.1 aRange.2⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨bPaid,slot_mem_interior i b bRange.1 bRange.2⟩)⟩
  have ne : slot i a ≠ slot i b := by unfold slot; omega
  simpa [Finset.card_insert_of_notMem,ne] using Finset.card_le_card incl

theorem two_paid {i : Nat} {e : Nat × Nat} {s : Finset Nat} (hit : edgeCover (path i e) s) :
    2 ≤ (s ∩ interior i).card := by
  have first : slot i 1 ∈ s ∨ slot i 2 ∈ s := hit (slot i 1,slot i 2) (by simp [path])
  have last : slot i 3 ∈ s ∨ slot i 4 ∈ s := hit (slot i 3,slot i 4) (by simp [path])
  rcases first with a | a <;> rcases last with b | b <;> exact pair_cost (by decide) (by decide) (by decide) a b

private theorem three_slot_cost {i j : Nat} {s : Finset Nat}
    (middle : j = 2 ∨ j = 3) (first : slot i 1 ∈ s) (mid : slot i j ∈ s) (last : slot i 4 ∈ s) :
    3 ≤ (s ∩ interior i).card := by
  have incl : ({slot i 1,slot i j,slot i 4} : Finset Nat) ⊆ s ∩ interior i := by
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨first,by simp [interior]⟩,?_⟩
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨mid,slot_mem_interior i j (by omega) (by omega)⟩,?_⟩
    exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨last,by simp [interior]⟩)
  have neq₁ : slot i 1 ≠ slot i j := by unfold slot; omega
  have neq₂ : slot i 1 ≠ slot i 4 := by unfold slot; omega
  have neq₃ : slot i j ≠ slot i 4 := by unfold slot; omega
  simpa [Finset.card_insert_of_notMem,neq₁,neq₂,neq₃] using Finset.card_le_card incl

theorem three_paid {i : Nat} {e : Nat × Nat} {s : Finset Nat} (hit : edgeCover (path i e) s)
    (noLeft : home e.1 ∉ s) (noRight : home e.2 ∉ s) :
    3 ≤ (s ∩ interior i).card := by
  have first := (hit (home e.1,slot i 1) (by simp [path])).resolve_left noLeft
  have last := (hit (slot i 4,home e.2) (by simp [path])).resolve_right noRight
  have mid : slot i 2 ∈ s ∨ slot i 3 ∈ s := hit (slot i 2,slot i 3) (by simp [path])
  exact mid.elim (fun hit => three_slot_cost (.inl rfl) first hit last)
    (fun hit => three_slot_cost (.inr rfl) first hit last)

theorem repair {g : Edges} {s : Finset Nat} {i : Nat} (hit : edgeCover (graphFrom i g) s) :
    ∃ t : Finset Nat, edgeCover g t ∧
      (∀ x, home x ∈ s → x ∈ t) ∧ t.card + 2*g.length ≤ s.card := by
  induction g generalizing s i with
  | nil =>
    refine ⟨s.image (fun n => n/5),by simp [edgeCover],?_,?_⟩
    · intro x hx
      refine Finset.mem_image.mpr ⟨home x,hx,?_⟩
      unfold home
      omega
    · simpa using (Finset.card_image_le (s := s) (f := fun n => n/5))
  | cons e g ih =>
    rw [graphFrom_cons] at hit
    have pathHit : edgeCover (path i e) s := fun row mem => hit row (List.mem_append_left _ mem)
    let rest := s \ interior i
    have tailHit : edgeCover (graphFrom (i+1) g) rest := by
      intro row mem
      obtain ⟨first,last⟩ := tail_disjoint mem
      exact (hit row (List.mem_append_right _ mem)).imp
        (fun paid => Finset.mem_sdiff.mpr ⟨paid,first⟩)
        (fun paid => Finset.mem_sdiff.mpr ⟨paid,last⟩)
    obtain ⟨t,covers,keep,charge⟩ := ih tailHit
    have keepHome (x : Nat) (hx : home x ∈ s) : x ∈ t :=
      keep x (Finset.mem_sdiff.mpr ⟨hx,home_not_interior i x⟩)
    have split : rest.card + (s ∩ interior i).card = s.card := Finset.card_sdiff_add_card_inter ..
    by_cases original : e.1 ∈ t ∨ e.2 ∈ t
    · have paid := two_paid pathHit
      refine ⟨t,?_,keepHome,?_⟩
      · intro row mem
        exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ original) (covers row)
      · simp only [List.length_cons]
        omega
    · have paid := three_paid pathHit (fun left => original (.inl (keepHome e.1 left)))
        (fun right => original (.inr (keepHome e.2 right)))
      refine ⟨insert e.1 t,?_,fun x hx => Finset.mem_insert_of_mem (keepHome x hx),?_⟩
      · intro row mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact .inl (Finset.mem_insert_self ..)
        · exact (covers row later).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
      · have plusOne := Finset.card_insert_le e.1 t
        simp only [List.length_cons]
        omega

theorem graph_exact (i : Nat) (q : FixedPadding.Query) :
    DoubleCover.Tie.FixedPoint.within (graphFrom i q.1,q.2+2*q.1.length) ↔ DoubleCover.Tie.FixedPoint.within q := by
  constructor
  · rintro ⟨s,covers,bound⟩
    obtain ⟨t,hit,_,cost⟩ := repair covers
    exact ⟨t,hit,by dsimp at bound; omega⟩
  · rintro ⟨s,covers,bound⟩
    obtain ⟨t,hit,_,cost⟩ := extend covers i
    exact ⟨t,hit,by dsimp; omega⟩

private def color (x : Nat) : Fin 5 := ⟨x%5,Nat.mod_lt _ (by decide)⟩

private theorem color_home (v : Nat) : color (home v) = 0 := by
  apply Fin.ext
  change (5*v)%5 = 0
  omega

private theorem color_slot (i : Nat) (j : Fin 5) : color (slot i j.val) = j := by
  apply Fin.ext
  change (5*i+j.val)%5 = j.val
  have := j.isLt
  omega

private def cyclic (a b : Fin 5) : Prop := a+1 = b ∨ b+1 = a

private theorem cycle_has_no_triangle :
    ∀ a b c : Fin 5, cyclic a b → cyclic a c → cyclic b c → False := by
  unfold cyclic
  decide +kernel

private theorem path_cyclic {i : Nat} {p e : Nat × Nat} (mem : e ∈ path i p) :
    cyclic (color e.1) (color e.2) := by
  simp only [path,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · change cyclic (color (home p.1)) (color (slot i (1 : Fin 5).val))
    rw [color_home,color_slot]
    exact .inl rfl
  · change cyclic (color (slot i (1 : Fin 5).val)) (color (slot i (2 : Fin 5).val))
    rw [color_slot,color_slot]
    exact .inl rfl
  · change cyclic (color (slot i (2 : Fin 5).val)) (color (slot i (3 : Fin 5).val))
    rw [color_slot,color_slot]
    exact .inl rfl
  · change cyclic (color (slot i (3 : Fin 5).val)) (color (slot i (4 : Fin 5).val))
    rw [color_slot,color_slot]
    exact .inl rfl
  · change cyclic (color (slot i (4 : Fin 5).val)) (color (home p.2))
    rw [color_slot,color_home]
    exact .inl rfl

private theorem graph_cyclic {i a b : Nat} {g : Edges} (link : Adjoins (graphFrom i g) a b) :
    cyclic (color a) (color b) := by
  have ordered {u v : Nat} (mem : (u,v) ∈ graphFrom i g) : cyclic (color u) (color v) := by
    obtain ⟨_,_,inside⟩ := List.mem_flatMap.mp mem
    exact path_cyclic inside
  exact link.elim ordered (fun backward => (ordered backward).symm)

theorem no_triangles (i : Nat) (g : Edges) : AvoidingTriangle.triangles (graphFrom i g) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨a,b,c⟩ mem
  obtain ⟨_,_,_,_,_,ab,ac,bc⟩ := AvoidingTriangle.mem_triangles.mp mem
  exact cycle_has_no_triangle _ _ _ (graph_cyclic ab) (graph_cyclic ac) (graph_cyclic bc)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.TriangleFreeHard
