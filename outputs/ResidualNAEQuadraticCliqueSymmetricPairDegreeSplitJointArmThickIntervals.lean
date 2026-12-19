import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFieldBound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

abbrev FieldInterval := Int×Int

def intervalContains (p : FieldInterval) (x : Int) : Prop := p.1 ≤ x ∧ x ≤ p.2

def intervalUnion (ps : List FieldInterval) (x : Int) : Prop := ∃ p∈ps, intervalContains p x

def intervalHull (p q : FieldInterval) : FieldInterval := (min p.1 q.1,max p.2 q.2)

def insertFieldInterval (p : FieldInterval) : List FieldInterval → List FieldInterval
  | [] => [p]
  | q::qs =>
    if p.2<q.1 then p::q::qs
    else if q.2<p.1 then q::insertFieldInterval p qs
    else insertFieldInterval (intervalHull p q) qs

def intervalListValid (D : Nat) (ps : List FieldInterval) : Prop :=
  (∀ p∈ps,p.1+(D:Int)≤p.2) ∧ ps.Pairwise (fun p q => p.2<q.1)

theorem interval_hull_contains (p q : FieldInterval) (hp : ¬p.2<q.1) (hq : ¬q.2<p.1) (x : Int) :
    intervalContains (intervalHull p q) x ↔ intervalContains p x ∨ intervalContains q x := by
  unfold intervalContains intervalHull
  simp only [min_le_iff,le_max_iff]
  omega

theorem interval_insert_union (p : FieldInterval) (ps : List FieldInterval) (x : Int) :
    intervalUnion (insertFieldInterval p ps) x ↔ intervalContains p x ∨ intervalUnion ps x := by
  induction ps generalizing p with
  | nil => simp [insertFieldInterval,intervalUnion]
  | cons q qs ih =>
    unfold insertFieldInterval
    by_cases left : p.2<q.1
    · simp [left,intervalUnion,List.mem_cons,or_and_right,exists_or]
    · rw [ite_eq_right left]
      by_cases right : q.2<p.1
      · rw [ite_eq_left right]
        have one (a : FieldInterval) (as : List FieldInterval) :
            intervalUnion (a::as) x ↔ intervalContains a x ∨ intervalUnion as x := by
          simp [intervalUnion,List.mem_cons,or_and_right,exists_or]
        rw [one,one,ih]
        tauto
      · rw [ite_eq_right right,ih,interval_hull_contains p q left right]
        simp [intervalUnion,List.mem_cons,or_and_right,exists_or,or_assoc]

theorem interval_insert_anchor (p : FieldInterval) (ps : List FieldInterval) {a : FieldInterval}
    (ha : a∈insertFieldInterval p ps) : a.1=p.1 ∨ ∃ q∈ps,a.1=q.1 := by
  induction ps generalizing p with
  | nil => have eq : a=p := by simpa [insertFieldInterval] using ha
           exact Or.inl (congrArg Prod.fst eq)
  | cons q qs ih =>
    unfold insertFieldInterval at ha
    by_cases left : p.2<q.1
    · rw [ite_eq_left left] at ha
      rcases List.mem_cons.mp ha with rfl | tail
      · exact Or.inl rfl
      · exact Or.inr ⟨a,tail,rfl⟩
    · rw [ite_eq_right left] at ha
      by_cases right : q.2<p.1
      · rw [ite_eq_left right] at ha
        rcases List.mem_cons.mp ha with rfl | tail
        · exact Or.inr ⟨a,List.mem_cons_self,rfl⟩
        · rcases ih p tail with h | ⟨b,hb,eq⟩
          · exact Or.inl h
          · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,eq⟩
      · rw [ite_eq_right right] at ha
        rcases ih (intervalHull p q) ha with h | ⟨b,hb,eq⟩
        · change a.1=min p.1 q.1 at h
          by_cases order : p.1≤q.1
          · exact Or.inl (h.trans (min_eq_left order))
          · exact Or.inr ⟨q,List.mem_cons_self,h.trans (min_eq_right (by omega))⟩
        · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,eq⟩

theorem interval_insert_valid (D : Nat) (p : FieldInterval) (ps : List FieldInterval)
    (wide : p.1+(D:Int)≤p.2) (valid : intervalListValid D ps) :
    intervalListValid D (insertFieldInterval p ps) := by
  induction ps generalizing p with
  | nil => simp [insertFieldInterval,intervalListValid,wide]
  | cons q qs ih =>
    obtain ⟨widths,ordered⟩ := valid
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp ordered
    have wq := widths q List.mem_cons_self
    have vt : intervalListValid D qs := ⟨fun a ha => widths a (List.mem_cons_of_mem _ ha),rest⟩
    unfold insertFieldInterval
    by_cases left : p.2<q.1
    · rw [ite_eq_left left]
      refine ⟨?_,List.pairwise_cons.mpr ⟨?_,ordered⟩⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · exact wide
        · exact widths a tail
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · exact left
        · have h := head a tail
          omega
    · rw [ite_eq_right left]
      by_cases right : q.2<p.1
      · rw [ite_eq_left right]
        obtain ⟨tailW,tailO⟩ := ih p wide vt
        refine ⟨?_,List.pairwise_cons.mpr ⟨?_,tailO⟩⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | tail
          · exact wq
          · exact tailW a tail
        · intro a ha
          rcases interval_insert_anchor p qs ha with eq | ⟨b,hb,eq⟩
          · omega
          · rw [eq]
            exact head b hb
      · rw [ite_eq_right right]
        apply ih (intervalHull p q) _ vt
        change min p.1 q.1+(D:Int)≤max p.2 q.2
        have lo := min_le_left p.1 q.1
        have hi := le_max_left p.2 q.2
        omega

def normalizeFieldIntervals : List FieldInterval → List FieldInterval
  | [] => []
  | p::ps => insertFieldInterval p (normalizeFieldIntervals ps)

theorem interval_normalize_union (ps : List FieldInterval) (x : Int) :
    intervalUnion (normalizeFieldIntervals ps) x ↔ intervalUnion ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [normalizeFieldIntervals,interval_insert_union,ih]
    simp [intervalUnion,List.mem_cons,or_and_right,exists_or]

theorem interval_normalize_valid (D : Nat) (ps : List FieldInterval)
    (widths : ∀ p∈ps,p.1+(D:Int)≤p.2) : intervalListValid D (normalizeFieldIntervals ps) := by
  induction ps with
  | nil => simp [normalizeFieldIntervals,intervalListValid]
  | cons p ps ih =>
    exact interval_insert_valid D p _ (widths p List.mem_cons_self)
      (ih (fun q hq => widths q (List.mem_cons_of_mem _ hq)))

theorem interval_normalize_anchor (ps : List FieldInterval) {a : FieldInterval}
    (ha : a∈normalizeFieldIntervals ps) : ∃ p∈ps,a.1=p.1 := by
  induction ps generalizing a with
  | nil => simp [normalizeFieldIntervals] at ha
  | cons p ps ih =>
    rcases interval_insert_anchor p (normalizeFieldIntervals ps) ha with eq | ⟨q,hq,eq⟩
    · exact ⟨p,List.mem_cons_self,eq⟩
    · obtain ⟨b,hb,read⟩ := ih hq
      exact ⟨b,List.mem_cons_of_mem _ hb,eq.trans read⟩

def shiftFieldIntervals (w : Int) (ps : List FieldInterval) : List FieldInterval :=
  ps.map fun p => (p.1+w,p.2+w)

theorem interval_shift_union (w : Int) (ps : List FieldInterval) (x : Int) :
    intervalUnion (shiftFieldIntervals w ps) x ↔ intervalUnion ps (x-w) := by
  unfold intervalUnion shiftFieldIntervals
  constructor
  · rintro ⟨p,hp,read⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨q,hq,by unfold intervalContains at *; omega⟩
  · rintro ⟨p,hp,read⟩
    exact ⟨(p.1+w,p.2+w),List.mem_map_of_mem hp,by unfold intervalContains at *; omega⟩

def thickExtend (w : Int) (ps : List FieldInterval) : List FieldInterval :=
  normalizeFieldIntervals (ps++shiftFieldIntervals w ps++shiftFieldIntervals (-w) ps)

def thickReach (D : Nat) : List Int → List FieldInterval
  | [] => [(0,(D:Int))]
  | w::ws => thickExtend w (thickReach D ws)

theorem thick_reach_valid (D : Nat) (ws : List Int) : intervalListValid D (thickReach D ws) := by
  induction ws with
  | nil => simp [thickReach,intervalListValid]
  | cons w ws ih =>
    apply interval_normalize_valid
    intro p hp
    simp only [List.mem_append,shiftFieldIntervals,List.mem_map] at hp
    rcases hp with (mem | ⟨q,hq,rfl⟩) | ⟨q,hq,rfl⟩
    · exact ih.1 p mem
    · have h := ih.1 q hq
      omega
    · have h := ih.1 q hq
      omega

theorem thick_reach_anchor (D : Nat) (ws : List Int) {a : FieldInterval} (ha : a∈thickReach D ws) :
    a.1∈fieldValues ws := by
  induction ws generalizing a with
  | nil => have eq : a=(0,(D:Int)) := by simpa [thickReach] using ha
           simp [eq,fieldValues]
  | cons w ws ih =>
    obtain ⟨p,hp,eq⟩ := interval_normalize_anchor _ ha
    apply (extend_values_mem w (fieldValues ws) _).mpr
    rw [eq]
    simp only [List.mem_append,shiftFieldIntervals,List.mem_map] at hp
    rcases hp with (mem | ⟨q,hq,rfl⟩) | ⟨q,hq,rfl⟩
    · exact ⟨p.1,ih mem,Or.inl rfl⟩
    · exact ⟨q.1,ih hq,Or.inr (Or.inl rfl)⟩
    · exact ⟨q.1,ih hq,Or.inr (Or.inr (by simp [sub_eq_add_neg]))⟩

theorem interval_union_append (ps qs : List FieldInterval) (x : Int) :
    intervalUnion (ps++qs) x ↔ intervalUnion ps x ∨ intervalUnion qs x := by
  simp [intervalUnion,List.mem_append,or_and_right,exists_or]

theorem thick_reach_exact (D : Nat) (ws : List Int) (x : Int) :
    intervalUnion (thickReach D ws) x ↔ ∃ h∈fieldValues ws,h≤x ∧ x≤h+(D:Int) := by
  induction ws generalizing x with
  | nil => simp [thickReach,intervalUnion,intervalContains,fieldValues]
  | cons w ws ih =>
    rw [thickReach,thickExtend,interval_normalize_union,interval_union_append,interval_union_append,
      interval_shift_union,interval_shift_union,ih,ih,ih]
    constructor
    · rintro ((⟨h,hm,lo,hi⟩ | ⟨h,hm,lo,hi⟩) | ⟨h,hm,lo,hi⟩)
      · exact ⟨h,(extend_values_mem w _ _).mpr ⟨h,hm,Or.inl rfl⟩,lo,hi⟩
      · exact ⟨h+w,(extend_values_mem w _ _).mpr ⟨h,hm,Or.inr (Or.inl rfl)⟩,by omega,by omega⟩
      · exact ⟨h-w,(extend_values_mem w _ _).mpr ⟨h,hm,Or.inr (Or.inr rfl)⟩,by omega,by omega⟩
    · rintro ⟨h,hm,lo,hi⟩
      obtain ⟨z,hz,rfl | rfl | rfl⟩ := (extend_values_mem w _ _).mp hm
      · exact Or.inl (Or.inl ⟨h,hz,lo,hi⟩)
      · exact Or.inl (Or.inr ⟨z,hz,by omega,by omega⟩)
      · exact Or.inr ⟨z,hz,by omega,by omega⟩

theorem wide_field_query (D : Nat) (ws : List Int) (a b : Int) (wide : a+(D:Int)≤b) :
    (∃ h∈fieldValues ws,a≤h ∧ h≤b) ↔
      ∃ x, intervalUnion (thickReach D ws) x ∧ a+(D:Int)≤x ∧ x≤b := by
  constructor
  · rintro ⟨h,hm,lo,hi⟩
    let x := max (a+(D:Int)) h
    have xl : h≤x := le_max_right _ _
    have xh : x≤h+(D:Int) := max_le (by omega) (by omega)
    exact ⟨x,(thick_reach_exact D ws x).mpr ⟨h,hm,xl,xh⟩,le_max_left _ _,max_le wide hi⟩
  · rintro ⟨x,mem,lo,hi⟩
    obtain ⟨h,hm,hl,hh⟩ := (thick_reach_exact D ws x).mp mem
    exact ⟨h,hm,by omega,by omega⟩

#print axioms interval_insert_union
#print axioms interval_insert_valid
#print axioms thick_reach_anchor
#print axioms thick_reach_exact
#print axioms wide_field_query

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

