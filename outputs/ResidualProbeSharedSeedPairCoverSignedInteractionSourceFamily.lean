import ResidualProbeSharedSeedPairCoverSignedInteractionSourceGraph

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceFamily

open Cslib.Logic.PL Cslib.Complexity
open SourceGraph (actualRows Linked source_names source_linked linked_labels linked_region_free linked_forces_flip)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup)

set_option maxHeartbeats 1450000

def slotName (m c j : Nat) : Nat :=
  if j = 0 then 0 else if j = 1 then 1 else 2 + (if c < m then c else c - m)

def lit (m c j : Nat) : Literal Nat := (slotName m c j,decide (c < m))

def clause (m c : Nat) : Clause Nat := [lit m c 0,lit m c 1,lit m c 2]

def family (m : Nat) : CNF Nat := (List.range (2*m)).map (clause m)

theorem exact_width (m : Nat) : ∀ r ∈ family m, r.length = 3 := by
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem distinct_in_clause (m : Nat) : ∀ r ∈ family m, (r.map Prod.fst).Nodup := by
  intro r hr
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  simp [clause,lit,slotName]
  omega

theorem distinct_clauses (m : Nat) : (family m).Nodup := by
  unfold family
  apply List.Nodup.map_on _ List.nodup_range
  intro c hc d hd eq
  have highC := List.mem_range.mp hc
  have highD := List.mem_range.mp hd
  have signs : decide (c < m) = decide (d < m) := by
    have head := congrArg (fun r : Clause Nat => (r.getD 0 (0,false)).2) eq
    exact head
  have localIndex : (if c < m then c else c-m) = (if d < m then d else d-m) := by
    have endName := congrArg (fun r : Clause Nat => (r.getD 2 (0,false)).1) eq
    change 2 + (if c < m then c else c-m) = 2 + (if d < m then d else d-m) at endName
    omega
  by_cases x : c < m <;> by_cases y : d < m <;> simp [x,y] at signs localIndex <;> omega

def vertex (c j : Nat) : Nat := Nat.pair c j

private theorem vertex_eq {c j d k : Nat} (h : vertex c j = vertex d k) : c = d ∧ j = k :=
  Nat.pair_eq_pair.mp h

def occurrence (m c j : Nat) : Occurrence Nat := ⟨c,j,lit m c j⟩

private theorem family_get {m c : Nat} (hc : c < (family m).length) : (family m)[c] = clause m c := by
  simp [family]

theorem family_occurrence {m c j : Nat} (hc : c < 2*m) (hj : j < 3) :
    occurrence m c j ∈ occurrences (family m) := by
  have hi : c < (family m).length := by simpa [family] using hc
  have hp : j < ((family m)[c]'hi).length := by rw [family_get hi]; exact hj
  refine mem_occurrences.mpr ⟨hi,hp,?_⟩
  change lit m c j = ((family m)[c]'hi)[j]'hp
  interval_cases j <;> simp [family_get hi,clause]

private theorem occurrence_indices {m : Nat} {o : Occurrence Nat} (seen : o ∈ occurrences (family m)) :
    o.clause < 2*m ∧ o.pos < 3 := by
  obtain ⟨hc,hj,_⟩ := mem_occurrences.mp seen
  have high : o.clause < 2*m := by simpa [family] using hc
  have rowEq := family_get hc
  have eq : (family m)[o.clause].length = 3 := by rw [rowEq]; rfl
  exact ⟨high,eq ▸ hj⟩

theorem same_clause_link {m c j k : Nat} (hc : c < 2*m) (hj : j < 3) (hk : k < 3)
    (distinct : j ≠ k) : Linked (actualRows (family m)) (vertex c j) (vertex c k) := by
  exact source_linked (family_occurrence hc hj) (family_occurrence hc hk)
    (.inl ⟨rfl,distinct⟩) (fun eq => distinct (vertex_eq eq).2)

private theorem shared_slot_link {m c d j : Nat} (hc : c < 2*m) (hd : d < 2*m) (hj : j < 2)
    (opposite : (c < m) ≠ (d < m)) :
    Linked (actualRows (family m)) (vertex c j) (vertex d j) := by
  have sign : decide (c < m) ≠ decide (d < m) := by
    intro eq
    exact opposite (propext (by rw [← decide_eq_true_eq (p := c < m),← decide_eq_true_eq (p := d < m),eq]))
  have ns : slotName m c j = slotName m d j := by interval_cases j <;> simp [slotName]
  exact source_linked (family_occurrence hc (by omega : j < 3)) (family_occurrence hd (by omega : j < 3))
    (.inr ⟨ns,sign⟩) (fun eq => by
      have same : c = d := (vertex_eq eq).1
      exact opposite (by rw [same]))

def partner (m c : Nat) : Nat := if c < m then c + m else c - m

private theorem partner_bounds {m c : Nat} (hc : c < 2*m) :
    partner m c < 2*m ∧ partner m c ≠ c ∧ (c < m) ≠ (partner m c < m) := by
  have mPos : 0 < m := by omega
  by_cases pos : c < m
  · simp [partner,pos,show c+m < 2*m by omega,Nat.ne_of_gt mPos,show ¬c+m < m by omega]
  · simp [partner,pos,show c-m < 2*m by omega,show c-m ≠ c by omega,show c-m < m by omega]

private theorem partner_link {m c : Nat} (hc : c < 2*m) :
    Linked (actualRows (family m)) (vertex c 2) (vertex (partner m c) 2) := by
  obtain ⟨hp,diff,_⟩ := partner_bounds hc
  have signs : decide (c < m) ≠ decide (partner m c < m) := by
    by_cases positive : c < m
    · simp [positive,partner,show ¬c+m < m by omega]
    · simp [positive,partner,show c-m < m by omega]
  have ns : slotName m c 2 = slotName m (partner m c) 2 := by
    by_cases positive : c < m
    · simp [slotName,partner,positive,show ¬c+m < m by omega]
    · simp [slotName,partner,positive,show c-m < m by omega]
  exact source_linked (family_occurrence hc (by decide : 2 < 3))
    (family_occurrence hp (by decide : 2 < 3)) (.inr ⟨ns,signs⟩)
    (fun eq => diff (vertex_eq eq).1.symm)

theorem family_sat (m : Nat) : (family m).Satisfiable := by
  refine ⟨fun v => v == 0,?_⟩
  rw [CNF.eval_eq_true_iff]
  intro r hr
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  rw [Clause.eval_eq_true_iff]
  by_cases positive : c < m
  · exact ⟨lit m c 0,by simp [clause],by simp [lit,slotName,positive]⟩
  · exact ⟨lit m c 1,by simp [clause],by simp [lit,slotName,positive]⟩

private theorem intact_in_interval (start len : Nat) (removed : Finset Nat) (small : removed.card < len) :
    ∃ c, start ≤ c ∧ c < start + len ∧ ∀ j, vertex c j ∉ removed := by
  let hit := removed.image fun v => (Nat.unpair v).1
  have hits : hit.card ≤ removed.card := Finset.card_image_le
  have interval : (Finset.Ico start (start+len)).card = len := by simp
  have cardLt : hit.card < (Finset.Ico start (start+len)).card := by omega
  have existsFree : ∃ c ∈ Finset.Ico start (start+len), c ∉ hit := by
    by_contra no
    push Not at no
    exact (Nat.not_le_of_lt cardLt) (Finset.card_le_card no)
  obtain ⟨c,listed,untouched⟩ := existsFree
  obtain ⟨low,high⟩ := Finset.mem_Ico.mp listed
  refine ⟨c,low,high,fun j seen => untouched ?_⟩
  exact Finset.mem_image.mpr ⟨vertex c j,seen,by simp [vertex]⟩

private theorem third_out {p : Nat × Nat} {a b v : Nat}
    (ha : a ∈ Boundary.ports p) (hb : b ∈ Boundary.ports p) (different : a ≠ b)
    (va : v ≠ a) (vb : v ≠ b) : v ∉ Boundary.ports p := by
  simp [Boundary.ports] at ha hb ⊢
  rcases ha with h | h <;> rcases hb with g | g <;> grind

attribute [local irreducible] actualRows in
theorem labels_match_after_two {m : Nat} (large : 2 < m) (p : Nat × Nat)
    {x y : Nat} (hx : x ∈ names (actualRows (family m))) (hy : y ∈ names (actualRows (family m)))
    (xAway : x ∉ Boundary.ports p) (yAway : y ∉ Boundary.ports p) :
    lookup (Boundary.prepare (actualRows (family m)) p).2 x =
      lookup (Boundary.prepare (actualRows (family m)) p).2 y := by
  let rows := actualRows (family m)
  let lab := lookup (Boundary.prepare rows p).2
  let fixed := (Boundary.ports p).toFinset
  have cnt : fixed.card ≤ 2 := by simpa [fixed,Boundary.ports] using List.toFinset_card_le (Boundary.ports p)
  obtain ⟨pos,_,posHigh,posAway⟩ := intact_in_interval 0 m fixed (by omega)
  obtain ⟨neg,negLow,negHigh,negAway⟩ := intact_in_interval m m fixed (by omega)
  have posSmall : pos < m := by omega
  have negLarge : ¬ neg < m := by omega
  have pointPos (j : Nat) : vertex pos j ∉ Boundary.ports p :=
    fun h => posAway j (List.mem_toFinset.mpr h)
  have pointNeg (j : Nat) : vertex neg j ∉ Boundary.ports p :=
    fun h => negAway j (List.mem_toFinset.mpr h)
  have along {u v : Nat} (edge : Linked rows u v) (uAway : u ∉ Boundary.ports p) (vAway : v ∉ Boundary.ports p) :
      lab u = lab v := linked_labels edge uAway vAway
  have insidePos (j : Nat) (hj : j < 2) : lab (vertex pos j) = lab (vertex pos 0) := by
    by_cases eq : j = 0
    · simp [eq]
    · exact along (same_clause_link (by omega : pos < 2*m) (by omega : j < 3) (by decide : 0 < 3) eq)
        (pointPos j) (pointPos 0)
  have pool (c j : Nat) (hc : c < 2*m) (hj : j < 2) (present : vertex c j ∉ Boundary.ports p) :
      lab (vertex c j) = lab (vertex pos 0) := by
    by_cases positive : c < m
    · have first := along (shared_slot_link hc (by omega : neg < 2*m) hj (by simp [positive,negLarge]))
        present (pointNeg j)
      have across := along (shared_slot_link (by omega : neg < 2*m) (by omega : pos < 2*m) hj
        (by simp [negLarge,posSmall])) (pointNeg j) (pointPos j)
      exact first.trans (across.trans (insidePos j hj))
    · have cross := along (shared_slot_link hc (by omega : pos < 2*m) hj (by simp [positive,posSmall]))
        present (pointPos j)
      exact cross.trans (insidePos j hj)
  have any (v : Nat) (live : v ∈ names rows) (away : v ∉ Boundary.ports p) :
      lab v = lab (vertex pos 0) := by
    obtain ⟨o,used,eq⟩ := source_names live
    obtain ⟨hc,hj⟩ := occurrence_indices used
    let c := o.clause
    let j := o.pos
    change vertex c j = v at eq
    subst v
    by_cases common : j < 2
    · exact pool c j hc common away
    have atEnd : j = 2 := by change j < 3 at hj; omega
    have awayEnd : vertex c 2 ∉ Boundary.ports p := by simpa [atEnd] using away
    have found (s : Nat) (isCommon : s < 2) (still : vertex c s ∉ Boundary.ports p) :
        lab (vertex c 2) = lab (vertex pos 0) :=
      (along (same_clause_link hc (by decide : 2 < 3) (by omega : s < 3) (by omega : 2 ≠ s)) awayEnd still)
        |>.trans (pool c s hc isCommon still)
    rw [atEnd]
    by_cases left : vertex c 0 ∈ Boundary.ports p
    · by_cases right : vertex c 1 ∈ Boundary.ports p
      · obtain ⟨otherActive,otherClause,_⟩ := partner_bounds hc
        have slots : vertex c 0 ≠ vertex c 1 := fun h => by have invalid := (vertex_eq h).2; omega
        have otherAway (s : Nat) : vertex (partner m c) s ∉ Boundary.ports p :=
          third_out left right slots (fun h => otherClause (vertex_eq h).1) (fun h => otherClause (vertex_eq h).1)
        have join := along (partner_link hc) awayEnd (otherAway 2)
        have hop := along (same_clause_link otherActive (by decide : 2 < 3) (by decide : 0 < 3) (by decide : 2 ≠ 0))
          (otherAway 2) (otherAway 0)
        exact join.trans (hop.trans (pool (partner m c) 0 otherActive (by decide) (otherAway 0)))
      · exact found 1 (by decide) right
    · exact found 0 (by decide) left
  exact (any x hx xAway).trans (any y hy yAway).symm

private theorem no_triangle_bits (x y z : Bool) : x ≠ y → x ≠ z → y ≠ z → False := by
  cases x <;> cases y <;> cases z <;> decide

attribute [local irreducible] actualRows Boundary.findJob in
theorem no_job_below {cap m : Nat} (large : 2 < m) (small : cap+2 < 2*m) :
    Boundary.findJob cap (actualRows (family m)) = none := by
  let rows := actualRows (family m)
  cases found : Boundary.findJob cap rows with
  | none => rfl
  | some job =>
    obtain ⟨p,_,key,anchor,anchorLive,anchorIn,plan,_,chosen⟩ := Boundary.found_shape found
    obtain ⟨size,frame⟩ := Pins.locate_sound chosen
    let removed := (Boundary.ports p ++ plan.1).toFinset
    have card : removed.card ≤ cap+2 := by
      have bound := List.toFinset_card_le (Boundary.ports p ++ plan.1)
      change removed.card ≤ (Boundary.ports p ++ plan.1).length at bound
      simp only [Boundary.ports,List.length_append,List.length_cons,List.length_nil] at bound
      omega
    obtain ⟨c,_,valid,intact⟩ := intact_in_interval 0 (2*m) removed (by omega)
    have index : c < 2*m := by omega
    have gone (j : Nat) : vertex c j ∉ Boundary.ports p ∧ vertex c j ∉ plan.1 := by
      have both := intact j
      simpa [removed,List.mem_append,not_or] using both
    have here (j : Nat) (hj : j < 3) :
        Boundary.inRegion (Boundary.prepare rows p) key (vertex c j) = true := by
      have alive : vertex c j ∈ names rows := by
        by_cases h : j = 0
        · subst j
          exact SourceGraph.linked_live (same_clause_link index (by decide : 0 < 3) (by decide : 1 < 3)
            (by decide : 0 ≠ 1))
        · exact SourceGraph.linked_live (same_clause_link index hj (by decide : 0 < 3) h)
      have awayAnchor : anchor ∉ Boundary.ports p := fun port => by
        rw [Boundary.region_outside_ports rows p key _ port] at anchorIn
        contradiction
      have labels := labels_match_after_two large p alive anchorLive (gone j).1 awayAnchor
      change lookup (Boundary.prepare rows p).2 (vertex c j) = lookup (Boundary.prepare rows p).2 anchor at labels
      change (Boundary.away p (vertex c j) &&
        (lookup (Boundary.prepare rows p).2 (vertex c j) == key)) = true
      have anchorEq : lookup (Boundary.prepare rows p).2 anchor = key := by
        change (Boundary.away p anchor && (lookup (Boundary.prepare rows p).2 anchor == key)) = true at anchorIn
        have both : Boundary.away p anchor = true ∧ lookup (Boundary.prepare rows p).2 anchor = key :=
          by simpa using anchorIn
        exact both.2
      rw [labels,anchorEq]
      simp [Boundary.away,(gone j).1]
    have diff (j k : Nat) (hj : j < 3) (hk : k < 3) (ne : j ≠ k) :
        plan.2.contains (vertex c j) ≠ plan.2.contains (vertex c k) :=
      linked_forces_flip (fun eq => ne (vertex_eq eq).2)
        (linked_region_free (same_clause_link index hj hk ne) (here j hj)
          (gone j).1 (gone k).1 (gone j).2 (gone k).2) frame
    exact (no_triangle_bits _ _ _
      (diff 0 1 (by decide) (by decide) (by decide))
      (diff 0 2 (by decide) (by decide) (by decide))
      (diff 1 2 (by decide) (by decide) (by decide))).elim

attribute [local irreducible] actualRows Boundary.findJob in
theorem source_requires_capacity {cap m : Nat} (large : 2 < m) {job : Boundary.Job}
    (found : Boundary.findJob cap (actualRows (family m)) = some job) : 2*m ≤ cap+2 := by
  by_contra small
  have empty : Boundary.findJob cap (actualRows (family m)) = none := no_job_below large (by omega)
  rw [found] at empty
  contradiction

theorem source_preprocess_fixed {cap m : Nat} (large : 2 < m) (small : cap+2 < 2*m) :
    Boundary.preprocess cap (Pins.coverRows (DoubleCover.Tie.FixedPoint.clean
      (IndependentSet.toVertexCover (SAT.toIndependentSet (family m))).graph)) = actualRows (family m) := by
  change Boundary.run cap (actualRows (family m)) = _
  have fixed : Boundary.step cap (actualRows (family m)) = actualRows (family m) := by
    simp only [Boundary.step,no_job_below large small,Option.elim_none]
  exact Function.iterate_fixed fixed _

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceFamily
