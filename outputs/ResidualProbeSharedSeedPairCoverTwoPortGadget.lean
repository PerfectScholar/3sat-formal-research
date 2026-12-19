import ResidualProbeSharedSeedPairCoverTwoPortPrices

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Gadget

open TwinQuotient (readWeight weightedWithin WeightedQuery)
open CoverPlateau (retable score listScore ports)

abbrev Slots := Nat × Nat × Nat × Nat

def labels (s : Slots) : List Nat := [s.1,s.2.1,s.2.2.1,s.2.2.2]

def edges (u v : Nat) (s : Slots) (p : Pieces) : Edges :=
  [(u,s.1),(v,s.2.1)] ++
    if p.series then [(u,s.2.2.1),(s.2.2.1,s.2.2.2),(v,s.2.2.2)]
    else [(u,s.2.2.1),(v,s.2.2.1)]

def store (w : Edges) (s : Slots) (p : Pieces) : Edges :=
  [(s.1,p.left),(s.2.1,p.right),(s.2.2.1,p.mixed),(s.2.2.2,p.mixed)] ++ w

private theorem read_inside {s : Slots} (valid : (labels s).Nodup) (w : Edges) (p : Pieces) :
    readWeight (store w s p) s.1 = p.left ∧ readWeight (store w s p) s.2.1 = p.right ∧
      readWeight (store w s p) s.2.2.1 = p.mixed ∧ readWeight (store w s p) s.2.2.2 = p.mixed := by
  simp [labels,List.nodup_cons] at valid
  obtain ⟨⟨lr,la,lb⟩,⟨ra,rb⟩,ab⟩ := valid
  simp [readWeight,store,lr,la,lb,ra,rb,ab]

theorem read_outside {s : Slots} {x : Nat} (off : x ∉ labels s) (w : Edges) (p : Pieces) :
    readWeight (store w s p) x = readWeight w x := by
  have left : s.1 ≠ x := fun h => off (by simp [labels,h])
  have right : s.2.1 ≠ x := fun h => off (by simp [labels,h])
  have middle : s.2.2.1 ≠ x := fun h => off (by simp [labels,h])
  have last : s.2.2.2 ≠ x := fun h => off (by simp [labels,h])
  simp [readWeight,store,left,right,middle,last]

private theorem score_mask (w : Edges) (xs : List Nat) (t : Finset Nat) :
    listScore w (xs.filter fun v => decide (v ∈ t)) =
      (xs.map fun v => if v ∈ t then readWeight w v else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases taken : x ∈ t
    · have ih' : (List.map (readWeight w) (List.filter (fun v => decide (v ∈ t)) rest)).sum =
          (List.map (fun v => if v ∈ t then readWeight w v else 0) rest).sum := ih
      simp [listScore,taken,ih']
    · simpa [taken] using ih

private theorem gadget_score {s : Slots} (valid : (labels s).Nodup) (w : Edges) (p : Pieces)
    {t : Finset Nat} (inside : t ⊆ (labels s).toFinset) :
    score (store w s p) t =
      (if s.1 ∈ t then p.left else 0) + (if s.2.1 ∈ t then p.right else 0) +
      ((if s.2.2.1 ∈ t then p.mixed else 0) + (if s.2.2.2 ∈ t then p.mixed else 0)) := by
  have same : ((labels s).filter fun v => decide (v ∈ t)).toFinset = t := by
    ext x
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (inside h),h⟩⟩
  rw [← same,← CoverPlateau.listScore_eq _ (valid.filter _),score_mask,same]
  obtain ⟨l,r,a,b⟩ := read_inside valid w p
  simp [labels,l,r,a,b,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem links (u v : Nat) (s : Slots) (p : Pieces) (chosen : Finset Nat) :
    edgeCover (edges u v s p) chosen ↔
      (u ∈ chosen ∨ s.1 ∈ chosen) ∧ (v ∈ chosen ∨ s.2.1 ∈ chosen) ∧
      if p.series then
        (u ∈ chosen ∨ s.2.2.1 ∈ chosen) ∧
        (s.2.2.1 ∈ chosen ∨ s.2.2.2 ∈ chosen) ∧
        (v ∈ chosen ∨ s.2.2.2 ∈ chosen)
      else (u ∈ chosen ∨ s.2.2.1 ∈ chosen) ∧ (v ∈ chosen ∨ s.2.2.1 ∈ chosen) := by
  cases style : p.series <;> simp [edgeCover,edges,style,or_imp,forall_and]

private theorem mixed_bound (p : Pieces) (x y a b : Bool)
    (admitted : if p.series then ((x = true → a = true) ∧ (a || b) = true ∧ (y = true → b = true))
      else ((x || y) = true → a = true)) :
    interaction p x y ≤ (if a then p.mixed else 0) + (if b then p.mixed else 0) := by
  cases style : p.series <;> cases x <;> cases y <;> cases a <;> cases b <;>
    simp [style,interaction] at admitted ⊢

private theorem outside_union {s : Slots} {t o : Finset Nat}
    (inside : t ⊆ (labels s).toFinset) (outside : Disjoint o (labels s).toFinset)
    {x : Nat} (off : x ∉ labels s) {y : Nat} (slot : y ∈ labels s) :
    (x ∈ o ∪ t ↔ x ∈ o) ∧ (y ∈ o ∪ t ↔ y ∈ t) := by
  have noFirst : x ∉ t := fun hx => off (List.mem_toFinset.mp (inside hx))
  have noSecond : y ∉ o := fun hy => Finset.disjoint_left.mp outside hy (List.mem_toFinset.mpr slot)
  simp [noFirst,noSecond]

theorem gadget_lower {u v : Nat} {s : Slots} {p : Pieces} {o t : Finset Nat}
    (valid : (labels s).Nodup) (inside : t ⊆ (labels s).toFinset) (outside : Disjoint o (labels s).toFinset)
    (uOff : u ∉ labels s) (vOff : v ∉ labels s)
    (hit : edgeCover (edges u v s p) (o ∪ t)) (w : Edges) :
    variablePrice p (decide (u ∉ o)) (decide (v ∉ o)) ≤ score (store w s p) t := by
  have l := outside_union inside outside uOff (show s.1 ∈ labels s by simp [labels])
  have r := outside_union inside outside vOff (show s.2.1 ∈ labels s by simp [labels])
  have a := outside_union inside outside uOff (show s.2.2.1 ∈ labels s by simp [labels])
  have b := outside_union inside outside vOff (show s.2.2.2 ∈ labels s by simp [labels])
  have h := (links u v s p _).mp hit
  rw [l.1,r.1,l.2,r.2,a.2,b.2] at h
  have left : (if u ∉ o then p.left else 0) ≤ (if s.1 ∈ t then p.left else 0) := by
    by_cases hu : u ∈ o
    · simp [hu]
    · simp [hu,h.1.resolve_left hu]
  have right : (if v ∉ o then p.right else 0) ≤ (if s.2.1 ∈ t then p.right else 0) := by
    by_cases hv : v ∈ o
    · simp [hv]
    · simp [hv,h.2.1.resolve_left hv]
  have permitted : if p.series then
      ((decide (u ∉ o) = true → decide (s.2.2.1 ∈ t) = true) ∧
      (decide (s.2.2.1 ∈ t) || decide (s.2.2.2 ∈ t)) = true ∧
      (decide (v ∉ o) = true → decide (s.2.2.2 ∈ t) = true))
      else ((decide (u ∉ o) || decide (v ∉ o)) = true → decide (s.2.2.1 ∈ t) = true) := by
    cases hSeries : p.series
    · simp only [hSeries,Bool.false_eq_true,ite_false] at h ⊢
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact fun h' => h'.elim (h.2.2.1.resolve_left) (h.2.2.2.resolve_left)
    · simp only [hSeries,ite_true] at h ⊢
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact ⟨h.2.2.1.resolve_left,h.2.2.2.1,h.2.2.2.2.resolve_left⟩
  have middle := mixed_bound p (decide (u ∉ o)) (decide (v ∉ o))
    (decide (s.2.2.1 ∈ t)) (decide (s.2.2.2 ∈ t)) permitted
  rw [gadget_score valid w p inside]
  unfold variablePrice
  simp only [decide_eq_true_eq] at middle ⊢
  exact Nat.add_le_add (Nat.add_le_add left right) middle

def select (s : Slots) (l r a b : Bool) : Finset Nat :=
  (([(s.1,l),(s.2.1,r),(s.2.2.1,a),(s.2.2.2,b)]).filterMap
    (fun x => if x.2 then some x.1 else none)).toFinset

private theorem select_inside (s : Slots) (l r a b : Bool) :
    select s l r a b ⊆ (labels s).toFinset := by
  intro x hx
  obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hx)
  have same : e.1 = x := by split at eq <;> simp_all
  have h : e.1 ∈ labels s := by
    simpa [labels] using (List.mem_map_of_mem (f := Prod.fst) he)
  exact List.mem_toFinset.mpr (same ▸ h)

private theorem select_reads {s : Slots} (valid : (labels s).Nodup) (l r a b : Bool) :
    (s.1 ∈ select s l r a b ↔ l = true) ∧ (s.2.1 ∈ select s l r a b ↔ r = true) ∧
    (s.2.2.1 ∈ select s l r a b ↔ a = true) ∧ (s.2.2.2 ∈ select s l r a b ↔ b = true) := by
  simp [labels,List.nodup_cons] at valid
  obtain ⟨⟨lr,la,lb⟩,⟨ra,rb⟩,ab⟩ := valid
  have reverse {a b : Nat} (h : ¬a = b) : ¬b = a := fun e => h e.symm
  cases l <;> cases r <;> cases a <;> cases b <;>
    simp [select,lr,la,lb,ra,rb,ab,reverse lr,reverse la,reverse lb,reverse ra,reverse rb,reverse ab]

theorem gadget_witness {u v : Nat} {s : Slots} {p : Pieces} {o : Finset Nat}
    (valid : (labels s).Nodup) (outside : Disjoint o (labels s).toFinset)
    (uOff : u ∉ labels s) (vOff : v ∉ labels s) (w : Edges) :
    ∃ t ⊆ (labels s).toFinset, edgeCover (edges u v s p) (o ∪ t) ∧
      score (store w s p) t = variablePrice p (decide (u ∉ o)) (decide (v ∉ o)) := by
  let x := decide (u ∉ o)
  let y := decide (v ∉ o)
  let a := if p.series then x || !y else x || y
  let b := p.series && y
  let t := select s x y a b
  have inside : t ⊆ (labels s).toFinset := select_inside ..
  have mask := select_reads valid x y a b
  have l := outside_union inside outside uOff (show s.1 ∈ labels s by simp [labels])
  have r := outside_union inside outside vOff (show s.2.1 ∈ labels s by simp [labels])
  have c := outside_union inside outside uOff (show s.2.2.1 ∈ labels s by simp [labels])
  have d := outside_union inside outside vOff (show s.2.2.2 ∈ labels s by simp [labels])
  refine ⟨t,inside,?_,?_⟩
  · apply (links u v s p _).mpr
    rw [l.1,r.1,l.2,r.2,c.2,d.2]
    rw [mask.1,mask.2.1,mask.2.2.1,mask.2.2.2]
    cases style : p.series <;> by_cases hu : u ∈ o <;> by_cases hv : v ∈ o <;> simp [a,b,x,y,style,hu,hv]
  · rw [gadget_score valid w p inside]
    change _ = variablePrice p x y
    change ((if s.1 ∈ select s x y a b then p.left else 0) +
      (if s.2.1 ∈ select s x y a b then p.right else 0)) +
      ((if s.2.2.1 ∈ select s x y a b then p.mixed else 0) +
      (if s.2.2.2 ∈ select s x y a b then p.mixed else 0)) = variablePrice p x y
    simp only [mask.1,mask.2.1,mask.2.2.1,mask.2.2.2]
    cases style : p.series <;> by_cases hu : u ∈ o <;> by_cases hv : v ∈ o <;>
      simp [variablePrice,interaction,a,b,x,y,style,hu,hv]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Gadget
