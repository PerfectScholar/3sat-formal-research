import ResidualNAEQuadraticTwoSumMatchBlocks

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match

open RootDebit (symmetricBias)

set_option maxHeartbeats 1250000

abbrev Anchor := Key × Key × Key

def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def classify (es : List Coupling) (ps : List Key) (abc : Anchor) (w : Int) : List Key :=
  ps.filter fun p => (p == abc.1) || (p == abc.2.1) || (p == abc.2.2) ||
    majority (bias es abc.1 p == w) (bias es abc.2.1 p == w) (bias es abc.2.2 p == w)

def smallSides (ps : List Key) : List (List Key) :=
  [[]] ++ (ps.map fun p => [p]) ++ ps.flatMap (fun p => ps.map fun q => [p,q])

def anchors (ps : List Key) : List Anchor :=
  ps.flatMap fun a => ps.flatMap fun b => (ps.filter fun c => (a != b) && (a != c) && (b != c)).map
    fun c => (a,b,c)

def anchorSides (es : List Coupling) (ps : List Key) (abc : Anchor) : List (List Key) :=
  [classify es ps abc (bias es abc.1 abc.2.1),classify es ps abc (bias es abc.1 abc.2.2)]

def largeSides (es : List Coupling) (ps : List Key) : List (List Key) :=
  ((anchors ps).flatMap (anchorSides es ps)).eraseDups

private theorem anchor_present {ps : List Key} {a b c : Key} (aIn : a ∈ ps) (bIn : b ∈ ps)
    (cIn : c ∈ ps) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : (a,b,c) ∈ anchors ps := by
  exact List.mem_flatMap.mpr ⟨a,aIn,List.mem_flatMap.mpr ⟨b,bIn,
    List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨cIn,by simp [ab,ac,bc]⟩,rfl⟩⟩⟩

private theorem small_present {ps side : List Key} (sub : side ⊆ ps) (small : side.length ≤ 2) :
    side ∈ smallSides ps := by
  match side with
  | [] => simp [smallSides]
  | [p] =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (sub (by simp))))
  | [p,q] =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,sub (by simp),
      List.mem_map.mpr ⟨q,sub (by simp),rfl⟩⟩)
  | p::q::r::tail => simp at small

def complement (ps : List Key) (l : Layout) : Layout :=
  (ps.filter (fun p => !l.1.contains p),(l.2.2.1,l.2.1,l.2.2.2))

private theorem complement_in {ps : List Key} {l : Layout} {p : Key} (hp : p ∈ ps) :
    (complement ps l).1.contains p = !l.1.contains p := by
  apply Bool.eq_iff_iff.mpr
  simp [complement,hp]

theorem complement_rates {ps : List Key} (l : Layout) {p q : Key} (hp : p ∈ ps) (hq : q ∈ ps) :
    rate (complement ps l) p q = rate l p q := by
  unfold rate
  rw [complement_in hp,complement_in hq]
  cases l.1.contains p <;> cases l.1.contains q <;> rfl

private theorem matching_preserved {es : List Coupling} {ps : List Key} {l l' : Layout}
    (d : DegreeOne es ps l)
    (unchanged : ∀ p ∈ ps, ∀ q ∈ ps, rate l' p q = rate l p q) : DegreeOne es ps l' := by
  intro p hp q hq r hr pq pr badQ badR
  rw [unchanged p hp q hq] at badQ
  rw [unchanged p hp r hr] at badR
  exact d p hp q hq r hr pq pr badQ badR

private theorem side_preserves {es : List Coupling} {ps side : List Key} {l : Layout}
    (d : DegreeOne es ps l) (same : ∀ p ∈ ps, side.contains p = l.1.contains p) :
    DegreeOne es ps (side,l.2) := by
  apply matching_preserved d
  intro p hp q hq
  change (if side.contains p then if side.contains q then l.2.1 else l.2.2.2
      else if side.contains q then l.2.2.2 else l.2.2.1) = rate l p q
  rw [same p hp,same q hq]
  rfl

private theorem actual_majority {x y z v w : Int}
    (two : (x = v ∧ y = v) ∨ (x = v ∧ z = v) ∨ (y = v ∧ z = v)) :
    majority (x == w) (y == w) (z == w) = (v == w) := by
  rcases two with ⟨hx,hy⟩ | ⟨hx,hz⟩ | ⟨hy,hz⟩
  · rw [hx,hy]; cases v == w <;> cases z == w <;> rfl
  · rw [hx,hz]; cases v == w <;> cases y == w <;> rfl
  · rw [hy,hz]; cases v == w <;> cases x == w <;> rfl

theorem three_anchor_classifies {es : List Coupling} {ps : List Key} {l : Layout} {a b c : Key}
    (sym : symmetricBias es ps = true) (d : DegreeOne es ps l)
    (aIn : a ∈ ps) (bIn : b ∈ ps) (cIn : c ∈ ps)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (la : l.1.contains a = true) (lb : l.1.contains b = true) (lc : l.1.contains c = true)
    (distinct : l.2.1 ≠ l.2.2.2) {p : Key} (hp : p ∈ ps) :
    (classify es ps (a,b,c) l.2.1).contains p = l.1.contains p := by
  have aRate (q : Key) : rate l a q = if l.1.contains q then l.2.1 else l.2.2.2 := by
    simp only [rate,la,ite_true]
  have bRate (q : Key) : rate l b q = rate l a q := by simp only [rate,la,lb,ite_true]
  have cRate (q : Key) : rate l c q = rate l a q := by simp only [rate,la,lc,ite_true]
  by_cases pa : p = a
  · subst p; rw [la]; exact List.contains_iff_mem.mpr (by simp [classify,aIn])
  by_cases pb : p = b
  · subst p; rw [lb]; exact List.contains_iff_mem.mpr (by simp [classify,bIn])
  by_cases pc : p = c
  · subst p; rw [lc]; exact List.contains_iff_mem.mpr (by simp [classify,cIn])
  let w := rate l a p
  have atMostOne {x y : Key} (hx : x ∈ ps) (hy : y ∈ ps) (xp : x ≠ p) (yp : y ≠ p)
      (xr : rate l x p = w) (yr : rate l y p = w)
      (bx : bias es x p ≠ w) (by' : bias es y p ≠ w) : x = y := by
    refine d p hp x hx y hy xp yp ?_ ?_
    · rwa [ExceptionSet.bias_symm sym hp hx,rate_symmetric l p x,xr]
    · rwa [ExceptionSet.bias_symm sym hp hy,rate_symmetric l p y,yr]
  have two : (bias es a p = w ∧ bias es b p = w) ∨
      (bias es a p = w ∧ bias es c p = w) ∨ (bias es b p = w ∧ bias es c p = w) := by
    by_cases x : bias es a p = w
    · by_cases y : bias es b p = w
      · exact Or.inl ⟨x,y⟩
      · exact Or.inr (Or.inl ⟨x,by
          by_contra z
          exact bc (atMostOne bIn cIn (Ne.symm pb) (Ne.symm pc) (bRate p) (cRate p) y z)⟩)
    · exact Or.inr (Or.inr ⟨by
        by_contra y
        exact ab (atMostOne aIn bIn (Ne.symm pa) (Ne.symm pb) rfl (bRate p) x y),by
        by_contra z
        exact ac (atMostOne aIn cIn (Ne.symm pa) (Ne.symm pc) rfl (cRate p) x z)⟩)
  have majorityEq := actual_majority (w := l.2.1) two
  have expected : (w == l.2.1) = l.1.contains p := by
    dsimp only [w]
    rw [aRate]
    cases l.1.contains p <;> simp [distinct.symm]
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  rw [classify,List.mem_filter]
  change p ∈ ps ∧ ((p == a) || (p == b) || (p == c) ||
    majority (bias es a p == l.2.1) (bias es b p == l.2.1) (bias es c p == l.2.1)) = true ↔ p ∈ l.1
  simp [hp,pa,pb,pc,majorityEq,expected]

private theorem witness_rate {es : List Coupling} {ps : List Key} {l : Layout} {a b c : Key}
    (d : DegreeOne es ps l) (aIn : a ∈ ps) (bIn : b ∈ ps) (cIn : c ∈ ps)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (la : l.1.contains a = true) (lb : l.1.contains b = true) (lc : l.1.contains c = true) :
    bias es a b = l.2.1 ∨ bias es a c = l.2.1 := by
  by_contra h
  push Not at h
  exact bc (d a aIn b bIn c cIn ab.symm ac.symm
    (by simpa only [rate,la,lb,ite_true] using h.1)
    (by simpa only [rate,la,lc,ite_true] using h.2))

private def actualSide (ps : List Key) (l : Layout) : List Key := ps.filter l.1.contains

private theorem actual_in {ps : List Key} {l : Layout} {p : Key} (hp : p ∈ ps) :
    (actualSide ps l).contains p = l.1.contains p := by
  apply Bool.eq_iff_iff.mpr
  simp [actualSide,hp]

private theorem catch_small {es : List Coupling} {ps : List Key} {l : Layout}
    (d : DegreeOne es ps l) (h : (actualSide ps l).length ≤ 2) :
    ∃ side ∈ smallSides ps ++ largeSides es ps, ∃ rs, DegreeOne es ps (side,rs) :=
  ⟨actualSide ps l,List.mem_append_left _ (small_present (List.filter_sublist.subset) h),l.2,
    side_preserves d (fun _ => actual_in)⟩

private theorem catch_large {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (d : DegreeOne es ps l)
    (many : 2 < (actualSide ps l).length) (distinct : l.2.1 ≠ l.2.2.2) :
    ∃ side ∈ smallSides ps ++ largeSides es ps, ∃ rs, DegreeOne es ps (side,rs) := by
  obtain ⟨a,b,c,tail,side⟩ : ∃ a b c tail, actualSide ps l = a::b::c::tail := by
    generalize h : actualSide ps l = xs at many
    match xs with
    | [] | [_] | [_,_] => simp at many
    | a::b::c::tail => exact ⟨a,b,c,tail,rfl⟩
  have present (p : Key) (hp : p ∈ a::b::c::tail) : p ∈ ps ∧ l.1.contains p = true := by
    have seen : p ∈ actualSide ps l := by rw [side]; exact hp
    exact List.mem_filter.mp seen
  obtain ⟨aIn,la⟩ := present a (by simp)
  obtain ⟨bIn,lb⟩ := present b (by simp)
  obtain ⟨cIn,lc⟩ := present c (by simp)
  have unique : (a::b::c::tail).Nodup := side ▸ nd.filter _
  have aFresh := (List.nodup_cons.mp unique).1
  have bFresh := (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1
  have ab : a ≠ b := fun eq => aFresh (eq.symm ▸ List.mem_cons_self)
  have ac : a ≠ c := fun eq => aFresh (eq.symm ▸ (by simp : c ∈ b::c::tail))
  have bc : b ≠ c := fun eq => bFresh (eq.symm ▸ List.mem_cons_self)
  let observed := classify es ps (a,b,c) l.2.1
  have seen : observed ∈ anchorSides es ps (a,b,c) := by
    rcases witness_rate d aIn bIn cIn ab ac bc la lb lc with e | e
    · simp [observed,anchorSides,e]
    · simp [observed,anchorSides,e]
  have presentSide : observed ∈ largeSides es ps := List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨(a,b,c),anchor_present aIn bIn cIn ab ac bc,seen⟩)
  exact ⟨observed,List.mem_append_right _ presentSide,l.2,
    side_preserves d (fun _ => three_anchor_classifies sym d aIn bIn cIn ab ac bc la lb lc distinct)⟩

theorem sides_complete {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (d : DegreeOne es ps l) :
    ∃ side ∈ smallSides ps ++ largeSides es ps, ∃ rs, DegreeOne es ps (side,rs) := by
  by_cases leftSmall : (actualSide ps l).length ≤ 2
  · exact catch_small d leftSmall
  let other := complement ps l
  have alt : DegreeOne es ps other := matching_preserved d (fun _ hp _ hq => complement_rates l hp hq)
  by_cases rightSmall : (actualSide ps other).length ≤ 2
  · exact catch_small alt rightSmall
  by_cases left : l.2.1 ≠ l.2.2.2
  · exact catch_large sym nd d (by omega) left
  by_cases right : l.2.2.1 ≠ l.2.2.2
  · exact catch_large sym nd alt (by omega) right
  have h₁ := not_ne_iff.mp left
  have h₂ := not_ne_iff.mp right
  refine ⟨[],List.mem_append_left _ (by simp [smallSides]),(l.2.2.2,l.2.2.2,l.2.2.2),?_⟩
  apply matching_preserved d
  intro p _ q _
  simp [rate,h₁,h₂]

#print axioms complement_rates
#print axioms three_anchor_classifies
#print axioms sides_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match
