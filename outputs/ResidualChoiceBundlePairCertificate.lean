import ResidualChoiceBundlePairClosure

/-! Certify a fixed subrelation by checking its indexed adjacency rows. A bit row may
contain unused bits; witnesses only use indices carrying an actual offered bundle. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Certificate

open Interface (Cell)

abbrev Entry := Offer × Nat
abbrev Mask := Array Nat

def catalog (cells : Family) : List Entry := (cells.flatMap offers).zipIdx

def groupMask (items : List Entry) (a : Cell) : Nat :=
  items.foldr (fun x acc => if (offers a).contains x.1 then 2^x.2 ||| acc else acc) 0

def maskRows (items : List Entry) (cells : Family) : List (Cell × Nat) :=
  cells.map (fun a => (a,groupMask items a))

def marked (rows : Mask) (x : Entry) : Nat := rows.getD x.2 0

def through (rows : Mask) (a b : Entry) (group : Cell × Nat) : Bool :=
  group.1.1 == a.1.1 || group.1.1 == b.1.1 ||
    (marked rows a &&& marked rows b &&& group.2) != 0

def validLink (rows : Mask) (groups : List (Cell × Nat)) (a b : Entry) : Bool :=
  !((marked rows a).testBit b.2) ||
    (a.1.1 != b.1.1 && Support.compatible a.1.2 b.1.2 && groups.all (through rows a b))

def livePair (rows : Mask) (items : List Entry) (a b : Cell × Nat) : Bool :=
  a.1.1 == b.1.1 || items.any
    (fun x => a.2.testBit x.2 && ((marked rows x &&& b.2) != 0))

def check (cells : Family) (rows : Mask) : Bool :=
  let items := catalog cells
  let groups := maskRows items cells
  (items.all (fun a => items.all (validLink rows groups a))) &&
    groups.all (fun a => a.2 != 0 && groups.all (livePair rows items a))

def decode (items : List Entry) (rows : Mask) : Links :=
  items.flatMap (fun a => (items.filter (fun b => (marked rows a).testBit b.2)).map (fun b => (a.1,b.1)))

theorem groupMask_exact (items : List Entry) (a : Cell) (i : Nat) :
    (groupMask items a).testBit i = true ↔ ∃ x ∈ items, x.2 = i ∧ x.1 ∈ offers a := by
  induction items with
  | nil => simp [groupMask]
  | cons b bs ih =>
    have fold : groupMask (b :: bs) a =
        if (offers a).contains b.1 then 2^b.2 ||| groupMask bs a else groupMask bs a := rfl
    rw [fold]
    by_cases present : (offers a).contains b.1 = true
    · rw [ite_eq_left present,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
      constructor
      · rintro (key | ⟨x,hx,key,offer⟩)
        · exact ⟨b,List.mem_cons_self,key,List.contains_iff_mem.mp present⟩
        · exact ⟨x,List.mem_cons_of_mem _ hx,key,offer⟩
      · rintro ⟨x,hx,key,offer⟩
        rcases List.mem_cons.mp hx with rfl | later
        · exact Or.inl key
        · exact Or.inr ⟨x,later,key,offer⟩
    · rw [ite_eq_right present,ih]
      constructor
      · rintro ⟨x,hx,key,offer⟩
        exact ⟨x,List.mem_cons_of_mem _ hx,key,offer⟩
      · rintro ⟨x,hx,key,offer⟩
        rcases List.mem_cons.mp hx with rfl | later
        · exact (present (List.contains_iff_mem.mpr offer)).elim
        · exact ⟨x,later,key,offer⟩

theorem bitIntersection {m n : Nat} : (m &&& n) ≠ 0 ↔
    ∃ i, m.testBit i = true ∧ n.testBit i = true := by
  constructor
  · intro nonzero
    obtain ⟨i,yes⟩ := Nat.exists_testBit_of_ne_zero nonzero
    exact ⟨i,by simpa only [Nat.testBit_land,Bool.and_eq_true] using yes⟩
  · rintro ⟨i,hm,hn⟩ zero
    have yes : (m &&& n).testBit i = true := by simp [hm,hn]
    simp [zero] at yes

private theorem actual {cells : Family} {x : Entry}
    (present : x ∈ catalog cells) : ∃ a ∈ cells, x.1 ∈ offers a := by
  exact List.mem_flatMap.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp present))

private theorem sameEntry {cells : Family} {x y : Entry}
    (hx : x ∈ catalog cells) (hy : y ∈ catalog cells) (same : x.2 = y.2) : x = y := by
  have first := List.mem_zipIdx_iff_getElem?.mp hx
  have second := List.mem_zipIdx_iff_getElem?.mp hy
  rw [same] at first
  exact Prod.ext (Option.some.inj (first.symm.trans second)) same

theorem member_decode {items : List Entry} {rows : Mask} (a b : Entry)
    (ha : a ∈ items) (hb : b ∈ items) (yes : (marked rows a).testBit b.2 = true) :
    (a.1,b.1) ∈ decode items rows :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,yes⟩)⟩

private theorem decode_exact (items : List Entry) (rows : Mask) (e : Link) :
    e ∈ decode items rows ↔ ∃ a ∈ items, ∃ b ∈ items,
      (a.1,b.1) = e ∧ (marked rows a).testBit b.2 = true := by
  simp only [decode,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨a,ha,b,⟨hb,bit⟩,key⟩
    exact ⟨a,ha,b,hb,key,bit⟩
  · rintro ⟨a,ha,b,hb,key,bit⟩
    exact ⟨a,ha,b,⟨hb,bit⟩,key⟩

theorem check_parts {cells : Family} {rows : Mask}
    (edgeChecks : ∀ a ∈ catalog cells, ∀ b ∈ catalog cells,
      validLink rows (maskRows (catalog cells) cells) a b = true)
    (coverChecks : ∀ a ∈ maskRows (catalog cells) cells, a.2 ≠ 0 ∧
      ∀ b ∈ maskRows (catalog cells) cells, livePair rows (catalog cells) a b = true) :
    decode (catalog cells) rows ⊆ (close cells).2 ∧ passes (close cells) = true := by
  let items := catalog cells
  let groups := maskRows items cells
  let rel := decode items rows
  have actualGroup (a : Cell) (ha : a ∈ cells) : (a,groupMask items a) ∈ groups :=
    List.mem_map_of_mem ha
  have edgeFacts {a b : Entry} (ha : a ∈ items) (hb : b ∈ items) (bit : (marked rows a).testBit b.2 = true) :
      a.1.1 ≠ b.1.1 ∧ a.1.2.Disjoint b.1.2 ∧ ∀ g ∈ groups, through rows a b g = true := by
    have verdict := edgeChecks a ha b hb
    simp only [validLink,bit,Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne,
      Support.compatible_exact,List.all_eq_true] at verdict
    exact ⟨verdict.1.1,verdict.1.2,verdict.2⟩
  have listed : rel ⊆ initial cells := by
    intro e connected
    obtain ⟨a,ha,b,hb,rfl,bit⟩ := (decode_exact items rows e).mp connected
    have facts := edgeFacts ha hb bit
    exact (initial_exact cells _ _).mpr ⟨actual ha,actual hb,facts.1,facts.2.1⟩
  have fixed : prune cells rel = rel := by
    apply List.filter_eq_self.mpr
    intro e live
    obtain ⟨a,ha,b,hb,rfl,bit⟩ := (decode_exact items rows e).mp live
    apply List.all_eq_true.mpr
    intro d hd
    by_cases da : d.1 = a.1.1
    · simp [extendsThrough,da]
    by_cases db : d.1 = b.1.1
    · simp [extendsThrough,db]
    have hit := (edgeFacts ha hb bit).2.2 _ (actualGroup d hd)
    change through rows a b (d,groupMask items d) = true at hit
    have offA : (d.1 == a.1.1) = false := Bool.eq_false_iff.mpr (fun yes => da (beq_iff_eq.mp yes))
    have offB : (d.1 == b.1.1) = false := Bool.eq_false_iff.mpr (fun yes => db (beq_iff_eq.mp yes))
    have nonzero : (marked rows a &&& marked rows b &&& groupMask items d) ≠ 0 := by
      simpa only [through,offA,offB,Bool.false_or,bne_iff_ne] using hit
    obtain ⟨i,joined,groupHit⟩ := bitIntersection.mp nonzero
    obtain ⟨x,hx,index,hxOffer⟩ := (groupMask_exact items d i).mp groupHit
    rw [← index,Nat.testBit_land,Bool.and_eq_true] at joined
    exact (extends_exact rel (a.1,b.1) d da db).mpr ⟨x.1,hxOffer,
      member_decode _ _ ha hx joined.1,member_decode _ _ hb hx joined.2⟩
  have covers : passes (cells,rel) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    have view := coverChecks _ (actualGroup a ha)
    obtain ⟨i,used⟩ := Nat.exists_testBit_of_ne_zero view.1
    obtain ⟨u,_,_,offer⟩ := (groupMask_exact items a i).mp used
    have nonempty : a.2.isEmpty = false := Bool.eq_false_iff.mpr
      (fun empty => List.not_mem_nil (List.isEmpty_iff.mp empty ▸ ((offers_exact a u.1).mp offer).2))
    rw [Bool.and_eq_true]
    refine ⟨by simp [nonempty],List.all_eq_true.mpr (fun b hb => ?_)⟩
    by_cases same : a.1 = b.1
    · simp [pairLive,same]
    have pair := view.2 _ (actualGroup b hb)
    change livePair rows items (a,groupMask items a) (b,groupMask items b) = true at pair
    have off : (a.1 == b.1) = false := Bool.eq_false_iff.mpr (fun yes => same (beq_iff_eq.mp yes))
    have linkedPair : ∃ x ∈ items, (groupMask items a).testBit x.2 = true ∧
        (marked rows x &&& groupMask items b) ≠ 0 := by
      simpa only [livePair,off,Bool.false_or,List.any_eq_true,Bool.and_eq_true,bne_iff_ne] using pair
    obtain ⟨x,hx,inA,linked⟩ := linkedPair
    obtain ⟨x',hx',ix,offerA⟩ := (groupMask_exact items a x.2).mp inA
    have xo : x.1 ∈ offers a := sameEntry hx' hx ix ▸ offerA
    obtain ⟨j,edge,inB⟩ := bitIntersection.mp linked
    obtain ⟨y,hy,iy,offerB⟩ := (groupMask_exact items b j).mp inB
    rw [← iy] at edge
    rw [pairLive,Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨x.1,xo,List.any_eq_true.mpr
      ⟨y.1,offerB,List.contains_iff_mem.mpr (member_decode x y hx hy edge)⟩⟩)
  exact ⟨fixed_subrelation_survives listed fixed,passes_of_fixed_subrelation listed fixed covers⟩

theorem check_sound_parts {cells : Family} {rows : Mask}
    (edgeChecks : ∀ a ∈ catalog cells, ∀ b ∈ catalog cells,
      validLink rows (maskRows (catalog cells) cells) a b = true)
    (coverChecks : ∀ a ∈ maskRows (catalog cells) cells, a.2 ≠ 0 ∧
      ∀ b ∈ maskRows (catalog cells) cells, livePair rows (catalog cells) a b = true) :
    passes (close cells) = true :=
  (check_parts edgeChecks coverChecks).2

theorem check_sound {cells : Family} {rows : Mask} (verified : check cells rows = true) :
    passes (close cells) = true := by
  have both := (Bool.and_eq_true _ _).mp verified
  apply check_sound_parts (rows := rows) (cells := cells)
  · exact fun a ha b hb => List.all_eq_true.mp (List.all_eq_true.mp both.1 a ha) b hb
  · intro a ha
    simpa only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true] using List.all_eq_true.mp both.2 a ha

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Certificate
