import ResidualNAEQuadraticTwoSumMatchRates

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

set_option maxHeartbeats 1350000

def BoundedDegree (d : Nat) (es : List Coupling) (ps : List Key) (l : Layout) : Prop :=
  ∀ p ∈ ps, (Match.neighbours es l ps p).length ≤ d

def degreeCheck (d : Nat) (es : List Coupling) (ps : List Key) (l : Layout) : Bool :=
  ps.all fun p => decide ((Match.neighbours es l ps p).length ≤ d)

theorem degree_check_iff (d : Nat) (es : List Coupling) (ps : List Key) (l : Layout) :
    degreeCheck d es ps l = true ↔ BoundedDegree d es ps l := by
  simp [degreeCheck,BoundedDegree,List.all_eq_true]

theorem neighbour_mem {es : List Coupling} {ps : List Key} {l : Layout} {p q : Key} :
    q ∈ Match.neighbours es l ps p ↔ q ∈ ps ∧ q ≠ p ∧ bias es p q ≠ rate l p q := by
  simp [Match.neighbours]

private theorem degree_transfer {d : Nat} {es : List Coupling} {ps : List Key} {l target : Layout}
    (nd : ps.Nodup) (degree : BoundedDegree d es ps l)
    (kept : ∀ p ∈ ps, ∀ q ∈ ps, q ≠ p → bias es p q = rate l p q → bias es p q = rate target p q) :
    BoundedDegree d es ps target := by
  intro p hp
  apply (List.Nodup.length_le_of_subset (nd.filter _) (l₂ := Match.neighbours es l ps p) ?_).trans
    (degree p hp)
  intro q hq
  obtain ⟨mem,ne,bad⟩ := neighbour_mem.mp hq
  exact neighbour_mem.mpr ⟨mem,ne,fun eq => bad (kept p hp q mem ne eq)⟩

def extendShort (ps : List Key) (xs : List (List Key)) : List (List Key) :=
  [[]] ++ ps.flatMap fun p => xs.map (p::·)

def short (d : Nat) (ps : List Key) : List (List Key) := (extendShort ps)^[d] [[]]

theorem short_succ (d : Nat) (ps : List Key) : short (d+1) ps = extendShort ps (short d ps) := by
  rw [short,Function.iterate_succ_apply']
  rfl

theorem short_complete {d : Nat} {ps xs : List Key} (sub : xs ⊆ ps) (size : xs.length ≤ d) :
    xs ∈ short d ps := by
  induction d generalizing xs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (by omega : xs.length = 0)
    simp [short,empty]
  | succ d ih =>
    rw [short_succ]
    cases xs with
    | nil => simp [extendShort]
    | cons p xs =>
      have tail : xs ⊆ ps := fun a ha => sub (List.mem_cons_of_mem _ ha)
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,sub List.mem_cons_self,
        List.mem_map_of_mem (f := (p::·)) (ih tail (by simp only [List.length_cons] at size; omega))⟩)

def classify (es : List Coupling) (ps : List Key) (p : Key) (w : Int) (flips : List Key) : List Key :=
  ps.filter fun q => (q == p) || ((bias es p q == w) ^^ flips.contains q)

def ratesInRow (es : List Coupling) (ps : List Key) (p : Key) : List Int :=
  (ps.map (bias es p)).eraseDups

def anchorSides (es : List Coupling) (ps : List Key) (flips : List (List Key)) (p : Key) : List (List Key) :=
  (ratesInRow es ps p).flatMap fun w => flips.map (classify es ps p w)

def largeSides (d : Nat) (es : List Coupling) (ps : List Key) : List (List Key) :=
  let flips := short d ps
  (ps.flatMap (anchorSides es ps flips)).eraseDups

private def actual (ps : List Key) (l : Layout) : List Key := ps.filter l.1.contains

private theorem actual_mem {ps : List Key} {l : Layout} {p : Key} :
    p ∈ actual ps l ↔ p ∈ ps ∧ l.1.contains p = true := List.mem_filter

private theorem same_side {d : Nat} {es : List Coupling} {ps side : List Key} {l : Layout}
    (nd : ps.Nodup) (h : BoundedDegree d es ps l)
    (same : ∀ p ∈ ps, side.contains p = l.1.contains p) :
    BoundedDegree d es ps (side,l.2) := by
  apply degree_transfer nd h
  intro p hp q hq _ agree
  have sameRate : rate (side,l.2) p q = rate l p q := by
    change (if side.contains p then if side.contains q then l.2.1 else l.2.2.2
      else if side.contains q then l.2.2.2 else l.2.2.1) = _
    rw [same p hp,same q hq]
    rfl
  exact sameRate.symm ▸ agree

private theorem small_covers {d : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (nd : ps.Nodup) (h : BoundedDegree d es ps l) (size : (actual ps l).length ≤ d+1) :
    ∃ side ∈ short (d+1) ps ++ largeSides d es ps, ∃ rs, BoundedDegree d es ps (side,rs) := by
  refine ⟨actual ps l,List.mem_append_left _ (short_complete (List.filter_sublist.subset) size),l.2,
    same_side nd h ?_⟩
  intro p hp
  apply Bool.eq_iff_iff.mpr
  simp [actual,hp]

private theorem anchor_row_covers {d : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (nd : ps.Nodup) (h : BoundedDegree d es ps l) (many : d+1 < (actual ps l).length)
    (distinguishes : l.2.1 ≠ l.2.2.2) :
    ∃ side ∈ short (d+1) ps ++ largeSides d es ps, ∃ rs, BoundedDegree d es ps (side,rs) := by
  let side := actual ps l
  have sideND : side.Nodup := nd.filter _
  have nonempty : side ≠ [] := by intro eq; change d+1 < side.length at many; simp [eq] at many
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil side nonempty
  obtain ⟨source,own⟩ := actual_mem.mp hp
  have pRate (q : Key) : rate l p q = if l.1.contains q then l.2.1 else l.2.2.2 := by
    simp only [rate,own,ite_true]
  have seen : ∃ q ∈ side.erase p, bias es p q = l.2.1 := by
    by_contra none
    have inside : side.erase p ⊆ Match.neighbours es l ps p := by
      intro q hq
      obtain ⟨mem,label⟩ := actual_mem.mp (List.erase_subset hq)
      refine neighbour_mem.mpr ⟨mem,fun e => sideND.not_mem_erase (e ▸ hq),?_⟩
      simpa only [pRate,label,ite_true,ite_eq_left rfl] using (fun eq => none ⟨q,hq,eq⟩ : bias es p q ≠ l.2.1)
    have few := (sideND.erase p).length_le_of_subset inside
    rw [List.length_erase_of_mem hp] at few
    change d+1 < side.length at many
    have bound := h p source
    omega
  obtain ⟨q,hq,weight⟩ := seen
  have wListed : l.2.1 ∈ ratesInRow es ps p := List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨q,(actual_mem.mp (List.erase_subset hq)).1,weight⟩)
  let repair := ps.filter fun q => (q != p) && ((bias es p q == l.2.1) != l.1.contains q)
  have repairSub : repair ⊆ Match.neighbours es l ps p := by
    intro q hq
    obtain ⟨mem,bad⟩ := List.mem_filter.mp hq
    obtain ⟨apart,wrong⟩ := Bool.and_eq_true_iff.mp bad
    refine neighbour_mem.mpr ⟨mem,by simpa using apart,?_⟩
    intro good
    have expected : (rate l p q == l.2.1) = l.1.contains q := by
      rw [pRate]
      cases l.1.contains q with
      | false => exact Bool.eq_false_iff.mpr (fun yes => distinguishes (beq_iff_eq.mp yes).symm)
      | true => exact beq_self_eq_true _
    simp only [good,expected,bne_self_eq_false] at wrong
    cases wrong
  have fewRepairs := ((nd.filter _ : repair.Nodup).length_le_of_subset repairSub).trans (h p source)
  have listed := short_complete (List.filter_sublist.subset : repair ⊆ ps) fewRepairs
  let found := classify es ps p l.2.1 repair
  have hit : found ∈ largeSides d es ps := List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨p,source,List.mem_flatMap.mpr
      ⟨l.2.1,wListed,List.mem_map.mpr ⟨repair,listed,rfl⟩⟩⟩)
  refine ⟨found,List.mem_append_right _ hit,l.2,same_side nd h ?_⟩
  intro q mem
  by_cases isAnchor : q = p
  · subst q
    rw [own]
    exact List.contains_iff_mem.mpr (by simp [found,classify,source])
  have corrected : repair.contains q = ((bias es p q == l.2.1) != l.1.contains q) := by
    apply Bool.eq_iff_iff.mpr
    simp [repair,mem,isAnchor]
  have cancel (x y : Bool) : (x ^^ (x != y)) = y := by cases x <;> cases y <;> decide
  have vote : ((q == p) || ((bias es p q == l.2.1) ^^ repair.contains q)) = l.1.contains q := by
    have no : (q == p) = false := Bool.eq_false_iff.mpr (fun h => isAnchor (beq_iff_eq.mp h))
    rw [no,corrected,Bool.false_or,cancel]
  apply Bool.eq_iff_iff.mpr
  simp only [found,classify,List.contains_iff_mem,List.mem_filter,vote,mem,true_and]

theorem sides_complete {d : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (nd : ps.Nodup) (h : BoundedDegree d es ps l) :
    ∃ side ∈ short (d+1) ps ++ largeSides d es ps, ∃ rs, BoundedDegree d es ps (side,rs) := by
  by_cases leftSmall : (actual ps l).length ≤ d+1
  · exact small_covers nd h leftSmall
  let other := Match.complement ps l
  have alt : BoundedDegree d es ps other := by
    apply degree_transfer nd h
    intro p hp q hq _ good
    rwa [Match.complement_rates l hp hq]
  by_cases rightSmall : (actual ps other).length ≤ d+1
  · exact small_covers nd alt rightSmall
  by_cases left : l.2.1 ≠ l.2.2.2
  · exact anchor_row_covers nd h (by omega) left
  by_cases right : l.2.2.1 ≠ l.2.2.2
  · exact anchor_row_covers nd alt (by omega) right
  have h₁ := not_ne_iff.mp left
  have h₂ := not_ne_iff.mp right
  refine ⟨[],List.mem_append_left _ (short_complete (by simp) (by simp)),(l.2.2.2,l.2.2.2,l.2.2.2),?_⟩
  apply degree_transfer nd h
  intro p _ q _ _ good
  simpa [rate,h₁,h₂] using good

def rateBank (es : List Coupling) (ps : List Key) : List Int :=
  (0 :: ps.flatMap fun p => ps.map (bias es p)).eraseDups

def rates (bank : List Int) : List Rates :=
  bank.flatMap fun a => bank.flatMap fun b => bank.map fun c => (a,b,c)

private theorem bank_mem {es : List Coupling} {ps : List Key} {p q : Key} (hp : p ∈ ps) (hq : q ∈ ps) :
    bias es p q ∈ rateBank es ps :=
  List.mem_eraseDups.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨p,hp,List.mem_map_of_mem hq⟩))

theorem rates_complete {d : Nat} {es : List Coupling} {ps side : List Key} {rs : Rates}
    (nd : ps.Nodup) (h : BoundedDegree d es ps (side,rs)) :
    ∃ r ∈ rates (rateBank es ps), BoundedDegree d es ps (side,r) := by
  let bank := rateBank es ps
  let pick (w : Int) := Match.retain bank w
  have inBank (w : Int) : pick w ∈ bank := by
    have zero : 0 ∈ bank := List.mem_eraseDups.mpr List.mem_cons_self
    by_cases present : w ∈ bank <;> simp [pick,Match.retain,present,zero]
  refine ⟨(pick rs.1,pick rs.2.1,pick rs.2.2),List.mem_flatMap.mpr
    ⟨_,inBank _,List.mem_flatMap.mpr ⟨_,inBank _,List.mem_map.mpr ⟨_,inBank _,rfl⟩⟩⟩,?_⟩
  apply degree_transfer nd h
  intro p hp q hq _ good
  have recode : rate (side,(pick rs.1,pick rs.2.1,pick rs.2.2)) p q =
      pick (rate (side,rs) p q) := by
    unfold rate
    cases side.contains p <;> cases side.contains q <;> rfl
  rw [recode,← good]
  have seen : bias es p q ∈ bank := bank_mem hp hq
  simp [pick,Match.retain,seen]

def trySide (d : Nat) (es : List Coupling) (ps : List Key) (bank : List Rates) (side : List Key) :
    Option Layout :=
  (bank.find? (fun r => degreeCheck d es ps (side,r))).map (side,·)

def firstLayout (d : Nat) (es : List Coupling) (ps : List Key) (bank : List Rates)
    (sides : List (List Key)) : Option Layout :=
  sides.findSome? (trySide d es ps bank)

def discover (d : Nat) (es : List Coupling) (ps : List Key) : Option Layout :=
  let bank := rates (rateBank es ps)
  let small := firstLayout d es ps bank (short (d+1) ps)
  if small.isSome then small else firstLayout d es ps bank (largeSides d es ps)

private theorem first_sound {d : Nat} {es : List Coupling} {ps : List Key} {bank : List Rates}
    {sides : List (List Key)} {l : Layout} (h : firstLayout d es ps bank sides = some l) :
    BoundedDegree d es ps l := by
  obtain ⟨_,side,_,_,chosen,_⟩ := List.findSome?_eq_some_iff.mp h
  unfold trySide at chosen
  cases hit : bank.find? (fun r => degreeCheck d es ps (side,r)) with
  | none => simp [hit] at chosen
  | some r =>
    have e : (side,r) = l := by simpa only [hit,Option.map_some,Option.some.injEq] using chosen
    subst l
    exact (degree_check_iff ..).mp (List.find?_some (p := fun r => degreeCheck d es ps (side,r)) hit)

theorem discover_sound {d : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (h : discover d es ps = some l) : BoundedDegree d es ps l := by
  dsimp only [discover] at h
  split at h <;> exact first_sound h

private theorem first_complete {d : Nat} {es : List Coupling} {ps : List Key} {bank : List Rates}
    {sides : List (List Key)} {side : List Key} {r : Rates}
    (hs : side ∈ sides) (hr : r ∈ bank) (h : BoundedDegree d es ps (side,r)) :
    ∃ l, firstLayout d es ps bank sides = some l := by
  cases out : firstLayout d es ps bank sides with
  | some l => exact ⟨l,rfl⟩
  | none =>
    have rejected := List.findSome?_eq_none_iff.mp out side hs
    unfold trySide at rejected
    have miss : bank.find? (fun r => degreeCheck d es ps (side,r)) = none := by
      cases b : bank.find? (fun r => degreeCheck d es ps (side,r)) <;> simp [b] at rejected ⊢
    have notGood := List.find?_eq_none.mp miss r hr
    simp [(degree_check_iff ..).mpr h] at notGood

theorem discover_complete {d : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (nd : ps.Nodup) (h : BoundedDegree d es ps l) : ∃ target, discover d es ps = some target := by
  obtain ⟨side,seen,r,good⟩ := sides_complete nd h
  obtain ⟨v,listed,kept⟩ := rates_complete nd good
  cases early : firstLayout d es ps (rates (rateBank es ps)) (short (d+1) ps) with
  | some l => exact ⟨l,by simp [discover,early]⟩
  | none =>
    rcases List.mem_append.mp seen with small | large
    · obtain ⟨out,hit⟩ := first_complete small listed kept
      rw [early] at hit
      cases hit
    · obtain ⟨out,hit⟩ := first_complete large listed kept
      exact ⟨out,by simp [discover,early,hit]⟩

#print axioms short_complete
#print axioms sides_complete
#print axioms rates_complete
#print axioms discover_sound
#print axioms discover_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
