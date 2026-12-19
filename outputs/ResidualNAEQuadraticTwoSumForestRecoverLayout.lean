import ResidualNAEQuadraticTwoSumForestPeelGeometry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Sparse (adjacency adjacency_symmetric rateBank rates ratesInRow short short_complete)

set_option maxHeartbeats 1900000

def vote (es : List Coupling) (a b p : Key) (w : Int) : Bool :=
  (bias es a p == w) && (bias es b p == w)

def rawSide (es : List Coupling) (ps : List Key) (a b : Key) (w : Int) : List Key :=
  ps.filter fun p => vote es a b p w

def retag (ps : List Key) (a b : Key) (base flips : List Key) : List Key :=
  ps.filter fun p => ((p == a) || (p == b)) || (base.contains p ^^ flips.contains p)

def recoverSide (es : List Coupling) (ps : List Key) (a b : Key) (w : Int) (flips : List Key) : List Key :=
  retag ps a b (rawSide es ps a b w) flips

def pairVariants (es : List Coupling) (ps : List Key) (flips : List (List Key)) (a b : Key) (w : Int) : List (List Key) :=
  let base := rawSide es ps a b w
  flips.map (retag ps a b base)

def anchorVariants (es : List Coupling) (ps : List Key) (flips : List (List Key)) (a : Key) : List (List Key) :=
  (ratesInRow es ps a).flatMap fun w =>
    (ps.filter (· != a)).flatMap fun b => pairVariants es ps flips a b w

def largeSides (es : List Coupling) (ps : List Key) : List (List Key) :=
  let flips := short 3 ps
  (ps.flatMap (anchorVariants es ps flips)).eraseDups

def sideChoices (es : List Coupling) (ps : List Key) : List (List Key) := short 2 ps ++ largeSides es ps

def HasForest (es : List Coupling) (ps : List Key) (l : Layout) : Prop := Peelable (adjacency es l) ps

theorem transfer {es : List Coupling} {ps : List Key} {a b : Layout} (h : HasForest es ps a)
    (ok : ∀ p ∈ ps, ∀ q ∈ ps, q ≠ p → bias es p q = rate a p q → bias es p q = rate b p q) :
    HasForest es ps b := by
  apply peelable_mono h
  intro p hp q hq ne edge
  simp only [adjacency,Bool.and_eq_true,bne_iff_ne] at edge ⊢
  exact ⟨ne,fun good => edge.2 (ok p hp q hq ne good)⟩

private def actual (ps : List Key) (l : Layout) : List Key := ps.filter l.1.contains

private theorem label {ps : List Key} {l : Layout} {p : Key} (hp : p ∈ actual ps l) : l.1.contains p = true :=
  (List.mem_filter.mp hp).2

private theorem relabel {es : List Coupling} {ps side : List Key} {l : Layout}
    (h : HasForest es ps l) (same : ∀ p ∈ ps, side.contains p = l.1.contains p) : HasForest es ps (side,l.2) := by
  apply transfer h
  intro p hp q hq _ good
  have r : rate (side,l.2) p q = rate l p q := by
    change (if side.contains p then if side.contains q then l.2.1 else l.2.2.2
      else if side.contains q then l.2.2.2 else l.2.2.1) = _
    rw [same p hp,same q hq]
    rfl
  exact good.trans r.symm

private theorem short_side {es : List Coupling} {ps : List Key} {l : Layout}
    (h : HasForest es ps l) (size : (actual ps l).length ≤ 2) :
    ∃ s ∈ sideChoices es ps, ∃ rs, HasForest es ps (s,rs) := by
  refine ⟨actual ps l,List.mem_append_left _ (short_complete List.filter_sublist.subset size),l.2,relabel h ?_⟩
  intro p hp
  apply Bool.eq_iff_iff.mpr
  simp [actual,hp]

private theorem length_one {ps : List Key} (nd : ps.Nodup)
    (same : ∀ x ∈ ps, ∀ y ∈ ps, x = y) : ps.length ≤ 1 := by
  cases ps with
  | nil => simp
  | cons p ps =>
    cases ps with
    | nil => simp
    | cons q qs =>
      have eq := same p List.mem_cons_self q (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ((List.nodup_cons.mp nd).1 (eq ▸ List.mem_cons_self)).elim

private theorem root_rate {l : Layout} {a p : Key} (owns : l.1.contains a = true) :
    rate l a p = if l.1.contains p then l.2.1 else l.2.2.2 := by simp only [rate,owns,ite_true]

private theorem visible {es : List Coupling} {ps : List Key} {l : Layout} {a : Key}
    (nd : ps.Nodup) (many : 2 < (actual ps l).length) (ha : a ∈ actual ps l)
    (tip : Tip (adjacency es l) (actual ps l) a) : l.2.1 ∈ ratesInRow es ps a := by
  let side := actual ps l
  have unique : side.Nodup := nd.filter _
  have hit : ∃ p ∈ side.erase a, bias es a p = l.2.1 := by
    by_contra none
    have incl : side.erase a ⊆ neighbours (adjacency es l) side a := by
      intro p hp
      have belongs := List.erase_subset hp
      have ne : p ≠ a := fun eq => unique.not_mem_erase (eq ▸ hp)
      refine mem_neighbours.mpr ⟨belongs,ne,?_⟩
      simp only [adjacency,Bool.and_eq_true,bne_iff_ne,root_rate (label ha),label belongs,ite_true]
      exact ⟨ne,fun equal => none ⟨p,hp,equal⟩⟩
    have small := ((unique.erase a).length_le_of_subset incl).trans tip
    rw [List.length_erase_of_mem ha] at small
    have small' : side.length-1 ≤ 1 := small
    have enough : 2 < side.length := many
    omega
  obtain ⟨p,hp,eq⟩ := hit
  exact List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨p,List.filter_sublist.subset (List.erase_subset hp),eq⟩)

private theorem corrected_side {es : List Coupling} {ps : List Key} {l : Layout} {a b : Key}
    (sym : RootDebit.symmetricBias es ps = true) (nd : ps.Nodup) (fit : HasForest es ps l)
    (ha : a ∈ actual ps l) (hb : b ∈ actual ps l) (ab : a ≠ b)
    (ta : Tip (adjacency es l) (actual ps l) a) (tb : Tip (adjacency es l) (actual ps l) b)
    (diff : l.2.1 ≠ l.2.2.2) :
    ∃ flips ∈ short 3 ps, ∀ p ∈ ps, (recoverSide es ps a b l.2.1 flips).contains p = l.1.contains p := by
  let g := adjacency es l
  let side := actual ps l
  let changed (p : Key) := ((p != a) && (p != b)) && (vote es a b p l.2.1 != l.1.contains p)
  let changes := ps.filter changed
  let inside := changes.filter l.1.contains
  let outside := changes.filter fun p => !(l.1.contains p)
  have describe {p : Key} (h : p ∈ changes) : p ∈ ps ∧ p ≠ a ∧ p ≠ b ∧
      vote es a b p l.2.1 ≠ l.1.contains p := by simpa [changes,changed,and_assoc] using h
  have inner : inside ⊆ neighbours g side a ++ neighbours g side b := by
    intro p hp
    obtain ⟨used,own⟩ := List.mem_filter.mp hp
    obtain ⟨glob,na,nb,wrong⟩ := describe used
    have member : p ∈ side := List.mem_filter.mpr ⟨glob,own⟩
    have all : ¬ (bias es a p = l.2.1 ∧ bias es b p = l.2.1) := by
      intro eq
      exact wrong (by rw [own]; simp only [vote,eq.1,eq.2,beq_self_eq_true,Bool.true_and])
    have edge (u : Key) (ne : p ≠ u) (hu : u ∈ side) (miss : bias es u p ≠ l.2.1) :
        p ∈ neighbours g side u := by
      apply mem_neighbours.mpr
      refine ⟨member,ne,?_⟩
      simp only [g,adjacency,Bool.and_eq_true,bne_iff_ne,root_rate (label hu),own,ite_true]
      exact ⟨ne,miss⟩
    by_cases left : bias es a p = l.2.1
    · exact List.mem_append_right _ (edge b nb hb (fun right => all ⟨left,right⟩))
    · exact List.mem_append_left _ (edge a na ha left)
  have nInside : inside.length ≤ 2 := by
    have size := ((nd.filter _).filter _).length_le_of_subset inner
    change inside.length ≤ (neighbours g side a ++ neighbours g side b).length at size
    change (neighbours g side a).length ≤ 1 at ta
    change (neighbours g side b).length ≤ 1 at tb
    rw [List.length_append] at size
    omega
  have ext {p : Key} (hp : p ∈ outside) : p ∈ ps ∧ p ≠ a ∧ p ≠ b ∧ g a p = true ∧ g b p = true := by
    obtain ⟨used,nonmember⟩ := List.mem_filter.mp hp
    obtain ⟨glob,na,nb,wrong⟩ := describe used
    have no : l.1.contains p = false := by simpa using nonmember
    have on : vote es a b p l.2.1 = true := by
      cases eq : vote es a b p l.2.1 with
      | false => exact (wrong (eq.trans no.symm)).elim
      | true => rfl
    unfold vote at on
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp on
    refine ⟨glob,na,nb,?_,?_⟩
    · simp only [g,adjacency,Bool.and_eq_true,bne_iff_ne,root_rate (label ha),no,beq_iff_eq.mp left]
      exact ⟨na,diff⟩
    · simp only [g,adjacency,Bool.and_eq_true,bne_iff_ne,root_rate (label hb),no,beq_iff_eq.mp right]
      exact ⟨nb,diff⟩
  have nOutside : outside.length ≤ 1 := by
    apply length_one ((nd.filter _).filter _)
    intro p hp q hq
    obtain ⟨mp,np,op,ap,bp⟩ := ext hp
    obtain ⟨mq,nq,oq,aq,bq⟩ := ext hq
    exact no_shared_pair (adjacency_symmetric sym) nd fit (List.filter_sublist.subset ha)
      (List.filter_sublist.subset hb) mp mq ab np.symm nq.symm op.symm oq.symm ap aq bp bq
  have count := List.length_eq_length_filter_add (l := changes) l.1.contains
  change changes.length = inside.length+outside.length at count
  refine ⟨changes,short_complete List.filter_sublist.subset (by omega),?_⟩
  intro p hp
  have clean (x y : Bool) : (x ^^ (x != y)) = y := by cases x <;> cases y <;> decide
  have held (q : Key) (hq : q ∈ ps) (na : q ≠ a) (nb : q ≠ b) :
      changes.contains q = (vote es a b q l.2.1 != l.1.contains q) := by
    apply Bool.eq_iff_iff.mpr
    simp [changes,changed,hq,na,nb]
  have raw : (rawSide es ps a b l.2.1).contains p = vote es a b p l.2.1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [rawSide,List.contains_iff_mem,List.mem_filter,hp,true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [recoverSide,retag,List.contains_iff_mem,List.mem_filter,hp,true_and]
  by_cases pa : p = a
  · subst p
    simp [List.contains_iff_mem.mp (label ha)]
  by_cases pb : p = b
  · subst p
    simp [List.contains_iff_mem.mp (label hb)]
  have ea : (p == a) = false := Bool.eq_false_iff.mpr (fun h => pa (beq_iff_eq.mp h))
  have eb : (p == b) = false := Bool.eq_false_iff.mpr (fun h => pb (beq_iff_eq.mp h))
  rw [ea,eb,Bool.false_or,Bool.false_or,raw,held p hp pa pb,clean]
  exact List.contains_iff_mem

private theorem large_side {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : RootDebit.symmetricBias es ps = true) (nd : ps.Nodup) (fit : HasForest es ps l)
    (size : 2 < (actual ps l).length) (different : l.2.1 ≠ l.2.2.2) :
    ∃ s ∈ sideChoices es ps, ∃ rs, HasForest es ps (s,rs) := by
  let g := adjacency es l
  let side := actual ps l
  have sym' : Sparse.SymmetricOn g side := fun p hp q hq =>
    adjacency_symmetric sym p (List.filter_sublist.subset hp) q (List.filter_sublist.subset hq)
  have enough : 2 ≤ side.length := by change 2 ≤ (actual ps l).length; omega
  obtain ⟨a,ha,b,hb,ab,ta,tb⟩ := peelable_two_tips sym' (nd.filter _) (peelable_filter fit l.1.contains) enough
  obtain ⟨flips,listed,agrees⟩ := corrected_side sym nd fit ha hb ab ta tb different
  have aIn : a ∈ ps := List.filter_sublist.subset ha
  have bIn : b ∈ ps := List.filter_sublist.subset hb
  have bank := visible nd size ha ta
  have made : recoverSide es ps a b l.2.1 flips ∈ largeSides es ps := List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨a,aIn,List.mem_flatMap.mpr ⟨l.2.1,bank,List.mem_flatMap.mpr
      ⟨b,List.mem_filter.mpr ⟨bIn,bne_iff_ne.mpr ab.symm⟩,List.mem_map_of_mem listed⟩⟩⟩)
  exact ⟨_,List.mem_append_right _ made,l.2,relabel fit agrees⟩

theorem sides_complete {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : RootDebit.symmetricBias es ps = true) (nd : ps.Nodup) (fit : HasForest es ps l) :
    ∃ s ∈ sideChoices es ps, ∃ rs, HasForest es ps (s,rs) := by
  by_cases small : (actual ps l).length ≤ 2
  · exact short_side fit small
  let other := Match.complement ps l
  have alt : HasForest es ps other := transfer fit (fun p hp q hq _ h => by rwa [Match.complement_rates l hp hq])
  by_cases less : (actual ps other).length ≤ 2
  · exact short_side alt less
  by_cases first : l.2.1 ≠ l.2.2.2
  · exact large_side sym nd fit (by omega) first
  by_cases second : l.2.2.1 ≠ l.2.2.2
  · exact large_side sym nd alt (by omega) second
  have ea := not_ne_iff.mp first
  have eb := not_ne_iff.mp second
  refine ⟨[],List.mem_append_left _ (short_complete (by simp) (by decide)),(l.2.2.2,l.2.2.2,l.2.2.2),?_⟩
  exact transfer fit (fun p _ q _ _ h => by simpa [rate,ea,eb] using h)

theorem rates_complete {es : List Coupling} {ps side : List Key} {rs : Rates}
    (fit : HasForest es ps (side,rs)) : ∃ r ∈ Sparse.rates (rateBank es ps), HasForest es ps (side,r) := by
  let bank := rateBank es ps
  let keep (w : Int) := Match.retain bank w
  have inBank (w : Int) : keep w ∈ bank := by
    have zero : 0 ∈ bank := List.mem_eraseDups.mpr List.mem_cons_self
    by_cases seen : w ∈ bank <;> simp [keep,Match.retain,seen,zero]
  refine ⟨(keep rs.1,keep rs.2.1,keep rs.2.2),List.mem_flatMap.mpr
    ⟨_,inBank _,List.mem_flatMap.mpr ⟨_,inBank _,List.mem_map.mpr ⟨_,inBank _,rfl⟩⟩⟩,?_⟩
  apply transfer fit
  intro p hp q hq _ agree
  have recode : rate (side,(keep rs.1,keep rs.2.1,keep rs.2.2)) p q = keep (rate (side,rs) p q) := by
    unfold rate
    cases side.contains p <;> cases side.contains q <;> rfl
  rw [recode,← agree]
  have seen : bias es p q ∈ bank := List.mem_eraseDups.mpr
    (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem hq⟩))
  simp [keep,Match.retain,seen]

#print axioms sides_complete
#print axioms rates_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
