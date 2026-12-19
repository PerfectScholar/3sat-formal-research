import ResidualLinearTwoPinHall
import ResidualLinearTwoPinSharp
import ResidualCommonBoundaryPacketPairConsequences
import ResidualAffineDenialOrbitLinearUnitNative
import ResidualCoveredPivotLinear

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.LocalHallBarrier

open Cslib.Logic.PL Finset
open DistinctSupports (support support_mem)
open CanonicalResidual.LinearTwoPinMinimum (Rows Linear alphabet)
open scoped BigOperators

set_option maxHeartbeats 1500000

/-- Every nonempty subfamily of the stated size has enough spare names to exclude the pins. -/
def LocalSlack (f : Rows) (window pins : Nat) : Prop :=
  ∀ s ⊆ f, s.Nonempty → s.card ≤ window → s.card + pins ≤ (alphabet s).card

abbrev SatisfiesRows := CanonicalResidual.LinearTwoPinMinimum.Holds

def MatchingAfter (s : Rows) (pinned : Finset Nat) : Prop :=
  ∃ pick : s → Nat, Function.Injective pick ∧ ∀ r : s, pick r ∈ support r.1 \ pinned

theorem matching_avoiding {f s : Rows} {window count : Nat} (enough : LocalSlack f window count)
    (used : s ⊆ f) (small : s.card ≤ window) {pinned : Finset Nat} (budget : pinned.card ≤ count) :
    MatchingAfter s pinned := by
  classical
  have hall (t : Finset s) : t.card ≤ (t.biUnion fun r => support r.1 \ pinned).card := by
    by_cases empty : t = ∅
    · simp [empty]
    let rows := t.image Subtype.val
    have inS : rows ⊆ s := by
      intro r hr
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hr
      exact x.property
    have nonempty : rows.Nonempty :=
      (Finset.nonempty_iff_ne_empty.mpr empty).image _
    have countRows : rows.card = t.card := Finset.card_image_of_injective _ Subtype.val_injective
    have offers : t.biUnion (fun r => support r.1 \ pinned) = alphabet rows \ pinned := by
      ext v
      simp only [alphabet,Finset.mem_biUnion,Finset.mem_sdiff,rows,Finset.mem_image]
      constructor
      · rintro ⟨x,hx,hv,off⟩
        exact ⟨⟨x.1,⟨x,hx,rfl⟩,hv⟩,off⟩
      · rintro ⟨⟨_,⟨x,hx,rfl⟩,hv⟩,off⟩
        exact ⟨x,hx,hv,off⟩
    have space := enough rows (inS.trans used) nonempty ((Finset.card_le_card inS).trans small)
    have removed := Finset.card_le_card_sdiff_add_card (s := alphabet rows) (t := pinned)
    rw [offers]
    omega
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective (fun r : s => support r.1 \ pinned)).mp hall

theorem extend_avoiding {f s : Rows} {window count : Nat} (enough : LocalSlack f window count)
    (used : s ⊆ f) (small : s.card ≤ window) {pinned : Finset Nat} (budget : pinned.card ≤ count)
    (initial : Nat → Bool) :
    ∃ a, SatisfiesRows a s ∧ ∀ v ∈ pinned, a v = initial v := by
  obtain ⟨pick,injective,allowed⟩ := matching_avoiding enough used small budget
  obtain ⟨a,valid,keeps⟩ := CanonicalResidual.LinearTwoPinMinimum.assign_distinct pick injective
    (fun r => (Finset.mem_sdiff.mp (allowed r)).1) initial
  refine ⟨a,valid,fun v hv => keeps v ?_⟩
  rintro ⟨r,rfl⟩
  exact (Finset.mem_sdiff.mp (allowed r)).2 hv

theorem preserve_clause {f s : Rows} {window count : Nat} (enough : LocalSlack f window count)
    (used : s ⊆ f) (small : s.card ≤ window) (r : Clause Nat) (size : (support r).card ≤ count)
    (initial : Nat → Bool) :
    ∃ a, SatisfiesRows a s ∧ r.eval a = r.eval initial := by
  obtain ⟨a,valid,keeps⟩ := extend_avoiding enough used small size initial
  exact ⟨a,valid,Clause.eval_congr (fun l hr => keeps l.1 (support_mem.mpr ⟨l,hr,rfl⟩))⟩

theorem no_new_clause {f s : Rows} {window count : Nat} (enough : LocalSlack f window count)
    (used : s ⊆ f) (small : s.card ≤ window) (r : Clause Nat) (size : (support r).card ≤ count) :
    (∀ a, SatisfiesRows a s → r.eval a = true) ↔ ∀ a, r.eval a = true := by
  refine ⟨fun forced a => ?_,fun valid a _ => valid a⟩
  obtain ⟨b,holds,keeps⟩ := preserve_clause enough used small r size a
  exact keeps.symm.trans (forced b holds)

private theorem alphabet_mem {s : Rows} {r : Clause Nat} (hr : r ∈ s) :
    support r ⊆ alphabet s := fun _ hv => Finset.mem_biUnion.mpr ⟨r,hr,hv⟩

theorem slack_iff_matchings (f : Rows) :
    LocalSlack f f.card 2 ↔
      ∀ pinned ⊆ alphabet f, pinned.card ≤ 2 → MatchingAfter f pinned := by
  classical
  constructor
  · exact fun h _ _ cap => matching_avoiding h Subset.rfl le_rfl cap
  · intro covers s hs live _
    let count := min 2 (alphabet s).card
    obtain ⟨pinned,inside,size⟩ := Finset.exists_subset_card_eq
      (show count ≤ (alphabet s).card from Nat.min_le_right ..)
    have allNames : alphabet s ⊆ alphabet f := by
      intro v hv
      obtain ⟨r,hr,named⟩ := Finset.mem_biUnion.mp hv
      exact alphabet_mem (hs hr) named
    have cap : pinned.card ≤ 2 := size.trans_le (Nat.min_le_left ..)
    obtain ⟨pick,inj,available⟩ := covers _ (inside.trans allNames) cap
    let select (r : s) := pick ⟨r.1,hs r.2⟩
    have oneEach : Function.Injective select := fun x y eq => Subtype.ext
      (congrArg (fun r : f => r.1) (inj eq))
    let image := s.attach.image select
    have card : image.card = s.card := by
      rw [Finset.card_image_of_injective _ oneEach,Finset.card_attach]
    have fits : image ⊆ alphabet s \ pinned := by
      intro v hv
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hv
      have ⟨allowed,away⟩ := Finset.mem_sdiff.mp (available ⟨r.1,hs r.2⟩)
      exact Finset.mem_sdiff.mpr ⟨alphabet_mem r.2 allowed,away⟩
    have bound := Finset.card_le_card fits
    have budget := Finset.card_sdiff_add_card_eq_card inside
    have positive := Finset.card_pos.mpr live
    rw [card] at bound
    dsimp [count] at size
    omega

private def incident (s : Rows) (v : Nat) : Rows := s.filter fun r => v ∈ support r

private theorem neighbor_capacity {s : Rows} (linear : Linear s)
    (shape : ∀ r ∈ s, (support r).card = 3) {v : Nat} (named : v ∈ alphabet s) :
    2 * (incident s v).card ≤ (alphabet s).card - 1 := by
  classical
  let neighbors (r : Clause Nat) := (support r).erase v
  have disjoint : (incident s v : Set (Clause Nat)).PairwiseDisjoint neighbors := by
    intro r hr d hd diff
    obtain ⟨rMem,rv⟩ := Finset.mem_filter.mp hr
    obtain ⟨dMem,dv⟩ := Finset.mem_filter.mp hd
    apply Finset.disjoint_left.mpr
    intro w wr wd
    obtain ⟨apart,fromR⟩ := Finset.mem_erase.mp wr
    have fromD := (Finset.mem_erase.mp wd).2
    have common : ({v,w} : Finset Nat) ⊆ support r ∩ support d := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_inter.mpr ⟨rv,dv⟩
      · obtain rfl := Finset.mem_singleton.mp hx
        exact Finset.mem_inter.mpr ⟨fromR,fromD⟩
    have big := Finset.card_le_card common
    have small := linear r rMem d dMem diff
    have card : ({v,w} : Finset Nat).card = 2 := by simp [Ne.symm apart]
    omega
  have within : (incident s v).biUnion neighbors ⊆ (alphabet s).erase v := by
    intro w used
    obtain ⟨r,hr,member⟩ := Finset.mem_biUnion.mp used
    obtain ⟨apart,supports⟩ := Finset.mem_erase.mp member
    exact Finset.mem_erase.mpr ⟨apart,alphabet_mem (Finset.mem_filter.mp hr).1 supports⟩
  have bound := Finset.card_le_card within
  have each : ∀ r ∈ incident s v, (neighbors r).card = 2 := by
    intro r used
    obtain ⟨mem,has⟩ := Finset.mem_filter.mp used
    simp [neighbors,Finset.card_erase_of_mem has,shape r mem]
  rw [Finset.card_biUnion disjoint,Finset.sum_congr rfl each,Finset.card_erase_of_mem named] at bound
  simpa [Nat.mul_comm] using bound

private theorem incidence_count {s : Rows} (shape : ∀ r ∈ s, (support r).card = 3) :
    ∑ v ∈ alphabet s, (incident s v).card = 3 * s.card := by
  classical
  calc
    ∑ v ∈ alphabet s, (incident s v).card =
        ∑ v ∈ alphabet s, ∑ r ∈ s, if v ∈ support r then 1 else 0 := by
      simp only [incident,Finset.card_filter]
    _ = ∑ r ∈ s, ∑ v ∈ alphabet s, if v ∈ support r then 1 else 0 := Finset.sum_comm
    _ = ∑ _ ∈ s, 3 := by
      refine Finset.sum_congr rfl ?_
      intro r hr
      rw [← Finset.card_filter]
      have same : (alphabet s).filter (· ∈ support r) = support r := by
        ext v
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun h => Finset.mem_filter.mpr ⟨alphabet_mem hr h,h⟩⟩
      rw [same,shape r hr]
    _ = 3 * s.card := by simp [Nat.mul_comm]

theorem small_linear_slack {s : Rows} (linear : Linear s)
    (shape : ∀ r ∈ s, (support r).card = 3) (live : s.Nonempty) (few : s.card ≤ 5) :
    s.card + 2 ≤ (alphabet s).card := by
  by_contra! less
  have nonempty := Finset.card_pos.mpr live
  have n6 : (alphabet s).card ≤ 6 := by omega
  have sumBound : ∑ v ∈ alphabet s, (incident s v).card ≤ ∑ _ ∈ alphabet s, 2 := by
    apply Finset.sum_le_sum
    intro v named
    have limit := neighbor_capacity linear shape named
    omega
  rw [incidence_count shape] at sumBound
  have incidence : 3 * s.card ≤ 2 * (alphabet s).card := by simpa [Nat.mul_comm] using sumBound
  have only : s.card ≤ 2 := by omega
  have lower : 3 ≤ (alphabet s).card := by
    obtain ⟨r,hr⟩ := live
    simpa only [shape r hr] using Finset.card_le_card (alphabet_mem hr)
  have price := CanonicalResidual.LinearTwoPinMinimum.pair_charge linear (fun r hr => by simp [shape r hr])
  have all3 : CanonicalResidual.LinearTwoPinMinimum.triples s = s :=
    Finset.filter_eq_self.mpr shape
  rw [all3] at price
  have equal : (alphabet s).card = 3 := by omega
  rw [equal] at price
  norm_num at price
  omega

theorem linear_five_local_slack {f : Rows} (linear : Linear f)
    (shape : ∀ r ∈ f, (support r).card = 3) : LocalSlack f 5 2 := by
  intro s hs live few
  exact small_linear_slack (fun r hr d hd => linear r (hs hr) d (hs hd))
    (fun r hr => shape r (hs hr)) live few

theorem no_binary_from_five {f s : Rows} (linear : Linear f)
    (shape : ∀ r ∈ f, (support r).card = 3) (used : s ⊆ f) (few : s.card ≤ 5)
    (r : Clause Nat) (thin : r.length ≤ 2) :
    (∀ a, SatisfiesRows a s → r.eval a = true) ↔ ∀ a, r.eval a = true := by
  have size : (support r).card ≤ r.length := by
    simpa [support] using (List.toFinset_card_le (r.map Prod.fst))
  exact no_new_clause (linear_five_local_slack linear shape) used few r (size.trans thin)

open PacketConsequenceClosure (splitClause splitSource)

private theorem source_width {f : CNF Nat} (shape : f.IsExactThreeDistinct) (r : Clause Nat)
    (hr : r ∈ f) : r.length ≤ 3 := by
  obtain ⟨l,m,n,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (shape r hr)
  simp

private theorem source_support {f : CNF Nat} (shape : f.IsExactThreeDistinct) (r : Clause Nat)
    (hr : r ∈ f.toFinset) : (support r).card = 3 := by
  obtain ⟨l,m,n,rfl,lo,hi,apart⟩ := Clause.isExactThreeDistinct_iff.mp (shape r (List.mem_toFinset.mp hr))
  rcases l with ⟨l,p⟩
  rcases m with ⟨m,q⟩
  rcases n with ⟨n,t⟩
  rw [DistinctSupports.support_triple]
  simp [lo,hi,apart]

private theorem split_fits {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    PacketSharing.fits (splitSource f) = true := by
  refine (PacketSharing.fits_iff ..).mpr ⟨by simp [PacketSharing.Binary,splitSource],?_⟩
  intro g used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  have limit := source_width shape r hr
  simp [PacketSharing.Binary,splitClause]
  omega

private theorem pays_split (r : Clause Nat) (a : Nat → Bool) :
    PacketPairConsequences.Pays (splitClause r) a ↔ r.eval a = true := by
  have same := PacketConsequenceClosure.splitSource_exact [r] a
  simpa [splitSource,PacketSharing.Independent,PacketPairConsequences.Pays] using same

theorem no_pair_learning {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : Linear f.toFinset) :
    PacketPairConsequences.learned (splitSource f) = [] := by
  classical
  by_contra nonempty
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nonempty
  have small := split_fits shape
  obtain ⟨candidate,⟨a,_,off⟩,g,hg,h,hh,forced⟩ :=
    (PacketPairConsequences.learned_mem small).mp hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hh
  have inside : ({c,d} : Rows) ⊆ f.toFinset := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | only
    · exact List.mem_toFinset.mpr hc
    · obtain rfl := Finset.mem_singleton.mp only
      exact List.mem_toFinset.mpr hd
  have size : ({c,d} : Rows).card ≤ 5 := (DistinctSupports.card_pair c d).trans (by decide)
  have consequence : ∀ b, SatisfiesRows b {c,d} → r.eval b = true := fun b holds =>
    forced b rfl ((pays_split c b).mpr (holds c (Finset.mem_insert_self ..)))
      ((pays_split d b).mpr (holds d (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..))))
  have globalTruth := (no_binary_from_five linear (source_support shape) inside size r
    (PacketConsequences.pool_width _ r candidate)).mp consequence
  exact Bool.false_ne_true (off.symm.trans (globalTruth a))

theorem pair_then_single_stalls {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (linear : Linear f.toFinset) :
    PacketConsequenceClosure.close (PacketPairConsequences.tighten (splitSource f)) = splitSource f := by
  have unchanged : PacketPairConsequences.tighten (splitSource f) = splitSource f := by
    simp only [PacketPairConsequences.tighten,no_pair_learning shape linear,List.append_nil,Prod.eta]
  rw [unchanged,PacketConsequenceClosure.splitSource_stops_without_changes shape]

def Inference (source : CNF Nat) (limit : Nat) (base : CNF Nat) (r : Clause Nat) : Prop :=
  r.length ≤ 2 ∧ (∃ a, base.eval a = true ∧ r.eval a = false) ∧
    ∃ localRows : CNF Nat, localRows ⊆ source ∧ localRows.length ≤ limit ∧
      ∀ a, base.eval a = true → localRows.eval a = true → r.eval a = true

theorem no_six_inference {source : CNF Nat} (linear : HornPair.LinearThree source)
    {limit : Nat} (few : limit ≤ 6) (r : Clause Nat) : ¬ Inference source limit [] r := by
  rintro ⟨thin,⟨a,_,off⟩,localRows,used,length,proof⟩
  exact CanonicalResidual.LinearTwoPinMinimum.no_short_consequence_from_six_sources
    linear used (length.trans few) thin ⟨a,off⟩ (fun w model => proof w rfl model)

inductive LearnedFromEmpty (source : CNF Nat) (limit : Nat) : CNF Nat → Prop
  | start : LearnedFromEmpty source limit []
  | append {base : CNF Nat} {r : Clause Nat} :
      LearnedFromEmpty source limit base → Inference source limit base r →
        LearnedFromEmpty source limit (r :: base)

theorem no_six_sequence {source : CNF Nat} (linear : HornPair.LinearThree source)
    {limit : Nat} (few : limit ≤ 6) {base : CNF Nat} (trace : LearnedFromEmpty source limit base) :
    base = [] := by
  induction trace with
  | start => rfl
  | append _ used previous =>
    rw [previous] at used
    exact False.elim (no_six_inference linear few _ used)

open CanonicalResidual.LinearPivotUnitBinary.Controls (fixture target)

theorem seven_pivot_separates :
    Inference (fixture false) 7 [] target ∧ ¬ Inference (fixture true) 7 [] target := by
  constructor
  · exact ⟨by decide,⟨fun _ => false,rfl,rfl⟩,fixture false,List.Subset.refl _,by decide,
      fun a _ yes => CanonicalResidual.LinearPivotUnitBinary.Controls.original_entails_target a yes⟩
  · rintro ⟨_,_,rows,within,_,forced⟩
    obtain ⟨a,model,off⟩ := CanonicalResidual.LinearPivotUnitBinary.Controls.flipped_falsifies_target
    have localModel : rows.eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (within hr))
    exact Bool.false_ne_true (off.symm.trans (forced a rfl localModel))

def ProductiveArities : Set Nat :=
  {limit | ∃ source : CNF Nat, HornPair.LinearThree source ∧ ∃ r : Clause Nat, Inference source limit [] r}

theorem least_productive_arity : IsLeast ProductiveArities 7 := by
  constructor
  · exact ⟨fixture false,CanonicalResidual.LinearPivotUnitBinary.Controls.fixtures_linear false,
      target,seven_pivot_separates.1⟩
  · intro limit result
    by_contra! short
    obtain ⟨source,linear,r,step⟩ := result
    exact no_six_inference linear (by omega) r step

private def sixWindow : CNF Nat := (fixture false).tail

theorem six_window_hall_gap :
    ¬ LocalSlack sixWindow.toFinset 6 2 ∧
      ∀ (r : Clause Nat), r.length ≤ 2 → ¬ Inference sixWindow 6 [] r := by
  constructor
  · intro h
    have used : sixWindow.toFinset.Nonempty := by decide
    have size : sixWindow.toFinset.card = 6 := by decide
    have names : (alphabet sixWindow.toFinset).card = 7 := by decide
    have space := h sixWindow.toFinset Subset.rfl used size.le
    omega
  · have inside : sixWindow ⊆ fixture false := List.tail_subset _
    have whole := CanonicalResidual.LinearPivotUnitBinary.Controls.fixtures_linear false
    have shape : HornPair.LinearThree sixWindow :=
      ⟨fun r hr => whole.1 r (inside hr),fun r hr c hc => whole.2 r (inside hr) c (inside hc)⟩
    exact fun r _ => no_six_inference shape le_rfl r

open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison
  (linearTest linearTest_exact linearTest_poly)

def runSplit (f : CNF Nat) : Option Bool :=
  let p := splitSource f
  if linearTest f then PacketConsequenceClosure.run p else PacketPairConsequences.run p

theorem runSplit_eq (f : CNF Nat) : runSplit f = PacketPairConsequences.run (splitSource f) := by
  by_cases check : linearTest f = true
  · have linear := (linearTest_exact f).mp check
    have shape := CanonicalResidual.CoveredPivot.Linear.exact_three linear
    have setLinear : Linear f.toFinset := fun r hr t ht different =>
      linear.2 r (List.mem_toFinset.mp hr) t (List.mem_toFinset.mp ht) different
    have tightened : PacketPairConsequences.tighten (splitSource f) = splitSource f := by
      simp only [PacketPairConsequences.tighten,no_pair_learning shape setLinear,List.append_nil,Prod.eta]
    rw [runSplit,ite_eq_left check]
    have fit := split_fits shape
    cases outcome : PacketConsequenceClosure.run (splitSource f) <;>
      simp [PacketPairConsequences.run,fit,tightened,outcome]
  · simp [runSplit,check]

theorem runSplit_correct {f : CNF Nat} {b : Bool} (out : runSplit f = some b) :
    b = true ↔ f.Satisfiable := by
  rw [runSplit_eq] at out
  exact (PacketPairConsequences.run_correct out).trans
    (exists_congr (PacketConsequenceClosure.splitSource_exact f))

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev R := encList (encPair N B)
private abbrev C := encCNF
private abbrev G := encPair C C
private abbrev I := PacketSharing.encInput

attribute [local irreducible] ComputableInPolyTime

private theorem splitClause_poly : ComputableInPolyTime splitClause R G := by
  let one := const (encIn := R) (encOut := U) 1
  let first := cons' (listTakeWithInput id' one) (const [])
  let second := cons' (listDropWithInput id' one) (const [])
  exact first.prod second

theorem splitSource_poly : ComputableInPolyTime splitSource C I :=
  (const (encOut := C) []).prod (map splitClause_poly)

theorem runSplit_poly : ComputableInPolyTime runSplit C (encOption B) :=
  linearTest_poly.ite (PacketConsequenceClosure.run_poly.comp splitSource_poly)
    (PacketPairConsequences.run_poly.comp splitSource_poly)

#print axioms matching_avoiding
#print axioms slack_iff_matchings
#print axioms preserve_clause
#print axioms linear_five_local_slack
#print axioms no_binary_from_five
#print axioms pair_then_single_stalls
#print axioms no_six_sequence
#print axioms seven_pivot_separates
#print axioms least_productive_arity
#print axioms six_window_hall_gap
#print axioms runSplit_eq
#print axioms runSplit_correct
#print axioms runSplit_poly

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.LocalHallBarrier
