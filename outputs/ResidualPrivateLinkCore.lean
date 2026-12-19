import ResidualPrivateLinkSaturation
import ResidualSignedIncidenceCoreHardness

/-! Buffered linear instances retain every clause under companion collapse and private-link projection. -/
namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support support_mem support_mono)
open ThreeLiteralClosure (alphabet ordered in_ordered alphabet_contains)
open BoundedInputResolution (without opposite)

set_option maxHeartbeats 1300000
set_option maxRecDepth 22500

def Buffered (f : CNF Nat) : Prop :=
  ∀ v ∈ f.distinctVars, ∀ b, 2 ≤ AutarkyProfile.occurrences f (v,b)

structure Ready (f : CNF Nat) : Prop where
  linear : HornPair.LinearThree f
  unique : f.Nodup
  buffered : Buffered f

private def KeepsRows (f : CNF Nat) (u : Clause Nat → Clause Nat) : Prop :=
  ∀ r ∈ f, (u r).length = r.length ∧ ∀ l, l ∈ u r ↔ l ∈ r

private theorem mapped_support {f : CNF Nat} {u : Clause Nat → Clause Nat} (keeps : KeepsRows f u)
    {r : Clause Nat} (used : r ∈ f) : support (u r) = support r :=
  Finset.Subset.antisymm
    (support_mono (fun _ h => ((keeps r used).2 _).mp h))
    (support_mono (fun _ h => ((keeps r used).2 _).mpr h))

private theorem map_linear {f : CNF Nat} {u : Clause Nat → Clause Nat} (linear : HornPair.LinearThree f)
    (keeps : KeepsRows f u) : HornPair.LinearThree (f.map u) := by
  constructor
  · intro r used
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
    exact ⟨(keeps q hq).1.trans (linear.1 q hq).1,(mapped_support keeps hq) ▸ (linear.1 q hq).2⟩
  · intro r hr s hs diff
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    rw [mapped_support keeps ha,mapped_support keeps hb]
    exact linear.2 a ha b hb (fun same => diff (congrArg u same))

private theorem map_unique {f : CNF Nat} {u : Clause Nat → Clause Nat} (linear : HornPair.LinearThree f)
    (unique : f.Nodup) (keeps : KeepsRows f u) : (f.map u).Nodup := by
  apply List.Nodup.map_on _ unique
  intro r hr s hs same
  by_contra distinct
  have eq : support r = support s := (mapped_support keeps hr).symm.trans
    ((congrArg support same).trans (mapped_support keeps hs))
  have cap := linear.2 r hr s hs distinct
  rw [← eq,Finset.inter_self,(linear.1 r hr).2] at cap
  omega

private theorem map_occurrences {f : CNF Nat} {u : Clause Nat → Clause Nat} (keeps : KeepsRows f u)
    (l : Literal Nat) : AutarkyProfile.occurrences (f.map u) l = AutarkyProfile.occurrences f l := by
  simp only [AutarkyProfile.occurrences,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro r used
  exact Bool.eq_iff_iff.mpr (by simp only [Function.comp_apply,List.contains_iff_mem,(keeps r used).2 l])

private theorem map_buffered {f : CNF Nat} {u : Clause Nat → Clause Nat} (buffer : Buffered f)
    (keeps : KeepsRows f u) : Buffered (f.map u) := by
  intro v live b
  obtain ⟨uRow,hr,s,literal⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hr
  have source := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,s,((keeps r used).2 _).mp literal⟩)
  rw [map_occurrences keeps]
  exact buffer v source b

private theorem map_ready {f : CNF Nat} {u : Clause Nat → Clause Nat} (h : Ready f)
    (keeps : KeepsRows f u) : Ready (f.map u) :=
  ⟨map_linear h.linear keeps,map_unique h.linear h.unique keeps,map_buffered h.buffered keeps⟩

private theorem distinct_names {f : CNF Nat} (linear : HornPair.LinearThree f) {r : Clause Nat}
    (used : r ∈ f) : (r.map Prod.fst).Nodup := by
  have same : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
    simpa only [support,List.length_map] using ((linear.1 r used).2.trans (linear.1 r used).1.symm)
  let names := r.map Prod.fst
  have length := List.toFinset_card_of_nodup (List.nodup_dedup names)
  rw [List.toFinset_dedup,same] at length
  have equal := (List.dedup_sublist names).eq_of_length length.symm
  change names.Nodup
  rw [← equal]
  exact List.nodup_dedup names

private theorem normal_keeps {f : CNF Nat} (linear : HornPair.LinearThree f) :
    KeepsRows f (ordered (alphabet f)) := by
  intro r used
  have equivalence (l : Literal Nat) : l ∈ ordered (alphabet f) r ↔ l ∈ r :=
    in_ordered.trans (and_iff_right_of_imp (fun h => alphabet_contains used h))
  have rUnique : r.Nodup := (distinct_names linear used).of_map _
  have newUnique : (ordered (alphabet f) r).Nodup := (List.nodup_dedup _).filter _
  have perm := (List.perm_ext_iff_of_nodup newUnique rUnique).mpr equivalence
  exact ⟨perm.length_eq,equivalence⟩

theorem normal_ready {f : CNF Nat} (h : Ready f) : Ready (FourLiteralCollapse.normal f) :=
  map_ready h (normal_keeps h.linear)

theorem normal_occurrences {f : CNF Nat} (linear : HornPair.LinearThree f) (l : Literal Nat) :
    AutarkyProfile.occurrences (FourLiteralCollapse.normal f) l = AutarkyProfile.occurrences f l :=
  map_occurrences (normal_keeps linear) l

private theorem without_subset (p : Literal Nat) (r : Clause Nat) : without p r ⊆ r :=
  fun _ h => (List.mem_filter.mp h).1

private theorem support_without_cover (p : Literal Nat) (r : Clause Nat) :
    support r ⊆ insert p.1 (support (without p r)) := by
  intro v inR
  obtain ⟨l,used,rfl⟩ := support_mem.mp inR
  by_cases eq : l = p
  · subst l
    exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (support_mem.mpr ⟨l,List.mem_filter.mpr ⟨used,bne_iff_ne.mpr eq⟩,rfl⟩)

private theorem opposite_absent {f : CNF Nat} (linear : HornPair.LinearThree f) {r : Clause Nat}
    (rUsed : r ∈ f) {p : Literal Nat} (used : p ∈ r) : opposite p ∉ r := by
  intro bad
  have eq := List.inj_on_of_nodup_map (distinct_names linear rUsed) used bad
    (show p.1 = (opposite p).1 from rfl)
  rcases p with ⟨v,b⟩
  cases b <;> simp [opposite] at eq

theorem no_companion {f : CNF Nat} (linear : HornPair.LinearThree f) {r : Clause Nat}
    (rUsed : r ∈ f) {p : Literal Nat} (used : p ∈ r) :
    CompanionCollapse.partner (CompanionCollapse.marks f) r p = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hit
  obtain ⟨s,sUsed,stamp⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hit)
  obtain ⟨q,qUsed,eq⟩ := List.mem_map.mp stamp
  change (without q s,q) = (without p r,opposite p) at eq
  obtain ⟨same,rfl⟩ := Prod.mk.injEq .. |>.mp eq
  have different : r ≠ s := fun equal => opposite_absent linear rUsed used (equal.symm ▸ qUsed)
  have subset : support (without p r) ⊆ support r ∩ support s := by
    intro v hv
    exact Finset.mem_inter.mpr ⟨support_mono (without_subset p r) hv,
      support_mono (without_subset (opposite p) s) (same.symm ▸ hv)⟩
  have cap := (Finset.card_le_card subset).trans (linear.2 r rUsed s sUsed different)
  have card := Finset.card_le_card (support_without_cover p r)
  have extra := Finset.card_insert_le p.1 (support (without p r))
  rw [(linear.1 r rUsed).2] at card
  omega

theorem collapse_is_normal {f : CNF Nat} (h : Ready f) :
    CompanionCollapse.collapse f = FourLiteralCollapse.normal f := by
  let g := FourLiteralCollapse.normal f
  have selected : ∀ r ∈ g,(r.find? (CompanionCollapse.partner (CompanionCollapse.marks g) r)) = none := by
    intro r used
    apply List.find?_eq_none.mpr
    intro p hP yes
    rw [no_companion (f := g) (normal_ready h).linear used hP] at yes
    contradiction
  have all : g.map (CompanionCollapse.shorten (CompanionCollapse.marks g)) = g := by
    calc
      _ = g.map id := List.map_congr_left (fun r used => by simp [CompanionCollapse.shorten,selected r used])
      _ = g := List.map_id _
  change (g.map (CompanionCollapse.shorten (CompanionCollapse.marks g))).dedup = g
  rw [all,List.dedup_eq_self.mpr (normal_ready h).unique]

theorem collapse_ready {f : CNF Nat} (h : Ready f) : Ready (CompanionCollapse.collapse f) :=
  (collapse_is_normal h).symm ▸ normal_ready h

theorem buffered_links_empty {f : CNF Nat} (buffer : Buffered f) : links f = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro v used
  have many := buffer v used false
  rw [← SignedChoice.HallCuts.RowComponents.occurrence_count] at many
  change 2 ≤ (occurrences f v false).length at many
  unfold linkAt
  split
  · rename_i i j left _
    rw [left] at many
    simp at many
  · rfl

theorem close_is_self {f : CNF Nat} (buffer : Buffered f) : close f = f := by
  rw [close_eq_iterate,Function.iterate_fixed (reduce_fixed (buffered_links_empty buffer))]

theorem prepare_is_normal {f : CNF Nat} (h : Ready f) : Saturation.prepare f = FourLiteralCollapse.normal f := by
  rw [Saturation.prepare,collapse_is_normal h,close_is_self (normal_ready h).buffered]

theorem prepare_ready {f : CNF Nat} (h : Ready f) : Ready (Saturation.prepare f) :=
  (prepare_is_normal h).symm ▸ normal_ready h

theorem prepare_row_count {f : CNF Nat} (h : Ready f) : (Saturation.prepare f).length = f.length := by
  rw [prepare_is_normal h]
  simp [FourLiteralCollapse.normal]

theorem layout_ready {f : CNF Nat} (h : Ready f) : Ready (ChainMatching.Layout.layout f) := by
  apply map_ready h
  intro r used
  simp only [ChainMatching.Layout.orient]
  split
  · rename_i take
    obtain ⟨forward,back⟩ := (ChainMatching.Layout.sameLits_exact ..).mp (Bool.and_eq_true_iff.mp take).2
    exact ⟨(h.linear.1 r used).1.symm,fun _ => ⟨fun seen => back seen,fun seen => forward seen⟩⟩
  · exact ⟨rfl,fun _ => Iff.rfl⟩

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core
