import ResidualSignedChoiceHallCoverageAnchorRecovery
import ResidualPureSweep

/-! Transfer signed incidence properties of the source formula through the anchor quotient. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL
open OccurrenceBarrier (fromThreeSAT)

set_option maxHeartbeats 1400000

def sourceCore (f : CNF Nat) : CNF Nat :=
  f.filter (fun r => !SignedPropagationSubstitution.tautology r)

abbrev rawQuotient (f : CNF Nat) : CNF Nat := prepared (table (fromThreeSAT f))

def Matches (f : CNF Nat) (r s : Clause Nat) : Prop :=
  (r.relabel (parent f)).toFinset = s.toFinset

theorem source_of_quotient_row {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    {r : Clause Nat} (used : r ∈ rawQuotient f) : ∃ s ∈ sourceCore f, Matches f r s := by
  have code : (r.relabel (parent f)).toFinset ∈ rowSets ((rawQuotient f).relabel (parent f)) :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem used))
  rw [recovered_rows three] at code
  obtain ⟨s,listed,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp code)
  exact ⟨s,listed,eq.symm⟩

theorem quotient_of_source_row {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    {s : Clause Nat} (used : s ∈ sourceCore f) : ∃ r ∈ rawQuotient f, Matches f r s := by
  have code : s.toFinset ∈ rowSets (sourceCore f) :=
    List.mem_toFinset.mpr (List.mem_map_of_mem used)
  rw [sourceCore,← recovered_rows three] at code
  obtain ⟨c,listed,same⟩ := List.mem_map.mp (List.mem_toFinset.mp code)
  obtain ⟨r,live,rfl⟩ := List.mem_map.mp listed
  exact ⟨r,live,same⟩

theorem matches_literal {f : CNF Nat} {r s : Clause Nat} (m : Matches f r s) (v : Nat) (b : Bool) :
    (v,b) ∈ s ↔ ∃ w, (w,b) ∈ r ∧ parent f w = v := by
  rw [← List.mem_toFinset,← m]
  simp only [Clause.relabel,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨w,sign⟩,found,eq⟩
    change (parent f w,sign) = (v,b) at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨names,rfl⟩ := eq
    exact ⟨w,found,names⟩
  · rintro ⟨w,hit,equal⟩
    exact ⟨(w,b),hit,Prod.ext equal rfl⟩

theorem quotient_literal_survives {f : CNF Nat} {r s : Clause Nat} (m : Matches f r s)
    {v : Nat} {b : Bool} (used : (v,b) ∈ r) : (parent f v,b) ∈ s :=
  (matches_literal m _ _).mpr ⟨v,used,rfl⟩

theorem quotient_row_card {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    {r s : Clause Nat} (used : r ∈ rawQuotient f) (m : Matches f r s) :
    r.length = s.toFinset.card := by
  obtain ⟨before,_,rfl⟩ := List.mem_map.mp used
  have taken : (before.dedup : Clause Nat) ∈ rawQuotient f := used
  have unique : (Clause.relabel (parent f) before.dedup).Nodup := by
    apply (List.nodup_dedup before).map_on
    intro l hl r hr eq
    have same := congrArg (fun p : Literal Nat => p.1) eq
    have flip := congrArg (fun p : Literal Nat => p.2) eq
    have left : l.1 ∈ (rawQuotient f).vars := CNF.mem_vars.mpr ⟨_,taken,l.2,hl⟩
    have right : r.1 ∈ (rawQuotient f).vars := CNF.mem_vars.mpr ⟨_,taken,r.2,hr⟩
    exact Prod.ext (quotient_parent_injective three left right same) flip
  have count := List.toFinset_card_of_nodup unique
  rw [m] at count
  simpa only [Clause.relabel,List.length_map] using count.symm

theorem quotient_both {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    (both : PureSweep.BothSigns (sourceCore f)) : PureSweep.BothSigns (rawQuotient f) := by
  intro v used b
  obtain ⟨c,hc,sign,live⟩ := CNF.mem_vars.mp used
  obtain ⟨s,hs,first⟩ := source_of_quotient_row three hc
  have parentLive : parent f v ∈ (sourceCore f).vars :=
    CNF.mem_vars.mpr ⟨s,hs,sign,quotient_literal_survives first live⟩
  obtain ⟨p,hp,hit⟩ := both _ parentLive b
  obtain ⟨r,hr,second⟩ := quotient_of_source_row three hp
  obtain ⟨w,lit,eq⟩ := (matches_literal second _ _).mp hit
  have wUsed : w ∈ (rawQuotient f).vars := CNF.mem_vars.mpr ⟨r,hr,b,lit⟩
  have same := quotient_parent_injective three wUsed used eq
  exact ⟨r,hr,same ▸ lit⟩

def HasHub (f : CNF Nat) (hub : Nat) : Prop :=
  hub ∈ f.vars ∧ ∀ v ∈ f.vars, ∃ r ∈ f, ∃ a b : Bool, (v,a) ∈ r ∧ (hub,b) ∈ r

theorem quotient_hub {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) {hub : Nat}
    (star : HasHub (sourceCore f) hub) :
    ∃ w, parent f w = hub ∧ HasHub (rawQuotient f) w := by
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp star.1
  obtain ⟨first,hf,matchFirst⟩ := quotient_of_source_row three hc
  obtain ⟨w,used,eq⟩ := (matches_literal matchFirst _ _).mp hb
  have wLive : w ∈ (rawQuotient f).vars := CNF.mem_vars.mpr ⟨first,hf,b,used⟩
  refine ⟨w,eq,wLive,?_⟩
  intro v vLive
  obtain ⟨r,hr,a,atR⟩ := CNF.mem_vars.mp vLive
  obtain ⟨s,hs,m⟩ := source_of_quotient_row three hr
  have exported : parent f v ∈ (sourceCore f).vars :=
    CNF.mem_vars.mpr ⟨s,hs,a,quotient_literal_survives m atR⟩
  obtain ⟨p,hp,aa,bb,hv,hh⟩ := star.2 _ exported
  obtain ⟨q,hq,joined⟩ := quotient_of_source_row three hp
  obtain ⟨v',seenV,sameV⟩ := (matches_literal joined _ _).mp hv
  obtain ⟨w',seenW,sameW⟩ := (matches_literal joined _ _).mp hh
  have v'Live : v' ∈ (rawQuotient f).vars := CNF.mem_vars.mpr ⟨q,hq,aa,seenV⟩
  have w'Live : w' ∈ (rawQuotient f).vars := CNF.mem_vars.mpr ⟨q,hq,bb,seenW⟩
  have v'Is := quotient_parent_injective three v'Live vLive sameV
  have w'Is := quotient_parent_injective three w'Live wLive (sameW.trans eq.symm)
  exact ⟨q,hq,aa,bb,v'Is ▸ seenV,w'Is ▸ seenW⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
