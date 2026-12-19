import ResidualPhaseChoiceHellyProductGlobalSignedTrace

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Barrier
open Barrier.Entry (key key_injective)
open Barrier.DistinctEntry
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

attribute [local irreducible] localQuery initialQuery MaximalSupports.retained

def Plain (f : CNF Nat) : Prop := ∀ r ∈ input f, tautology r = false

def Antichain (f : CNF Nat) : Prop := ∀ r ∈ input f, ∀ s ∈ input f, s ⊆ r → r ⊆ s

private theorem same_lit_of_plain {r : Clause Nat} (plain : tautology r = false)
    {a b : Lit} (ha : a ∈ r) (hb : b ∈ r) (same : a.1 = b.1) : a = b := by
  by_cases sign : a.2 = b.2
  · exact Prod.ext same sign
  · have flip : PropagationRepair.opposite a = b := by
      apply Prod.ext (show (PropagationRepair.opposite a).1 = b.1 from same)
      change (!a.2) = b.2
      cases x : a.2 <;> cases y : b.2 <;> simp_all
    have yes : tautology r = true := List.any_eq_true.mpr ⟨a,ha,List.contains_iff_mem.mpr (flip.symm ▸ hb)⟩
    exact (Bool.false_ne_true (plain.symm.trans yes)).elim

theorem source_clause_roundtrip {f : CNF Nat} {w : Lit} {r : Clause Nat}
    (hr : r ∈ input f) (plain : tautology r = false) (source : IsSource f w r) :
    ((clause (reduceDistinct f) w).map (decode f)).toFinset = r.toFinset := by
  apply Finset.ext
  intro l
  simp only [List.mem_toFinset]
  constructor
  · intro hit
    obtain ⟨⟨n,b⟩,hn,rfl⟩ := List.mem_map.mp hit
    obtain ⟨k,hk,id,_⟩ := mem_clause.mp hn
    change key k = n at id
    subst n
    rw [decode_key hk]
    exact (row_source_spec source hk b).mp hn
  · intro hit
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨a,ha,old⟩ := offer_of_literal hj (eq.symm ▸ hit)
    let d := reduceDistinct f
    let k := classOf d (aliasOffer a 0)
    have aliasLive : aliasOffer a 0 ∈ d.2.2 :=
      ((query_expansion (input f)).pool _).mpr ⟨a,ha,0,by decide,rfl⟩
    have hk : k ∈ classes f := List.mem_dedup.mpr (List.mem_map_of_mem (tagged_spec.mpr ⟨aliasLive,rfl⟩))
    let profile := blockers d (aliasOffer a 0)
    have inProfiles : profile ∈ profiles d k := mem_profiles.mpr ⟨_,aliasLive,rfl,rfl⟩
    let b := decide (profile ≠ (profiles d k).headD [])
    have chosen : read (profiles d k) b = profile :=
      read_of_profile (potential_width (distinct_binary_profiles f) hk) inProfiles
    have blocker : w ∈ profile := (source a ha 0 (by decide)).mpr (old.symm ▸ hit)
    have supported : (key k,b) ∈ clause d w := mem_clause.mpr ⟨k,hk,rfl,chosen.symm ▸ blocker⟩
    have inRow := (row_source_spec source hk b).mp supported
    obtain ⟨hOrig,i,hi,id,_⟩ := origin_spec hk b
    have nameEq := (label_iff_old_name hOrig ha hi (by decide : 0 < 3)).mp id
    have litEq : (origin f k b).2 = l := same_lit_of_plain plain inRow hit (nameEq.trans (congrArg Prod.fst old))
    exact List.mem_map.mpr ⟨(key k,b),supported,(decode_key hk b).trans litEq⟩

def Interacts (g : CNF Nat) (x y : Nat) : Prop :=
  ∃ r ∈ g, ∃ b c : Bool, (x,b) ∈ r ∧ (y,c) ∈ r

/-- Comparing Finsets ignores repeated literals and the physical list order. -/
theorem formula_roundtrip {f : CNF Nat} (plain : Plain f) (irredundant : Antichain f) (c : Finset Lit) :
    (∃ r ∈ signed (reduceDistinct f), (r.map (decode f)).toFinset = c) ↔
      ∃ r ∈ input f,r.toFinset = c := by
  constructor
  · rintro ⟨r,hr,eq⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨s,hs,source⟩ := row_source hw
    exact ⟨s,hs,(source_clause_roundtrip hs (plain s hs) source).symm.trans eq⟩
  · rintro ⟨r,hr,eq⟩
    obtain ⟨w,hw,s,hs,incl,source⟩ := retained_subclause hr
    have same : s.toFinset = r.toFinset := by
      ext l
      simp only [List.mem_toFinset]
      exact ⟨fun h => incl h,fun h => irredundant r hr s hs incl h⟩
    exact ⟨_,List.mem_map_of_mem hw,(source_clause_roundtrip hs (plain s hs) source).trans (same.trans eq)⟩

theorem interactions_roundtrip {f : CNF Nat} (plain : Plain f) (irredundant : Antichain f)
    {k j : Choice} (hk : k ∈ classes f) (hj : j ∈ classes f) :
    Interacts (signed (reduceDistinct f)) (key k) (key j) ↔
      Interacts (input f) (origin f k false).2.1 (origin f j false).2.1 := by
  constructor
  · rintro ⟨r,hr,b,c,hb,hc⟩
    obtain ⟨s,hs,translated⟩ := (formula_roundtrip plain irredundant _).mp ⟨r,hr,rfl⟩
    have lifts (a : Choice) (ha : a ∈ classes f) (bit : Bool) (here : (key a,bit) ∈ r) :
        ((origin f a false).2.1,(origin f a bit).2.2) ∈ s := by
      have row : (decode f (key a,bit)) ∈ r.map (decode f) := List.mem_map_of_mem here
      rw [decode_key ha] at row
      have actual := List.mem_toFinset.mp (translated.symm ▸ List.mem_toFinset.mpr row)
      have eq := (origin_name_iff ha ha bit false).mpr rfl
      have lit : (origin f a bit).2 = ((origin f a false).2.1,(origin f a bit).2.2) :=
        Prod.ext eq rfl
      exact lit ▸ actual
    exact ⟨s,hs,_,_,lifts k hk b hb,lifts j hj c hc⟩
  · rintro ⟨s,hs,b,c,hb,hc⟩
    obtain ⟨r,hr,translated⟩ := (formula_roundtrip plain irredundant _).mpr ⟨s,hs,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    have lifts (a : Choice) (ha : a ∈ classes f) (bit : Bool)
        (here : ((origin f a false).2.1,bit) ∈ s) :
        ∃ sign,(key a,sign) ∈ clause (reduceDistinct f) w := by
      have fromMap := List.mem_toFinset.mp (translated.symm ▸ List.mem_toFinset.mpr here)
      obtain ⟨⟨n,e⟩,used,where_⟩ := List.mem_map.mp fromMap
      obtain ⟨p,hp,label,_⟩ := mem_clause.mp used
      change key p = n at label
      subst n
      rw [decode_key hp] at where_
      have name := congrArg Prod.fst where_
      have same := (origin_name_iff hp ha e false).mp name
      exact ⟨e,same ▸ used⟩
    obtain ⟨p,hp⟩ := lifts k hk b hb
    obtain ⟨q,hq⟩ := lifts j hj c hc
    exact ⟨_,List.mem_map_of_mem hw,p,q,hp,hq⟩

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

