import ResidualPhaseChoiceHellyProductGlobalSignedEarlyErase

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL
open BinaryAffine (Lit)
open Barrier.DistinctEntry (reduceDistinct)
open IncidenceAutarky (erase inside kept selected touch zone zone_covers zone_nodup zones)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 650000
set_option maxRecDepth 10000

attribute [local irreducible] signed input decode residual normalized

local notation "Raw" => (fun f : CNF Nat => signed (reduceDistinct f))

/-- A retained row cannot contain a variable that had only one available
polarity in the source, because its entire incidence class is then erasable. -/
theorem retained_both_signs {g : CNF Nat} {r : Clause Nat} (hr : r ∈ erase g)
    {l : Lit} (hl : l ∈ r) : ∃ s ∈ g, (l.1,!l.2) ∈ s := by
  by_contra none
  have rIn := (IncidenceAutarky.erase_sublist _).subset hr
  have live : l.1 ∈ g.vars := by
    rcases l with ⟨n,b⟩
    exact CNF.mem_vars.mpr ⟨r,rIn,b,hl⟩
  let ns := zone g l.1
  have own : l.1 ∈ ns := List.mem_filter.mpr
    ⟨CNF.mem_distinctVars.mpr live,(IncidenceAutarky.same_exact ..).mpr (fun _ _ => rfl)⟩
  have available : ∃ a : Nat → Bool, ∀ s ∈ g, touch ns s = true → (inside ns s).eval a = true := by
    refine ⟨fun _ => l.2,?_⟩
    intro s hs affected
    obtain ⟨m,hm,same⟩ := row_name (zone_covers g l.1 s hs affected _ own)
    have agrees : l.2 = m.2 := by
      by_contra different
      have opposite : m.2 = !l.2 := by
        cases h : l.2 <;> cases t : m.2 <;> simp_all
      have toOther : m = (l.1,!l.2) := Prod.ext same opposite
      exact none ⟨s,hs,toOther ▸ hm⟩
    have inZone : m.1 ∈ ns := same.symm ▸ own
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨m,List.mem_filter.mpr ⟨hm,List.contains_iff_mem.mpr inZone⟩,agrees⟩
  have used : ns ∈ selected g :=
    List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_map_of_mem (CNF.mem_distinctVars.mpr live)),
      (IncidenceAutarky.missing_exact (zone_nodup g l.1) (zone_covers g l.1)).mpr available⟩
  have hit : (selected g).any (fun ns => touch ns r) = true := List.any_eq_true.mpr
    ⟨ns,used,List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr own⟩⟩
  have keep : kept (selected g) r = true := (List.mem_filter.mp hr).2
  simp [kept,hit] at keep

private theorem unique_sign_of_plain {r : Clause Nat} (plain : tautology r = false)
    {x y : Lit} (hx : x ∈ r) (hy : y ∈ r) (n : x.1 = y.1) : x = y := by
  by_cases bit : x.2 = y.2
  · exact Prod.ext n bit
  · have eq : PropagationRepair.opposite x = y := by
      apply Prod.ext (show (PropagationRepair.opposite x).1 = y.1 from n)
      change (!x.2) = y.2
      cases h : x.2 <;> cases j : y.2 <;> simp_all
    have bad : tautology r = true := List.any_eq_true.mpr
      ⟨x,hx,List.contains_iff_mem.mpr (eq.symm ▸ hy)⟩
    rw [plain] at bad
    contradiction

theorem early_retained_signed_plain {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {q : Clause Nat} (hq : q ∈ residual f) : tautology q = false := by
  rw [residual] at hq
  have raw : q ∈ Raw f := (IncidenceAutarky.erase_sublist _).subset hq
  obtain ⟨r,hr,link⟩ := encoded_has_source plain raw
  have survives := (linked_erase plain antichain raw hr link).mp hq
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨⟨n,b⟩,haveB,opposite⟩ := List.any_eq_true.mp bad
  have haveOpp : (n,!b) ∈ q := List.contains_iff_mem.mp opposite
  have keepB := (linked_lit link _).mpr ⟨(n,b),haveB,rfl⟩
  have keepOpp := (linked_lit link _).mpr ⟨(n,!b),haveOpp,rfl⟩
  have sameName := (decode_name_congr raw raw haveB haveOpp).mpr rfl
  have sameLit := unique_sign_of_plain (plain r hr) keepB keepOpp sameName
  let l := decode f (n,b)
  have collapse (c : Bool) : decode f (n,c) = l := by
    cases b <;> cases c <;> first | rfl | exact sameLit.symm
  obtain ⟨s,hs,other⟩ := retained_both_signs survives keepB
  obtain ⟨p,hp,witness⟩ := source_has_encoded plain antichain hs
  obtain ⟨m,hm,eq⟩ := (linked_lit witness _).mp other
  have sameOrigin : (decode f m).1 = (decode f (n,b)).1 := by
    have eqOfNames := congrArg (fun l : Lit => l.1) eq
    exact eqOfNames
  have sameKey : m.1 = n := (decode_name_congr hp raw hm haveB).mp sameOrigin
  have mEq : m = (n,m.2) := Prod.ext sameKey rfl
  have back : decode f (n,m.2) = (l.1,!l.2) := mEq ▸ eq
  have wrong := congrArg Prod.snd (back.symm.trans (collapse m.2))
  change (!l.2) = l.2 at wrong
  cases h : l.2 <;> simp [h] at wrong

private theorem redecoded_dedup {f : CNF Nat} (q : Clause Nat) :
    (q.dedup.map (decode f)).toFinset = (q.map (decode f)).toFinset := by
  ext l
  simp only [List.mem_toFinset,List.mem_map,List.mem_dedup]

theorem early_normalized_rows {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    (c : Finset Lit) :
    (∃ q ∈ normalized f, (q.map (decode f)).toFinset = c) ↔
      ∃ r ∈ earlyResidual f, r.toFinset = c := by
  rw [← early_residual_rows plain antichain c,normalized,clean]
  constructor
  · rintro ⟨q,hq,eq⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    exact ⟨t,(List.mem_filter.mp ht).1,(redecoded_dedup t).symm.trans eq⟩
  · rintro ⟨q,hq,eq⟩
    have noTaut := early_retained_signed_plain plain antichain hq
    have allowed : q ∈ (residual f).filter (fun r => !tautology r) :=
      List.mem_filter.mpr ⟨hq,by rw [noTaut]; rfl⟩
    exact ⟨q.dedup,List.mem_map_of_mem allowed,(redecoded_dedup q).trans eq⟩

theorem early_normalized_three_rows {f : CNF Nat} (wf : f.IsExactThreeDistinct) (c : Finset Lit) :
    (∃ q ∈ normalized f, (q.map (decode f)).toFinset = c) ↔
      ∃ r ∈ earlyResidual f, r.toFinset = c :=
  early_normalized_rows (plain_exact_three wf) (antichain_exact_three wf) c

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
