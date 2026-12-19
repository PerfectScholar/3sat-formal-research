import ResidualPhaseChoiceHellyProductGlobalSignedEarlyLink

/-! Move the same incidence erasure before the phase-choice construction. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)
open Barrier (padded padded_poly padded_satisfiable)
open Barrier.DistinctEntry (reduceDistinct)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact legalize_poly legalize_valid)
open IncidenceAutarky (erase inside kept selected touch zone zone_covers zone_nodup zones)

set_option maxHeartbeats 850000
set_option maxRecDepth 10000

attribute [local irreducible] ComputableInPolyTime signed input decode residual

local notation "Raw" => (fun f : CNF Nat => signed (reduceDistinct f))

private noncomputable def liftBit (f : CNF Nat) (a : Nat → Bool) (m : Nat) : Bool :=
  decide ((decode f (m,false)).2 ≠ a (back f m))

private theorem liftBit_hits (f : CNF Nat) (a : Nat → Bool) (m : Nat) {b : Bool}
    (hit : (decode f (m,b)).2 = a (back f m)) :
    (decode f (m,liftBit f a m)).2 = a (back f m) := by
  by_cases first : (decode f (m,false)).2 = a (back f m)
  · simp only [liftBit,first,ne_eq,not_true_eq_false,decide_false]
  · simp only [liftBit,first,ne_eq,not_false_eq_true,decide_true]
    cases b
    · exact (first hit).elim
    · exact hit

theorem linked_local_cover {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {n : Nat} (hn : n ∈ (Raw f).vars) :
    (∃ u : Nat → Bool, ∀ q ∈ Raw f, touch (zone (Raw f) n) q = true →
      (inside (zone (Raw f) n) q).eval u = true) ↔
    (∃ a : Nat → Bool, ∀ r ∈ input f, touch (zone (input f) (back f n)) r = true →
      (inside (zone (input f) (back f n)) r).eval a = true) := by
  constructor
  · rintro ⟨u,cert⟩
    refine ⟨restore f u,?_⟩
    intro r hr hits
    obtain ⟨q,hq,link⟩ := source_has_encoded plain antichain hr
    have hitsQ := (linked_touch plain antichain hn hq link).trans hits
    obtain ⟨⟨m,b⟩,hm,hit⟩ := (Clause.eval_eq_true_iff ..).mp (cert q hq hitsQ)
    obtain ⟨mq,marked⟩ := List.mem_filter.mp hm
    have live : m ∈ (Raw f).vars := CNF.mem_vars.mpr ⟨q,hq,b,mq⟩
    have lZone : (decode f (m,b)).1 ∈ zone (input f) (back f n) := by
      rw [← back_of_bit live b]
      exact (linked_zone_mem plain antichain hn live).mpr (List.contains_iff_mem.mp marked)
    have lRow := (linked_lit link (decode f (m,b))).mpr ⟨_,mq,rfl⟩
    have lIn : decode f (m,b) ∈ inside (zone (input f) (back f n)) r :=
      List.mem_filter.mpr ⟨lRow,List.contains_iff_mem.mpr lZone⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨_,lIn,decode_hit hq u mq hit⟩
  · rintro ⟨a,cert⟩
    let u := liftBit f a
    refine ⟨u,?_⟩
    intro q hq hits
    obtain ⟨r,hr,link⟩ := encoded_has_source plain hq
    have hitsR := (linked_touch plain antichain hn hq link).symm.trans hits
    obtain ⟨l,hl,sat⟩ := (Clause.eval_eq_true_iff ..).mp (cert r hr hitsR)
    obtain ⟨lr,marked⟩ := List.mem_filter.mp hl
    obtain ⟨⟨m,b⟩,hm,eq⟩ := (linked_lit link l).mp lr
    have live : m ∈ (Raw f).vars := CNF.mem_vars.mpr ⟨q,hq,b,hm⟩
    have sameName : back f m = l.1 := (back_of_bit live b).trans (congrArg Prod.fst eq)
    have signedZone : m ∈ zone (Raw f) n := (linked_zone_mem plain antichain hn live).mp
      (sameName.symm ▸ List.contains_iff_mem.mp marked)
    have lifted : decode f (m,u m) = l := by
      apply Prod.ext
      · exact (back_of_bit live _).symm.trans sameName
      · have bit : (decode f (m,b)).2 = a (back f m) := by
          rw [eq,sameName]
          exact sat.symm
        exact (liftBit_hits f a m bit).trans ((congrArg a sameName).trans sat)
    have inQ := (linked_full_literal plain hq link live (u m)).mpr (lifted.symm ▸ lr)
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(m,u m),List.mem_filter.mpr ⟨inQ,List.contains_iff_mem.mpr signedZone⟩,rfl⟩

private theorem zone_in_zones {f : CNF Nat} {n : Nat} (live : n ∈ f.vars) : zone f n ∈ zones f :=
  List.mem_dedup.mpr (List.mem_map_of_mem (CNF.mem_distinctVars.mpr live))

theorem linked_selected {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {n : Nat} (live : n ∈ (Raw f).vars) :
    zone (Raw f) n ∈ selected (Raw f) ↔ zone (input f) (back f n) ∈ selected (input f) := by
  simp only [selected,List.mem_filter,zone_in_zones live,zone_in_zones (back_lives plain live),true_and]
  rw [IncidenceAutarky.missing_exact (zone_nodup (Raw f) n) (zone_covers (Raw f) n),
    IncidenceAutarky.missing_exact (zone_nodup (input f) (back f n)) (zone_covers (input f) (back f n))]
  exact linked_local_cover plain antichain live

private theorem selected_as_zone {f : CNF Nat} {ns : List Nat} (used : ns ∈ selected f) :
    ∃ n ∈ f.vars, ns = zone f n := by
  obtain ⟨n,hn,eq⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_filter.mp used).1)
  exact ⟨n,CNF.mem_distinctVars.mp hn,eq.symm⟩

theorem linked_erase {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {q r : Clause Nat} (hq : q ∈ Raw f) (hr : r ∈ input f) (link : RowLink f q r) :
    q ∈ erase (Raw f) ↔ r ∈ erase (input f) := by
  have same : ((selected (Raw f)).any fun ns => touch ns q) =
      ((selected (input f)).any fun ns => touch ns r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨ns,used,touched⟩
      obtain ⟨n,live,rfl⟩ := selected_as_zone used
      exact ⟨zone (input f) (back f n),(linked_selected plain antichain live).mp used,
        (linked_touch plain antichain live hq link).symm.trans touched⟩
    · rintro ⟨ns,used,touched⟩
      obtain ⟨v,live,rfl⟩ := selected_as_zone used
      obtain ⟨n,hn,eq⟩ := back_finds plain antichain live
      rw [← eq] at used touched
      exact ⟨zone (Raw f) n,(linked_selected plain antichain hn).mpr used,
        (linked_touch plain antichain hn hq link).trans touched⟩
  simp only [erase,List.mem_filter,hq,hr,true_and,kept,same]

def earlyResidual (f : CNF Nat) : CNF Nat := erase (input f)

theorem early_residual_rows {f : CNF Nat} (plain : Plain f) (antichain : Antichain f) (c : Finset Lit) :
    (∃ q ∈ residual f, (q.map (decode f)).toFinset = c) ↔
      ∃ r ∈ earlyResidual f, r.toFinset = c := by
  rw [residual,earlyResidual]
  constructor
  · rintro ⟨q,hq,eq⟩
    have raw := (IncidenceAutarky.erase_sublist _).subset hq
    obtain ⟨r,hr,link⟩ := encoded_has_source plain raw
    exact ⟨r,(linked_erase plain antichain raw hr link).mp hq,link.symm.trans eq⟩
  · rintro ⟨r,hr,eq⟩
    have old := (IncidenceAutarky.erase_sublist _).subset hr
    obtain ⟨q,hq,link⟩ := source_has_encoded plain antichain old
    exact ⟨q,(linked_erase plain antichain hq old link).mpr hr,link.trans eq⟩

theorem early_residual_three_rows {f : CNF Nat} (wf : f.IsExactThreeDistinct) (c : Finset Lit) :
    (∃ q ∈ residual f, (q.map (decode f)).toFinset = c) ↔
      ∃ r ∈ earlyResidual f, r.toFinset = c :=
  early_residual_rows (plain_exact_three wf) (antichain_exact_three wf) c

theorem early_residual_correct (f : CNF Nat) :
    (earlyResidual f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [earlyResidual,input]
  exact (IncidenceAutarky.erase_sat _).trans ((padded_satisfiable _).trans (legalize_exact f))

attribute [local irreducible] padded legalize erase

theorem early_residual_poly : ComputableInPolyTime earlyResidual encCNF encCNF := by
  unfold earlyResidual input
  exact IncidenceAutarky.erase_poly.comp (padded_poly.comp legalize_poly)

theorem early_residual_width (f : CNF Nat) : ∀ r ∈ earlyResidual f, r.length ≤ 3 := by
  intro r hr
  rw [earlyResidual] at hr
  have source := (IncidenceAutarky.erase_sublist _).subset hr
  rw [input,padded] at source
  rcases List.mem_append.mp source with pad | plain
  · simp only [Barrier.padding,List.mem_cons,List.not_mem_nil,or_false] at pad
    rcases pad with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp plain
    simpa only [Clause.relabel,List.length_map] using (legalize_valid f s hs).2

theorem early_residual_three (f : CNF Nat) : earlyResidual f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (and_iff_right (early_residual_width f)).trans (early_residual_correct f)

private def cube : CNF Nat :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => [(0,a),(1,b),(2,c)]

private def repeatedCube : CNF Nat := cube.tail ++ [cube.getLastD []]

theorem incomplete_cube_erased : earlyResidual repeatedCube = [] := by
  decide +kernel

theorem full_cube_retained : earlyResidual cube = cube.relabel (·+4) := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
