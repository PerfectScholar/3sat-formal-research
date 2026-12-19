import ResidualAffineBoundarySyndromeGuardPathChoiceColourObstruction

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility (Board Vertex Endpoint allowed allowed_exact liveRows live_exact)
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph adjacent adjacent_symm ShortCycleFree)
open ColourApexFold.SquareParityPadding (Loopless)
open ChoicePairProjection (Task Duo Joint joints joints_spec supports family outside outside_spec boundary)
open ChoiceCoherent (Obstruction coexist_exact mask masks)

set_option maxHeartbeats 1700000
set_option maxRecDepth 4800

private theorem conflict_defeats_helly {t : Task} (nonempty : joints t.1 t.2 ≠ [])
    (bad : let f := ChoicePairProjection.read t
      Obstruction (ChoicePairProjection.project t f)
        (masks t (family t.1 f.2.2) f.2.1) (family t.1 f.2.2)) :
    PairCompatibility.Helly.scan (joints t.1 t.2) (family t.1 (ChoicePairProjection.read t).2.2)
      (supports t) = false := by
  let f := ChoicePairProjection.read t
  let pool := family t.1 f.2.2
  let out := ChoicePairProjection.project t f
  obtain ⟨picked,local_,coherence,fails⟩ := bad
  apply Bool.eq_false_iff.mpr
  intro scanYes
  have port {e : Endpoint} (he : e ∈ pool) : e.1 ∈ f.2.2.map Prod.fst := by
    obtain ⟨v,hv,offer⟩ := List.mem_flatMap.mp (List.mem_filter.mp he).1
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp offer
    exact List.mem_map_of_mem hv
  have pairwise : PairCompatibility.Helly.PairwiseSupport (joints t.1 t.2) (supports t) picked := by
    intro u hu v hv
    have edge : (u,v) ∈ out.2 :=
      ((allowed_exact ..).mp (coexist_exact.mp (coherence u hu v hv)).2).1
    have kept : ChoicePairProjection.keep t (joints t.1 t.2) (f.2.2.map Prod.fst) (u,v) = true :=
      (Bool.and_eq_true_iff.mp (List.mem_filter.mp edge).2).2
    have witnessed : (joints t.1 t.2).any (fun j => supports t j u && supports t j v) = true := by
      simpa [ChoicePairProjection.keep,port (local_ hu),port (local_ hv)] using kept
    obtain ⟨j,hj,yes⟩ := List.any_eq_true.mp witnessed
    refine ⟨j,hj,fun e he => ?_⟩
    rcases List.mem_pair.mp he with l | r
    · rw [l]; exact (Bool.and_eq_true_iff.mp yes).1
    · rw [r]; exact (Bool.and_eq_true_iff.mp yes).2
  obtain ⟨j,hj,both⟩ := PairCompatibility.Helly.common_of_scan nonempty scanYes picked
    (fun _ he => local_ he) pairwise
  have listed : mask t pool j ∈ masks t pool (joints t.1 t.2) :=
    List.mem_dedup.mpr (List.mem_map_of_mem hj)
  obtain ⟨e,he,miss⟩ := fails _ listed
  exact miss (List.mem_filter.mpr ⟨local_ he,both e he⟩)

theorem pairs_refused {g : Graph} (free : ShortCycleFree g) (minimum : Dense g) {a b : Site}
    (ha : a ∈ sites g) (hb : b ∈ sites g) :
    let t : Task := (board g,(vertex a,vertex b))
    ChoicePairProjection.gate t = none ∧ ChoiceCoherent.gate 9 t = none := by
  let t : Task := (board g,(vertex a,vertex b))
  let f := ChoicePairProjection.read t
  by_cases same : a.2 = b.2
  · simp [vertex,ChoicePairProjection.gate,ChoiceCoherent.gate,same]
  · have eqFalse : (t.2.1.1 == t.2.2.1) = false := by simp [t,vertex,same]
    obtain ⟨wide,bad⟩ := pair_obstruction free minimum ha hb
    have joint : ((offer a 0).2,(offer b 1).2) ∈ joints t.1 t.2 :=
      joints_spec.mpr ⟨live_colour free.noLoop ha 0,live_colour free.noLoop hb 1,
        (allowed_colours free.noLoop ha hb 0 1).mpr (Or.inr (by decide))⟩
    have nonempty : joints t.1 t.2 ≠ [] := fun eq => List.not_mem_nil (eq ▸ joint)
    have notNil : f.2.1.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
    have noHelly : PairCompatibility.Helly.scan f.2.1 (family t.1 f.2.2) (supports t) = false :=
      conflict_defeats_helly (t := t) nonempty bad
    have boundaryWidth : 3 ≤ f.2.2.length := wide
    have short : ¬ f.2.2.length ≤ 2 := by omega
    have noOld : ChoicePairProjection.witnessed t f = false := by
      simp [ChoicePairProjection.witnessed,short,noHelly]
    have aWidth : t.2.1.2.length ≤ 3 := by simp [t,offer_list]
    have bWidth : t.2.2.2.length ≤ 3 := by simp [t,offer_list]
    have use : ChoiceCoherent.useFour 9 t = true := decide_eq_true ⟨by decide,aWidth,bWidth⟩
    have detects : ChoiceCoherent.hunt (ChoicePairProjection.project t f) 4
        (masks t (family t.1 f.2.2) f.2.1) (family t.1 f.2.2) = true :=
      (ChoiceEndpointCover.hunt_four_exact aWidth bWidth).mpr bad
    have noNew : ChoiceCoherent.checked 9 t f (ChoicePairProjection.project t f) = false := by
      simp [ChoiceCoherent.checked,use,detects]
    change ChoicePairProjection.gate t = none ∧ ChoiceCoherent.gate 9 t = none
    constructor
    · change (if t.2.1.1 == t.2.2.1 then none else ChoicePairProjection.fire t f) = none
      simp [eqFalse,ChoicePairProjection.fire,notNil,noOld]
    · change (if t.2.1.1 == t.2.2.1 then none else
        if ChoiceCoherent.checked 9 t f (ChoicePairProjection.project t f) then
          some (ChoicePairProjection.project t f) else none) = none
      simp [eqFalse,noNew]

private theorem earlier_candidate_false {g : Graph} (free : Loopless g) (minimum : Dense g)
    {a : Site} (ha : a ∈ sites g) : PairCompatibility.Helly.candidate (board g) (vertex a) = false := by
  let s := board g
  let v := vertex a
  obtain ⟨p⟩ := tripod minimum ha a
  have nearby (c : Color) : vertex (p.site c) ∈ PairCompatibility.neighbors s v := by
    have neq : (p.site c).2 ≠ a.2 := fun eq => (p.separate c).1
      (congrArg Prod.fst (site_for_id (p.present c) ha eq))
    exact PairCompatibility.neighbor_exact.mpr
      ⟨PairCompatibility.others_exact.mpr ⟨vertex_mem (p.present c),neq⟩,
        interacts_neighbour free ha (p.present c) (p.link c)⟩
  have nodes : ((List.finRange 3).map fun c => vertex (p.site c)).Nodup := by
    apply (List.nodup_finRange _).map
    intro c d eq
    exact p.distinct (congrArg Prod.fst (site_for_id (p.present c) (p.present d) (congrArg Prod.fst eq)))
  have count : 3 ≤ (PairCompatibility.neighbors s v).length := by
    have covers : (List.finRange 3).map (fun c => vertex (p.site c)) ⊆ PairCompatibility.neighbors s v := by
      intro x hx
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
      exact nearby c
    simpa only [List.length_map,List.length_finRange] using nodes.length_le_of_subset covers
  let pool := PairCompatibility.Helly.supportFamily s v
  let chosen := tripodOffers p
  let fit := PairCompatibility.Helly.supports s v
  have seen : chosen ⊆ pool := by
    intro e he
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨vertex (p.site c),nearby c,
      List.mem_map_of_mem (offer_spec.mpr ⟨c,rfl⟩)⟩,(live_exact.mp (live_colour free (p.present c) c)).2⟩
  have pairs : PairCompatibility.Helly.PairwiseSupport (liveRows s v) fit chosen := by
    intro e he f hf
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨use,hc,hd⟩ := spare c d
    refine ⟨(offer a use).2,live_colour free ha use,fun x hx => ?_⟩
    rcases List.mem_pair.mp hx with eq | eq
    · rw [eq]
      exact (allowed_colours free ha (p.present c) _ _).mpr (Or.inr hc)
    · rw [eq]
      exact (allowed_colours free ha (p.present d) _ _).mpr (Or.inr hd)
  have noHelly : PairCompatibility.Helly.recognizable s v = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have live : liveRows s v ≠ [] := fun eq => List.not_mem_nil (eq ▸ live_colour free ha 0)
    obtain ⟨x,hx,all⟩ := PairCompatibility.Helly.common_of_scan live yes chosen (fun _ h => seen h) pairs
    obtain ⟨c,rfl⟩ := offer_spec.mp (live_exact.mp hx).1
    have h := (allowed_colours free ha (p.present c) c c).mp (all _ (List.mem_map_of_mem (List.mem_finRange c)))
    simp [p.link c] at h
  change (PairCompatibility.eligible s v || PairCompatibility.Helly.recognizable s v) = false
  have above : ¬ (PairCompatibility.neighbors s v).length ≤ 2 := by omega
  simp [PairCompatibility.eligible,above,noHelly]

theorem single_fixed {g : Graph} (free : Loopless g) (minimum : Dense g) :
    PairCompatibility.Helly.step (board g) = none := by
  have fail (v : Vertex) (hv : v ∈ (board g).1) : PairCompatibility.Helly.candidate (board g) v = false := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (board_sites g ▸ hv)
    exact earlier_candidate_false free minimum ha
  unfold PairCompatibility.Helly.step
  have no : (board g).1.find? (PairCompatibility.Helly.candidate (board g)) = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    simp [fail v hv]
  simp [no]

theorem all_pairs_fixed {g : Graph} (free : ShortCycleFree g) (minimum : Dense g) :
    ChoicePairProjection.scan (board g) = none ∧ ChoiceCoherent.scan 9 (board g) = none := by
  have decline (a : Vertex) (ha : a ∈ (board g).1) (b : Vertex) (hb : b ∈ (board g).1) :
      ChoicePairProjection.gate (board g,(a,b)) = none ∧ ChoiceCoherent.gate 9 (board g,(a,b)) = none := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (board_sites g ▸ ha)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (board_sites g ▸ hb)
    exact pairs_refused free minimum hx hy
  constructor
  · apply List.findSome?_eq_none_iff.mpr
    intro a ha
    apply List.findSome?_eq_none_iff.mpr
    exact fun b hb => (decline a ha b hb).1
  · apply List.findSome?_eq_none_iff.mpr
    intro a ha
    apply List.findSome?_eq_none_iff.mpr
    exact fun b hb => (decline a ha b hb).2

theorem step_fixed {g : Graph} (free : ShortCycleFree g) (minimum : Dense g) :
    ChoiceCoherent.step 9 (board g) = none := by
  obtain ⟨old,next⟩ := all_pairs_fixed free minimum
  simp only [ChoiceCoherent.step,ChoicePairProjection.step,single_fixed free.noLoop minimum,
    Option.orElse_none,old,next]

theorem board_declines {g : Graph} (free : ShortCycleFree g) (minimum : Dense g) (nonempty : g.1 ≠ []) :
    ChoiceCoherent.fromBoard 9 (board g) = none := by
  let s := board g
  have stopped : ChoiceCoherent.step 9 s = none := step_fixed free minimum
  have first : PairCompatibility.tickWith (ChoiceCoherent.step 9) (false,s) = (true,s) := by
    simp [PairCompatibility.tickWith,stopped]
  have further : PairCompatibility.tickWith (ChoiceCoherent.step 9) (true,s) = (true,s) := rfl
  have same : ChoiceCoherent.close 9 s = s := by
    change ((PairCompatibility.tickWith (ChoiceCoherent.step 9))^[s.1.length+1] (false,s)).2 = s
    rw [Function.iterate_succ_apply,first,Function.iterate_fixed further]
  have alive : PairCompatibility.dead s = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨v,hv,empty⟩ := List.any_eq_true.mp bad
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (board_sites g ▸ hv)
    exact List.not_mem_nil ((List.isEmpty_iff.mp empty) ▸ live_colour free.noLoop ha 0)
  have someVertex : s.1 ≠ [] := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨a,ha,_⟩ := site_for_name hx
    exact fun nil => List.not_mem_nil (nil ▸ vertex_mem ha)
  change PairCompatibility.inspect (ChoiceCoherent.close 9 s) = none
  simp [same,PairCompatibility.inspect,alive,someVertex]

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame
