import ResidualAffineBoundarySyndromeGuardPathChoiceColourFrame

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility (Board Vertex Endpoint allowed allowed_exact liveRows live_exact)
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph adjacent adjacent_symm ShortCycleFree)
open ColourApexFold.SquareParityPadding (Loopless)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open ChoicePairProjection (Task Duo Joint joints joints_spec supports family outside outside_spec boundary)
open ChoiceCoherent (Obstruction coexist_exact mask masks)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4700

def Dense (g : Graph) : Prop := ∀ x ∈ g.1,4 ≤ (neighbours g x).length

structure Tripod (g : Graph) (a avoid : Site) where
  site : Color → Site
  present : ∀ c, site c ∈ sites g
  link : ∀ c, adjacent g a.1 (site c).1 = true
  separate : ∀ c, (site c).1 ≠ a.1 ∧ (site c).1 ≠ avoid.1
  distinct : Function.Injective (fun c => (site c).1)

theorem tripod {g : Graph} (minimum : Dense g) {a : Site} (ha : a ∈ sites g) (avoid : Site) :
    Nonempty (Tripod g a avoid) := by
  let ns := neighbours g a.1
  let left := ns.filter (· != avoid.1)
  have nodup : ns.Nodup := (List.nodup_dedup _).filter _
  have enough : 3 ≤ left.length := by
    have degree := minimum a.1 (site_name ha)
    change 4 ≤ ns.length at degree
    change 3 ≤ (ns.filter (· != avoid.1)).length
    rw [← nodup.erase_eq_filter]
    by_cases listed : avoid.1 ∈ ns
    · rw [List.length_erase_of_mem listed]
      omega
    · rw [List.erase_of_not_mem listed]
      omega
  let name (c : Color) := left[c.val]'(c.isLt.trans_le enough)
  have listed (c : Color) : name c ∈ left := List.getElem_mem _
  have injective : Function.Injective name := by
    intro c d eq
    have indices := (nodup.filter (· != avoid.1)).getElem_inj_iff.mp eq
    exact Fin.ext indices
  have source (c : Color) : name c ∈ ns := (List.mem_filter.mp (listed c)).1
  have sources (c : Color) : ∃ y ∈ sites g,y.1 = name c := site_for_name ((mem_neighbours.mp (source c)).1)
  classical
  let pick (c : Color) := Classical.choose (sources c)
  have facts (c : Color) : pick c ∈ sites g ∧ (pick c).1 = name c :=
    Classical.choose_spec (sources c)
  refine ⟨⟨pick,fun c => (facts c).1,?_,?_,?_⟩⟩
  · intro c
    rw [(facts c).2]
    exact (mem_neighbours.mp (source c)).2.2
  · intro c
    rw [(facts c).2]
    exact ⟨(mem_neighbours.mp (source c)).2.1,(bne_iff_ne.mp (List.mem_filter.mp (listed c)).2)⟩
  · intro c d eq
    apply injective
    exact (facts c).2.symm.trans (eq.trans (facts d).2)

def tripodOffers {g : Graph} {a b : Site} (p : Tripod g a b) : List Endpoint :=
  (List.finRange 3).map fun c => offer (p.site c) c

theorem spare (c d : Color) : ∃ r : Color,r ≠ c ∧ r ≠ d := by
  fin_cases c <;> fin_cases d <;>
    first | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩

theorem interacts_neighbour {g : Graph} (free : Loopless g) {a b : Site}
    (ha : a ∈ sites g) (hb : b ∈ sites g) (linked : adjacent g a.1 b.1 = true) :
    PairCompatibility.interacts (board g) (vertex a) (vertex b) = true := by
  have bad : allowed (board g) (offer a 0) (offer b 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simpa [linked] using (allowed_colours free ha hb 0 0).mp h
  exact List.any_eq_true.mpr ⟨(offer a 0).2,live_colour free ha 0,
    List.any_eq_true.mpr ⟨(offer b 0).2,live_colour free hb 0,by simpa [offer,vertex] using congrArg Bool.not bad⟩⟩

private theorem tripod_outside {g : Graph} {a b : Site} (ha : a ∈ sites g) (hb : b ∈ sites g)
    (p : Tripod g a b) (c : Color) :
    vertex (p.site c) ∈ outside (board g) (vertex a,vertex b) := by
  refine outside_spec.mpr ⟨vertex_mem (p.present c),?_ ,?_⟩
  · exact fun eq => (p.separate c).1 (congrArg Prod.fst (site_for_id (p.present c) ha eq))
  · exact fun eq => (p.separate c).2 (congrArg Prod.fst (site_for_id (p.present c) hb eq))

private theorem tripod_boundary {g : Graph} (free : Loopless g) {a b : Site}
    (ha : a ∈ sites g) (hb : b ∈ sites g) (p : Tripod g a b) (c : Color) :
    vertex (p.site c) ∈ boundary (board g) (vertex a,vertex b) (outside (board g) (vertex a,vertex b)) :=
  List.mem_filter.mpr ⟨tripod_outside ha hb p c,by simp [interacts_neighbour free ha (p.present c) (p.link c)]⟩

private theorem tripod_pair_supported {g : Graph} (free : ShortCycleFree g) {a b : Site}
    (ha : a ∈ sites g) (hb : b ∈ sites g) (p : Tripod g a b) (c d : Color) :
    let t : Task := (board g,(vertex a,vertex b))
    ∃ j ∈ joints t.1 t.2, supports t j (offer (p.site c) c) = true ∧ supports t j (offer (p.site d) d) = true := by
  let t : Task := (board g,(vertex a,vertex b))
  obtain ⟨paint,pc,pd⟩ := spare c d
  have atA (e : Color) (diff : paint ≠ e) : allowed (board g) (offer a paint) (offer (p.site e) e) = true :=
    (allowed_colours free.noLoop ha (p.present e) _ _).mpr (Or.inr diff)
  have produce (next : Color) (joint : adjacent g a.1 b.1 = false ∨ paint ≠ next)
      (hc : allowed (board g) (offer b next) (offer (p.site c) c) = true)
      (hd : allowed (board g) (offer b next) (offer (p.site d) d) = true) :
      ∃ j ∈ joints t.1 t.2, supports t j (offer (p.site c) c) = true ∧ supports t j (offer (p.site d) d) = true := by
    let j : Joint := ((offer a paint).2,(offer b next).2)
    have present : j ∈ joints t.1 t.2 := joints_spec.mpr ⟨live_colour free.noLoop ha _,live_colour free.noLoop hb _,
      (allowed_colours free.noLoop ha hb _ _).mpr joint⟩
    exact ⟨j,present,Bool.and_eq_true_iff.mpr ⟨atA c pc,hc⟩,Bool.and_eq_true_iff.mpr ⟨atA d pd,hd⟩⟩
  cases edge : adjacent g a.1 b.1 with
  | false =>
    exact produce paint (Or.inl edge)
      ((allowed_colours free.noLoop hb (p.present c) _ _).mpr (Or.inr pc))
      ((allowed_colours free.noLoop hb (p.present d) _ _).mpr (Or.inr pd))
  | true =>
    obtain ⟨next,diff,_⟩ := spare paint paint
    have noTriangle (e : Color) : adjacent g b.1 (p.site e).1 = false :=
      Bool.eq_false_iff.mpr (fun near => free.noTriangle edge near ((adjacent_symm _ _ _).trans (p.link e)))
    exact produce next (Or.inr diff.symm)
      ((allowed_colours free.noLoop hb (p.present c) _ _).mpr (Or.inl (noTriangle c)))
      ((allowed_colours free.noLoop hb (p.present d) _ _).mpr (Or.inl (noTriangle d)))

private theorem pair_survives {g : Graph} (free : ShortCycleFree g) {a b : Site}
    (ha : a ∈ sites g) (hb : b ∈ sites g) (p : Tripod g a b) (c d : Color) :
    let t : Task := (board g,(vertex a,vertex b))
    (offer (p.site c) c,offer (p.site d) d) ∈ (ChoicePairProjection.project t (ChoicePairProjection.read t)).2 := by
  let t : Task := (board g,(vertex a,vertex b))
  have base : allowed (board g) (offer (p.site c) c) (offer (p.site d) d) = true := by
    apply (allowed_colours free.noLoop (p.present c) (p.present d) _ _).mpr
    by_cases same : c = d
    · subst d
      exact Or.inl (no_loop free.noLoop (p.site c).1)
    · exact Or.inr same
  have x : (p.site c).2 ∈ (outside t.1 t.2).map Prod.fst :=
    List.mem_map_of_mem (tripod_outside ha hb p c)
  have y : (p.site d).2 ∈ (outside t.1 t.2).map Prod.fst :=
    List.mem_map_of_mem (tripod_outside ha hb p d)
  have yes : ChoicePairProjection.keep t (joints t.1 t.2) ((ChoicePairProjection.read t).2.2.map Prod.fst)
      (offer (p.site c) c,offer (p.site d) d) = true := by
    unfold ChoicePairProjection.keep
    split
    · obtain ⟨j,listed,both⟩ := tripod_pair_supported free ha hb p c d
      exact List.any_eq_true.mpr ⟨j,listed,Bool.and_eq_true_iff.mpr both⟩
    · rfl
  apply List.mem_filter.mpr
  refine ⟨((allowed_exact ..).mp base).1,?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr x,
    List.contains_iff_mem.mpr y⟩,yes⟩

theorem pair_obstruction {g : Graph} (free : ShortCycleFree g) (minimum : Dense g) {a b : Site}
    (ha : a ∈ sites g) (hb : b ∈ sites g) :
    let t : Task := (board g,(vertex a,vertex b))
    let f := ChoicePairProjection.read t
    3 ≤ f.2.2.length ∧
      Obstruction (ChoicePairProjection.project t f)
        (masks t (family t.1 f.2.2) f.2.1) (family t.1 f.2.2) := by
  obtain ⟨p⟩ := tripod minimum ha b
  let t : Task := (board g,(vertex a,vertex b))
  let f := ChoicePairProjection.read t
  let pool := family t.1 f.2.2
  have atBoundary (c : Color) : vertex (p.site c) ∈ f.2.2 := tripod_boundary free.noLoop ha hb p c
  have nodes : ((List.finRange 3).map fun c => vertex (p.site c)).Nodup := by
    apply (List.nodup_finRange _).map
    intro c d eq
    exact p.distinct (congrArg Prod.fst (site_for_id (p.present c) (p.present d) (congrArg Prod.fst eq)))
  have length := nodes.length_le_of_subset (fun _ hv => by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
    exact atBoundary c)
  have few : 3 ≤ f.2.2.length := by simpa only [List.length_map,List.length_finRange] using length
  refine ⟨few,tripodOffers p,?_,?_,?_⟩
  · intro e he
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨vertex (p.site c),atBoundary c,List.mem_map_of_mem (offer_spec.mpr ⟨c,rfl⟩)⟩,
      (live_exact.mp (live_colour free.noLoop (p.present c) c)).2⟩
  · intro e he v hv
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
    apply coexist_exact.mpr
    refine ⟨?_,(allowed_exact ..).mpr ⟨pair_survives free ha hb p c d,pair_survives free ha hb p d c⟩⟩
    by_cases same : (p.site c).2 = (p.site d).2
    · have eq := p.distinct (congrArg Prod.fst (site_for_id (p.present c) (p.present d) same))
      exact Or.inr (eq ▸ rfl)
    · exact Or.inl same
  · intro m hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hm)
    obtain ⟨c,fstEq⟩ := offer_spec.mp (live_exact.mp (joints_spec.mp hj).1).1
    refine ⟨offer (p.site c) c,List.mem_map_of_mem (List.mem_finRange c),?_⟩
    intro seen
    have left := (Bool.and_eq_true_iff.mp (List.mem_filter.mp seen).2).1
    change allowed (board g) (a.2,j.1) (offer (p.site c) c) = true at left
    rw [fstEq] at left
    have impossible := (allowed_colours free.noLoop ha (p.present c) c c).mp left
    simp [p.link c] at impossible

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame
