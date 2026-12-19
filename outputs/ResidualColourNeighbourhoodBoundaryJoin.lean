import ResidualColourNeighbourhoodBoundaryAffine
import ResidualAffinePhaseMaskGramAlternationGuardedEnvelopeNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Proper adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (Table indicator)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
open NeighbourhoodBoundary.Affine (encodeSummary readPaint paintBits)

set_option maxRecDepth 18500
set_option maxHeartbeats 1550000

abbrev Site := Graph × List Nat
abbrev Bank := List Site
abbrev Report := Equations × Bool

def fromSystems (systems : List Equations) : Table :=
  systems.map fun F => (F,1)

theorem from_systems_support (systems : List Equations) (a : Nat → Bool) :
    SignedCoverStream.value a (fromSystems systems) ≠ 0 ↔ ∃ F ∈ systems, F.Holds a := by
  classical
  have nonneg (xs : List Equations) : 0 ≤ SignedCoverStream.value a (fromSystems xs) := by
    induction xs with
    | nil => simp [SignedCoverStream.value,fromSystems]
    | cons F xs ih =>
      by_cases holds : F.Holds a
      · change 0 ≤ indicator F a * 1 + SignedCoverStream.value a (fromSystems xs)
        simp only [indicator,holds,ite_true,mul_one]
        omega
      · change 0 ≤ indicator F a * 1 + SignedCoverStream.value a (fromSystems xs)
        simp only [indicator,holds,ite_false,zero_mul,zero_add]
        exact ih
  induction systems with
  | nil => simp [SignedCoverStream.value,fromSystems]
  | cons F rest ih =>
    change indicator F a * 1 + SignedCoverStream.value a (fromSystems rest) ≠ 0 ↔ _
    have split : (∃ G ∈ F :: rest, G.Holds a) ↔ F.Holds a ∨ ∃ G ∈ rest, G.Holds a := by
      constructor
      · rintro ⟨G,used,on⟩
        rcases List.mem_cons.mp used with rfl | tail
        · exact Or.inl on
        · exact Or.inr ⟨G,tail,on⟩
      · rintro (first | ⟨G,tail,on⟩)
        · exact ⟨F,List.mem_cons_self,first⟩
        · exact ⟨G,List.mem_cons_of_mem _ tail,on⟩
    rw [split]
    by_cases holds : F.Holds a
    · have above := nonneg rest
      simp only [indicator,holds,ite_true,one_mul,true_or,iff_true]
      omega
    · simpa only [indicator,holds,ite_false,zero_mul,zero_add,false_or] using ih

def condition (base : Equations) (table : Table) : Table :=
  table.map fun entry => (base ++ entry.1,entry.2)

open Classical in
theorem condition_value (base : Equations) (table : Table) (a : Nat → Bool) :
    SignedCoverStream.value a (condition base table) = if base.Holds a then SignedCoverStream.value a table else 0 := by
  induction table with
  | nil => simp [condition,SignedCoverStream.value]
  | cons entry tail ih =>
    change indicator (base ++ entry.1) a * entry.2 + SignedCoverStream.value a (condition base tail) =
      if base.Holds a then indicator entry.1 a * entry.2 + SignedCoverStream.value a tail else 0
    rw [ih]
    by_cases yes : base.Holds a <;> simp [indicator,holds_append,yes]

theorem condition_support (base : Equations) (table : Table) (a : Nat → Bool) :
    SignedCoverStream.value a (condition base table) ≠ 0 ↔ base.Holds a ∧ SignedCoverStream.value a table ≠ 0 := by
  classical
  rw [condition_value]
  by_cases yes : base.Holds a <;> simp [yes]

/-- The Boolean records an exact collapse. Without it the result is still an affine relaxation. -/
def compress (table : Table) : Report :=
  match Support.hull table with
  | none => (Envelope.impossible,true)
  | some H => (H,energy (errorTerms (H,table)) == 0)

theorem compress_contains (table : Table) (a : Nat → Bool) (live : SignedCoverStream.value a table ≠ 0) :
    (compress table).1.Holds a := by
  cases h : Support.hull table with
  | none => exact (live ((Support.hull_none table).mp h a)).elim
  | some H => exact (by simpa only [compress,h] using (Support.hull_exact h).1 a live)

theorem compress_exact {table : Table} (flag : (compress table).2 = true) (a : Nat → Bool) :
    (compress table).1.Holds a ↔ SignedCoverStream.value a table ≠ 0 := by
  classical
  cases h : Support.hull table with
  | none =>
    exact ⟨fun on => (Envelope.impossible_never a (by simpa only [compress,h] using on)).elim,
      fun live => (live ((Support.hull_none table).mp h a)).elim⟩
  | some H =>
    have zero : energy (errorTerms (H,table)) = 0 := beq_iff_eq.mp (by simpa only [compress,h] using flag)
    have law := (error_exact H table).mp zero
    have weight : anchorWeight (H,table) ≠ 0 := by
      intro empty
      have allZero (b : Nat → Bool) : SignedCoverStream.value b table = 0 := by
        rw [law b]
        simp [SignedCoverStream.value,empty]
      rw [(Support.hull_none table).mpr allZero] at h
      contradiction
    refine ⟨fun holds => ?_,compress_contains table a⟩
    have fits : H.Holds a := by simpa only [compress,h] using holds
    rw [law a]
    simpa [SignedCoverStream.value,indicator,fits] using weight

theorem compress_uniform {table : Table} {F : Equations} {weight : Int}
    (balanced : ∀ a, SignedCoverStream.value a table = SignedCoverStream.value a [(F,weight)]) : (compress table).2 = true := by
  obtain ⟨reported,got⟩ := Support.recognize_complete balanced
  cases hull : Support.hull table with
  | none => simp only [compress,hull]
  | some H =>
    by_cases exactCover : energy (errorTerms (H,table)) = 0
    · simp only [compress,hull,exactCover,beq_self_eq_true]
    · simp only [Support.recognize,hull,ite_eq_right exactCover] at got
      contradiction

def commonBase (tables : List Table) : Equations := tables.flatMap Envelope.join

def refine (base : Equations) (tables : List Table) : List Report :=
  tables.map fun t => compress (condition base t)

def joined (base : Equations) (reports : List Report) : Equations :=
  base ++ reports.flatMap Prod.fst

def TablesHold (tables : List Table) (a : Nat → Bool) : Prop :=
  ∀ table ∈ tables, SignedCoverStream.value a table ≠ 0

theorem common_base_contains {tables : List Table} {a : Nat → Bool} (model : TablesHold tables a) :
    (commonBase tables).Holds a := by
  intro e used
  obtain ⟨t,seen,inside⟩ := List.mem_flatMap.mp used
  exact Envelope.join_contains t a (model t seen) e inside

theorem joined_contains {tables : List Table} {a : Nat → Bool} (model : TablesHold tables a) :
    (joined (commonBase tables) (refine (commonBase tables) tables)).Holds a := by
  have base := common_base_contains model
  apply (holds_append ..).mpr
  refine ⟨base,?_⟩
  intro e used
  obtain ⟨r,listed,inside⟩ := List.mem_flatMap.mp used
  obtain ⟨t,seen,rfl⟩ := List.mem_map.mp listed
  exact compress_contains _ a ((condition_support ..).mpr ⟨base,model t seen⟩) e inside

theorem joined_exact_of_flags (tables : List Table) (flags : (refine (commonBase tables) tables).all Prod.snd = true)
    (a : Nat → Bool) : (joined (commonBase tables) (refine (commonBase tables) tables)).Holds a ↔ TablesHold tables a := by
  refine ⟨fun model t seen => ?_,joined_contains⟩
  let b := commonBase tables
  let r := compress (condition b t)
  have listed : r ∈ refine b tables := List.mem_map_of_mem seen
  have exactReport : r.2 = true := List.all_eq_true.mp flags r listed
  have fits : r.1.Holds a := fun e used =>
    ((holds_append ..).mp model).2 e (List.mem_flatMap.mpr ⟨r,listed,used⟩)
  exact ((condition_support ..).mp ((compress_exact exactReport a).mp fits)).2

def fromBase (base : Equations) (tables : List Table) : Option Bool :=
  if XORSAT.solve base then
    let reports := refine base tables
    if XORSAT.solve (joined base reports) then
      if reports.all Prod.snd then some true else none
    else some false
  else some false

def solveTables (tables : List Table) : Option Bool := fromBase (commonBase tables) tables

theorem solve_tables_exact {tables : List Table} {answer : Bool} (found : solveTables tables = some answer) :
    answer = true ↔ ∃ a, TablesHold tables a := by
  let base := commonBase tables
  let reports := refine base tables
  change (if XORSAT.solve base then
      if XORSAT.solve (joined base reports) then
        if reports.all Prod.snd then some true else none
      else some false else some false) = some answer at found
  by_cases ready : XORSAT.solve base = true
  · rw [ite_eq_left ready] at found
    by_cases result : XORSAT.solve (joined base reports) = true
    · rw [ite_eq_left result] at found
      have exactness : reports.all Prod.snd = true := by
        by_contra fail
        rw [ite_eq_right fail] at found
        contradiction
      rw [ite_eq_left exactness] at found
      rw [← Option.some.inj found]
      obtain ⟨a,h⟩ := (XORSAT.solve_eq_true_iff _).mp result
      exact ⟨fun _ => ⟨a,(joined_exact_of_flags tables exactness a).mp h⟩,fun _ => rfl⟩
    · rw [ite_eq_right result] at found
      rw [← Option.some.inj found]
      exact iff_of_false Bool.false_ne_true
        (fun ⟨a,model⟩ => result ((XORSAT.solve_eq_true_iff _).mpr ⟨a,joined_contains model⟩))
  · rw [ite_eq_right ready] at found
    rw [← Option.some.inj found]
    exact iff_of_false Bool.false_ne_true
      (fun ⟨a,model⟩ => ready ((XORSAT.solve_eq_true_iff _).mpr ⟨a,common_base_contains model⟩))

def siteTable (site : Site) : Table :=
  fromSystems ((summaries site.1 site.2).map (encodeSummary site.2))

def solve (sites : Bank) : Option Bool := solveTables (sites.map siteTable)

def Represented (sites : Bank) : Prop :=
  ∃ paint : Nat → Fin 3, ∀ site ∈ sites,
    ∃ third ∈ [] :: NeighbourhoodThird.rootCandidates site.1, Extends ((site.1,third),site.2) paint

theorem solve_exact {sites : Bank} {answer : Bool}
    (legal : ∀ site ∈ sites, Scoped site.1 ∧ site.2 ⊆ site.1.1) (found : solve sites = some answer) :
    answer = true ↔ Represented sites := by
  rw [solve_tables_exact found]
  constructor
  · rintro ⟨a,model⟩
    refine ⟨readPaint a,fun site used => ?_⟩
    obtain ⟨scope,boundary⟩ := legal site used
    have good : SignedCoverStream.value a (siteTable site) ≠ 0 := model _ (List.mem_map_of_mem used)
    obtain ⟨F,listed,correct⟩ := (from_systems_support ..).mp good
    obtain ⟨r,reported,rfl⟩ := List.mem_map.mp listed
    exact (summaries_exact scope boundary _).mp
      ⟨r,reported,Affine.encode_summary_reads (Affine.summaries_regular reported) correct⟩
  · rintro ⟨paint,model⟩
    refine ⟨paintBits paint,fun t used => ?_⟩
    obtain ⟨site,listed,rfl⟩ := List.mem_map.mp used
    obtain ⟨scope,boundary⟩ := legal site listed
    obtain ⟨r,reported,fits⟩ := (summaries_exact scope boundary _).mpr (model site listed)
    exact (from_systems_support ..).mpr
      ⟨encodeSummary site.2 r,List.mem_map_of_mem reported,
        Affine.encode_summary_lifts (Affine.summaries_regular reported) fits⟩

/-- Sites may share any number of names, provided every shared name is exposed. -/
structure SiteCover (g : Graph) (sites : Bank) : Prop where
  legal : ∀ p ∈ sites, Scoped p.1 ∧ p.2 ⊆ p.1.1
  names : ∀ p ∈ sites, p.1.1 ⊆ g.1
  edges : ∀ p ∈ sites, p.1.2 ⊆ g.2
  covers : ∀ e ∈ g.2, ∃ p ∈ sites, e ∈ p.1.2
  shared : ∀ p ∈ sites, ∀ q ∈ sites, p ≠ q → ∀ v ∈ p.1.1, v ∈ q.1.1 → v ∈ p.2 ∧ v ∈ q.2

def SiteClass (site : Site) (paint : Nat → Fin 3) : Prop :=
  ∃ third ∈ [] :: NeighbourhoodThird.rootCandidates site.1,
    ∀ v ∈ site.1.1, paint v = 2 ↔ v ∈ third

theorem represented_glues {g : Graph} {sites : Bank} (cover : SiteCover g sites) :
    Represented sites ↔ ∃ paint : Nat → Fin 3, Proper g paint ∧ ∀ p ∈ sites, SiteClass p paint := by
  classical
  constructor
  · rintro ⟨common,fits⟩
    have localModel (p : Site) (used : p ∈ sites) :
        ∃ localPaint : Nat → Fin 3, Proper p.1 localPaint ∧ SiteClass p localPaint ∧
          ∀ v ∈ p.2, localPaint v = common v := by
      obtain ⟨third,listed,paint,well,shade,agree⟩ := fits p used
      exact ⟨paint,well,⟨third,listed,shade⟩,agree⟩
    let localPaint (p : Site) (used : p ∈ sites) := Classical.choose (localModel p used)
    have localSpec (p : Site) (used : p ∈ sites) := Classical.choose_spec (localModel p used)
    let stitched (v : Nat) : Fin 3 :=
      if found : ∃ p ∈ sites, v ∈ p.1.1 then
        localPaint (Classical.choose found) (Classical.choose_spec found).1 v
      else common v
    have agrees (p : Site) (used : p ∈ sites) (v : Nat) (inside : v ∈ p.1.1) :
        stitched v = localPaint p used v := by
      have found : ∃ q ∈ sites, v ∈ q.1.1 := ⟨p,used,inside⟩
      let q := Classical.choose found
      obtain ⟨qUsed,qInside⟩ := Classical.choose_spec found
      change (if h : ∃ q ∈ sites, v ∈ q.1.1 then
        localPaint (Classical.choose h) (Classical.choose_spec h).1 v else common v) = _
      rw [dite_eq_left found]
      change localPaint q qUsed v = localPaint p used v
      by_cases same : q = p
      · have local_same {x y : Site} (eq : x = y) (hx : x ∈ sites) (hy : y ∈ sites) :
            localPaint x hx = localPaint y hy := by cases eq; rfl
        exact congrFun (local_same same qUsed used) v
      · obtain ⟨a,b⟩ := cover.shared q qUsed p used same v qInside inside
        exact ((localSpec q qUsed).2.2 v a).trans ((localSpec p used).2.2 v b).symm
    refine ⟨stitched,?_,?_⟩
    · have edge_ok (e : Nat × Nat) (used : e ∈ g.2) : stitched e.1 ≠ stitched e.2 := by
        obtain ⟨p,part,inside⟩ := cover.covers e used
        obtain ⟨a,b⟩ := (cover.legal p part).1 e inside
        rw [agrees p part e.1 a,agrees p part e.2 b]
        exact (localSpec p part).1 e.1 a e.2 b (adjacent_iff.mpr (Or.inl inside))
      intro u _ v _ edge
      exact (adjacent_iff.mp edge).elim (edge_ok (u,v)) (fun h => (edge_ok (v,u) h).symm)
    · intro p used
      obtain ⟨third,listed,shade⟩ := (localSpec p used).2.1
      refine ⟨third,listed,?_⟩
      intro v inside
      rw [agrees p used v inside]
      exact shade v inside
  · rintro ⟨paint,proper,classes⟩
    refine ⟨paint,fun p used => ?_⟩
    obtain ⟨third,listed,shade⟩ := classes p used
    refine ⟨third,listed,paint,?_,shade,fun _ _ => rfl⟩
    intro u hu v hv e
    exact proper u (cover.names p used hu) v (cover.names p used hv)
      (adjacent_iff.mpr ((adjacent_iff.mp e).imp
        (fun h => cover.edges p used h) (fun h => cover.edges p used h)))

theorem solve_covered_sites {g : Graph} {sites : Bank} (cover : SiteCover g sites) {answer : Bool}
    (found : solve sites = some answer) :
    answer = true ↔ ∃ paint : Nat → Fin 3, Proper g paint ∧ ∀ p ∈ sites, SiteClass p paint :=
  (solve_exact cover.legal found).trans (represented_glues cover)

#print axioms from_systems_support
#print axioms compress_exact
#print axioms compress_uniform
#print axioms joined_exact_of_flags
#print axioms solve_tables_exact
#print axioms solve_exact
#print axioms represented_glues
#print axioms solve_covered_sites

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join
