import ResidualAffineObservationRankSharedZeroTerminal
import ResidualAffinePhaseMaskRankOneCore
import ResidualAffinePhaseMaskRankOneClosureNative

/-! Exact rank accounting for pins promoted before shared cut search. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open RankOneClosure (close)

set_option maxHeartbeats 2450000
set_option maxRecDepth 15500

def newRows (q : Query) : Equations := (close q).1.filter fun e => !q.1.contains e

def promoted (q : Query) : List Nat := XORSAT.labels (newRows q)

private theorem new_kind {q : Query} {e : Eqn} (used : e ∈ newRows q) :
    e.vars = [] ∨ ∃ l ∈ q.2.flatten,e = AffineClauseLearning.pin l := by
  obtain ⟨inClose,fresh⟩ := List.mem_filter.mp used
  have contained := (RankOneClosure.iterate_scope q q.2.length).1 inClose
  rcases List.mem_append.mp contained with old | available
  · simp [old] at fresh
  · rcases List.mem_cons.mp available with rfl | rest
    · exact Or.inl rfl
    · rcases List.mem_cons.mp rest with rfl | written
      · exact Or.inl rfl
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp written
        exact Or.inr ⟨l,by rwa [List.flatten_eq_flatMap],rfl⟩

/-- The counted pins use only the original ordinary scope. -/
theorem promoted_visible (q : Query) : promoted q ⊆ q.2.distinctVars := by
  intro v hv
  obtain ⟨e,he,contains⟩ := XORSAT.mem_labels.mp hv
  rcases new_kind he with empty | ⟨l,hin,rfl⟩
  · simp [empty] at contains
  · have same : v = l.1 := List.mem_singleton.mp contains
    subst v
    obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp hin
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

/-- With a live closed board, promoting rows fixes precisely the named readings
    of the original affine board. This statement is about affine models only. -/
theorem board_pin_equiv {q : Query} {a : Assignment} (seed : (close q).1.Holds a) (b : Assignment) :
    (close q).1.Holds b ↔ q.1.Holds b ∧ ∀ v ∈ promoted q, b v = a v := by
  constructor
  · intro h
    refine ⟨RankOneClosure.iterate_board q q.2.length b h,?_⟩
    intro v hv
    obtain ⟨e,used,labels⟩ := XORSAT.mem_labels.mp hv
    have existsRow := (List.mem_filter.mp used).1
    rcases new_kind used with empty | ⟨l,_,rfl⟩
    · simp [empty] at labels
    · have same : v = l.1 := List.mem_singleton.mp labels
      subst v
      have x := (AffineClauseVolume.pin_holds b l).mp (h _ existsRow)
      have y := (AffineClauseVolume.pin_holds a l).mp (seed _ existsRow)
      exact x.trans y.symm
  · rintro ⟨base,agreements⟩ e used
    by_cases inOld : e ∈ q.1
    · exact base e inOld
    · have inNew : e ∈ newRows q := List.mem_filter.mpr ⟨used,by simp [inOld]⟩
      have same : e.vars.map b = e.vars.map a := List.map_congr_left fun v hv =>
        agreements v (XORSAT.mem_labels.mpr ⟨e,inNew,hv⟩)
      change ((e.vars.map b).sum : Bool) = e.rhs
      rw [same]
      exact seed e used

theorem equal_models_same_rank {F G : Equations} {scope : List Nat} (live : XORSAT.Satisfiable F)
    (equiv : ∀ a : Assignment, F.Holds a ↔ G.Holds a) : rank F scope = rank G scope := by
  obtain ⟨a,ha⟩ := live
  have other : XORSAT.Satisfiable G := ⟨a,(equiv a).mp ha⟩
  apply Nat.le_antisymm
  · exact cutBasis_minimal ⟨a,ha⟩ scope (cutBasis G scope)
      (fun x y hx hy same => cutBasis_determines (cut := scope) ((equiv x).mp hx) ((equiv y).mp hy) same)
  · exact cutBasis_minimal other scope (cutBasis F scope)
      (fun x y hx hy same => cutBasis_determines (cut := scope) ((equiv x).mpr hx) ((equiv y).mpr hy) same)

/-- Before dropping now-unobserved names, the exact rank loss is the rank of the promoted pins. -/
theorem rank_promoted_add {q : Query} (live : XORSAT.Satisfiable (close q).1) :
    rank q.1 (promoted q) + rank (close q).1 q.2.distinctVars = observationRank q := by
  obtain ⟨a,ha⟩ := live
  have before : q.1.Holds a := ((board_pin_equiv ha a).mp ha).1
  let cuts := cutBasis q.1 (promoted q)
  let word := cuts.map a
  have length : word.length = cuts.length := List.length_map _
  have witness : (phaseBoard q cuts word).Holds a :=
    (holds_append ..).mpr ⟨(phasePins_exact length a).mpr rfl,before⟩
  have equality (b : Assignment) : (close q).1.Holds b ↔ (phaseBoard q cuts word).Holds b :=
    (board_pin_equiv ha b).trans (phase_scope_exact (cut := promoted q) length witness b).symm
  rw [equal_models_same_rank (scope := q.2.distinctVars) ⟨a,ha⟩ equality]
  exact rank_phase_add (q := q) ⟨a,before⟩ (promoted_visible q) length

theorem residual_rank_bound {q : Query} (live : XORSAT.Satisfiable (close q).1) :
    rank q.1 (promoted q) + observationRank (close q) ≤ observationRank q := by
  have sub := (RankOneClosure.iterate_scope q q.2.length).2.1
  have scope : (close q).2.distinctVars ⊆ q.2.distinctVars := by
    intro v used
    obtain ⟨c,hr,s,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,sub.subset hr,s,lit⟩)
  exact (Nat.add_le_add_left (rank_mono_scope (close q).1 live scope) _).trans
    (rank_promoted_add live).le

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed