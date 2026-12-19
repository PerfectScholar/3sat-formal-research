import ResidualTernaryAffineHomogeneousHullJoin
import ResidualAffineRelativeBasisNative

/-! Projection keeps the selected labels, and independent rows are bounded by their augmented columns. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation

open Cslib.Logic.PL Cslib.Complexity
open AffinePivotDefect (F₂)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis
  (Aug augmented family compact compact_independent)
open Submodule Module

def Scoped (ns : Names) (g : Equations) : Prop := ∀ e ∈ g, e.vars.Nodup ∧ e.vars ⊆ ns

private theorem homogeneous_odd {i : Nat} {e : Eqn} {v : Nat}
    (used : v ∈ (homogeneous i e).vars) : v%2 = 1 := by
  cases pol : e.rhs
  · have fromCopy : v ∈ e.vars.map (copy i) := by
      simpa only [homogeneous,pol,Bool.false_eq_true,ite_false] using used
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp fromCopy
    unfold copy
    omega
  · have tags : v ∈ marker i :: e.vars.map (copy i) := by simpa only [homogeneous,pol,ite_true] using used
    rcases List.mem_cons.mp tags with rfl | fromCopy
    · unfold marker
      omega
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp fromCopy
      unfold copy
      omega

private theorem even_packed_labels {ns : Names} {fs : Systems} {v : Nat} (even : v%2 = 0)
    (occurs : v ∈ XORSAT.labels (packLive ns fs)) : ∃ x ∈ ns, visible x = v := by
  obtain ⟨e,seen,used⟩ := XORSAT.mem_labels.mp occurs
  change e ∈ oddRow fs :: (ns.map (wire fs) ++ fs.zipIdx.flatMap (fun p => p.1.map (homogeneous p.2))) at seen
  rcases List.mem_cons.mp seen with rfl | rest
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    unfold marker at even
    omega
  rcases List.mem_append.mp rest with links | cells
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp links
    change v ∈ visible x :: (indices fs).map (fun i => copy i x) at used
    rcases List.mem_cons.mp used with rfl | other
    · exact ⟨x,hx,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp other
      unfold copy at even
      omega
  · obtain ⟨p,_,source⟩ := List.mem_flatMap.mp cells
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp source
    have odd := homogeneous_odd used
    omega

theorem pairSummary_scoped (ns : Names) (q : PairQuery) : Scoped ns (pairSummary ns q) := by
  let board := compilePair ns q
  intro e seen
  have output : e ∈ (PhaseJoin.AffineRows.project board (privateNames board)).map undouble := seen
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp output
  have sc := PhaseJoin.AffineRows.project_board board (privateNames board) d hd
  have even (v : Nat) (uses : v ∈ d.vars) : v%2 = 0 := by
    by_contra odd
    have hidden : v ∈ privateNames board := List.mem_filter.mpr ⟨sc.subset uses,by simpa using odd⟩
    exact PhaseJoin.AffineRows.project_omits board _ hidden d hd uses
  constructor
  · apply List.Nodup.map_on _ (sc.nodup (XORSAT.nodup_labels board))
    intro u hu v hv distances
    have first := even u hu
    have second := even v hv
    change u/2 = v/2 at distances
    omega
  · intro n used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    obtain ⟨x,hx,code⟩ := even_packed_labels (ns := ns) (fs := liveSystems (literalSystems q))
      (even v hv) (sc.subset hv)
    rw [← code]
    have same : visible x / 2 = x := by unfold visible; omega
    rwa [same]

private def column (i : Option Nat) : Aug := LinearMap.proj i

theorem independent_length_le {ns : Names} {g : Equations} (fits : Scoped ns g)
    (independent : LinearIndependent F₂ (family g)) : g.length ≤ ns.length+1 := by
  let cols : List (Option Nat) := none :: ns.map some
  let key (i : Fin cols.length) : Aug := column (cols.get i)
  let span := Submodule.span F₂ (Set.range key)
  have member (o : Option Nat) (seen : o ∈ cols) : column o ∈ span := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp seen
    exact Submodule.subset_span ⟨⟨i,hi⟩,congrArg column eq⟩
  have sum_in (xs : Names) (included : xs ⊆ ns) :
      ((xs.map fun v => column (some v)).sum) ∈ span := by
    induction xs with
    | nil => exact span.zero_mem
    | cons v xs ih =>
      have first := member (some v) (List.mem_cons_of_mem _ (List.mem_map_of_mem (included List.mem_cons_self)))
      exact span.add_mem first (ih (fun w hw => included (List.mem_cons_of_mem _ hw)))
  have le : Submodule.span F₂ (Set.range (family g)) ≤ span := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have incl := (fits g[i] (List.getElem_mem i.isLt)).2
    have constant := member none List.mem_cons_self
    exact span.add_mem (sum_in g[i].vars incl) (span.smul_mem _ constant)
  let : FiniteDimensional F₂ span := FiniteDimensional.span_of_finite _ (Set.finite_range key)
  have exactRank := finrank_span_eq_card independent
  rw [Fintype.card_fin] at exactRank
  have dim := (Submodule.finrank_mono le).trans (finrank_range_le_card (R := F₂) key)
  rw [exactRank,Fintype.card_fin] at dim
  simpa [cols,Nat.add_comm] using dim

theorem compacted_length_le {ns : Names} {g : Equations} (fits : Scoped ns g)
    (compacted : ∃ old, compact old = g) : g.length ≤ ns.length+1 := by
  obtain ⟨old,rfl⟩ := compacted
  exact independent_length_le fits (compact_independent old)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
