import ResidualColourCyclicCover

namespace CanonicalResidual.ColourCyclicCover

open ColourApexFold (Graph adjacent)
open ColourApexFold.SquareParityPadding (Loopless)
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions.Sparse
  (asSimple LongCycles)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

section Walks

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

open SimpleGraph.Walk

/-- Consecutive edges never traverse the same edge in reverse. -/
private def Nonbacktracking : {u v : V} → G.Walk u v → Prop
  | _,_,.nil => True
  | u,_,.cons _ tail =>
    (match tail with
     | .nil => True
     | .cons (v := c) _ _ => u ≠ c) ∧ Nonbacktracking tail

private theorem projection_nonbacktracking (f : H →g G)
    (injectiveAt : ∀ {a b c : W}, H.Adj a b → H.Adj a c → f b = f c → b = c)
    {u v : W} (walk : H.Walk u v) (trail : walk.IsTrail) : Nonbacktracking (walk.map f) := by
  induction walk with
  | nil => trivial
  | @cons a b c edge tail ih =>
    have holds := (isTrail_cons edge tail).mp trail
    refine ⟨?_,ih holds.1⟩
    cases tail with
    | nil => trivial
    | @cons b d c next rest =>
      intro same
      obtain rfl : a = d := injectiveAt edge.symm next same
      apply holds.2
      simp [Sym2.eq_swap]

private theorem has_cycle_of_not_path [DecidableEq V] {u v : V} (walk : G.Walk u v)
    (clean : Nonbacktracking walk) (repeats : ¬ walk.IsPath) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ walk.length := by
  induction walk with
  | nil => exact (repeats IsPath.nil).elim
  | @cons a b c edge tail ih =>
    by_cases path : tail.IsPath
    · have hit : a ∈ tail.support := by
        by_contra absent
        exact repeats (path.cons absent)
      cases tail with
      | nil => exact (edge.ne (List.mem_singleton.mp hit)).elim
      | @cons b d c next rest =>
        have apart : a ≠ d := clean.1
        have later : a ∈ rest.support := (List.mem_cons.mp hit).resolve_left edge.ne
        let firstReturn := rest.takeUntil a later
        have nonempty : ¬ firstReturn.Nil := fun empty => apart ((nil_takeUntil rest later).mp empty).symm
        have longer : 0 < firstReturn.length := not_nil_iff_lt_length.mp nonempty
        let segment := (cons next rest).takeUntil a hit
        have hasPath : segment.IsPath := path.takeUntil hit
        have shape : segment = cons next firstReturn := takeUntil_cons later edge.ne.symm next
        have large : 3 ≤ (cons edge segment).length := by
          rw [shape]
          simp only [length_cons]
          omega
        have short : (cons edge segment).length ≤ (cons edge (cons next rest)).length :=
          Nat.succ_le_succ (length_takeUntil_le_length (cons next rest) hit)
        have tailPath : (cons edge segment).tail.IsPath := by
          rw [tail_cons]
          exact (isPath_copy segment _ _).mpr hasPath
        exact ⟨a,cons edge segment,isCycle_iff_isPath_tail_and_le_length.mpr ⟨tailPath,large⟩,short⟩
    · obtain ⟨x,c,cycle,bound⟩ := ih clean.2 path
      exact ⟨x,c,cycle,bound.trans (Nat.le_succ _)⟩

end Walks

/-- A locally injective projection cannot hide a shorter cycle in the lift. -/
theorem lift_long_cycles {g : Graph} {bound : Nat} (loopless : Loopless g)
    (long : LongCycles (asSimple g loopless) bound) :
    LongCycles (asSimple (lift g) (lift_loopless loopless)) bound := by
  let hom : asSimple (lift g) (lift_loopless loopless) →g asSimple g loopless :=
    ⟨base,fun {_ _} edge => adjacency_projects edge⟩
  intro v w cycle
  have clean := projection_nonbacktracking hom (fun xy xz he => local_injective loopless xy xz he) w cycle.isTrail
  have repeats : ¬ (w.map hom).IsPath := by
    intro path
    have zero := SimpleGraph.Walk.length_eq_zero_iff.mpr (SimpleGraph.Walk.isPath_iff_nil.mp path)
    rw [SimpleGraph.Walk.length_map] at zero
    have positive := cycle.three_le_length
    omega
  obtain ⟨x,c,cyc,small⟩ := has_cycle_of_not_path (w.map hom) clean repeats
  rw [SimpleGraph.Walk.length_map] at small
  exact (long x c cyc).trans_le small

end CanonicalResidual.ColourCyclicCover
