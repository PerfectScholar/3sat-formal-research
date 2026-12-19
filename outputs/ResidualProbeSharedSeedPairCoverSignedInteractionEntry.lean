import ResidualProbeSharedSeedPairCoverSignedInteractionCut

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

abbrev Query := List Term × Nat

def prepare (q : Query) : Option Query :=
  let rows := merge q.1
  (findFrame rows).map fun flip => (rows.map (conditioned flip.contains),q.2)

theorem prepare_sound {q p : Query} (found : prepare q = some p) :
    (∀ r ∈ p.1, r.1.1 = r.1.2 ∨ Submodular r.2) ∧
      (within q.1 q.2 ↔ within p.1 p.2) := by
  obtain ⟨flip,paint,rfl⟩ := Option.map_eq_some_iff.mp found
  have valid := frame_found paint
  refine ⟨?_,?_⟩
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact valid a ha
  · constructor
    · rintro ⟨a,ha⟩
      refine ⟨switch flip.contains a,?_⟩
      simp only [conditioned_score,switch_involution,merge_preserves_score]
      exact ha
    · rintro ⟨a,ha⟩
      refine ⟨switch flip.contains a,?_⟩
      simpa only [conditioned_score,merge_preserves_score] using ha

theorem prepare_missing (q : Query) : prepare q = none ↔ ¬ ∃ a, Compatible (merge q.1) a := by
  unfold prepare
  rw [← frame_missing]
  cases h : findFrame (merge q.1) <;> simp [h]

def threshold (p : Query) : Nat := 2*p.2+cutOffset p.1

def decidePrepared (p : Query) : Bool := decide (minimumCutCost p.1 ≤ threshold p)

def solve (q : Query) : Option Bool := (prepare q).map decidePrepared

theorem solve_exact {q : Query} {b : Bool} (answer : solve q = some b) :
    b = true ↔ within q.1 q.2 := by
  obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp answer
  have valid := prepare_sound found
  have correct := (minimum_cut_threshold p.1 p.2 valid.1).trans valid.2.symm
  exact ⟨fun yes => correct.mp (of_decide_eq_true yes),
    fun yes => decide_eq_true (correct.mpr yes)⟩

theorem solve_missing (q : Query) : solve q = none ↔ ¬ ∃ a, Compatible (merge q.1) a := by
  rw [← prepare_missing]
  cases h : prepare q <;> simp [solve,h]

def denseCapacities (as : List Arc) (n : Nat) : List Nat :=
  (List.range n).flatMap fun u => (List.range n).map fun v => capacity as u v

def words (rows : List Term) : List Nat :=
  let ns := names rows
  let n := ns.length+2
  n::0::1::denseCapacities (arcs ns rows) n

def machineInput (q : Query) : Option (List Nat × Nat) :=
  (prepare q).map fun p => (words p.1,threshold p)

theorem arc_count (ns : List Nat) (rows : List Term) : (arcs ns rows).length ≤ 6*rows.length := by
  induction rows with
  | nil => simp [arcs]
  | cons r tail ih =>
    have bound : (arcsFor ns r).length ≤ 6 := by
      by_cases eq : r.1.1 = r.1.2 <;> simp [arcsFor,eq]
    change (arcsFor ns r++arcs ns tail).length ≤ _
    rw [List.length_append]
    simp only [List.length_cons]
    omega

theorem wire_count (rows : List Term) : (words rows).length = 3+((names rows).length+2)^2 := by
  have h (as : List Arc) (n : Nat) (us : List Nat) :
      (us.flatMap fun u => (List.range n).map fun v => capacity as u v).length = us.length*n := by
    induction us with
    | nil => simp
    | cons u tail ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp [words,denseCapacities,h,pow_two]
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
