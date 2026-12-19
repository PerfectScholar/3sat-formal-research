import ResidualColourPortPhaseJoinNative

namespace CanonicalResidual.ColourApexFold.PortPhaseJoin

set_option maxHeartbeats 120000

attribute [local irreducible] atPair inspect PortPhaseForce.run in
theorem scan_has_positive {g : Graph} {e : Edge} (live : e ∈ PairQuotient.candidates g)
    (answer : atPair (g,e) = some true) : scan g = some true := by
  obtain ⟨first,last,lt,_⟩ := PairQuotient.mem_candidates.mp live
  have model := (at_pair_exact (g := g) (e := e) first last lt.ne answer).mp rfl
  cases h : scan g with
  | none =>
    change (PairQuotient.candidates g).findSome? (fun z => atPair (g,z)) = none at h
    have missing := List.findSome?_eq_none_iff.mp h e live
    have impossible : (some true : Verdict) = none := answer.symm.trans missing
    cases impossible
  | some b => exact congrArg some ((scan_exact h).mpr model)

theorem finish_has_same {s : Table} (h : s.1 = some true) : finish s = some true := by
  change ColourDomain.combine s.1 s.2 = some true
  rw [h]
  rfl


attribute [local irreducible] scan inspect PortPhaseForce.run in
theorem solve_graph_accepts_from_phase {g h : Graph} {e : Edge}
    (fixed : PortPhaseForce.run g = h) (live : e ∈ PairQuotient.candidates h)
    (accepted : slot (inspect (h,e)) true = some true) : solveGraph g = some true :=
  (congrArg scan fixed).trans (scan_has_positive (g := h) (e := e) live
    (finish_has_same (s := inspect (h,e)) accepted))

end CanonicalResidual.ColourApexFold.PortPhaseJoin