import ResidualColourCrownSaturation

namespace CanonicalResidual.ColourApexFold.CrownAdmission

open CrownLift (lift lift_scoped lift_loopless live_code lift_neighbour_avoiding)
open CrownFrame (frame frame_scoped frame_without_isolates center_live)
open CrownRecovery (nonisolated nonisolated_exact recovered_cardinality lifted_cardinality_lower)

set_option maxHeartbeats 400000

theorem framed_lift_shrinks {g : Graph} {t : Nat} (width : 4 ≤ t)
    (scope : PairQuotient.ScopedEdges g) (loopless : ∀ e ∈ g.2,e.1 ≠ e.2) :
    tryShrink (lift t (frame g)) = some (CrownRecovery.compress (lift t (frame g))) := by
  let h := lift t (frame g)
  have unique : h.1.Nodup := List.nodup_dedup _
  have edges : PairQuotient.ScopedEdges h := lift_scoped (frame_scoped scope) t
  have normal := prepare_identity unique edges
  have checked : check (Plan.make h).prepare = true :=
    (check_exact _).mpr (lift_admitted width scope loopless)
  have count := recovered_cardinality g (t := t) (by omega)
  have atLeast := lifted_cardinality_lower g (t := t)
  have inputPositive : 0 < h.1.length := List.length_pos_of_mem
    (live_code (center_live g) (show 0 < t by omega))
  have smaller : (CrownRecovery.compress h).1.length < h.1.length := by
    change (CrownRecovery.compress (lift t (frame g))).1.length < (lift t (frame g)).1.length
    rw [count]
    have twice := (Nat.mul_le_mul_right (nonisolated g).length (show 2 ≤ t by omega)).trans atLeast
    change 0 < (lift t (frame g)).1.length at inputPositive
    omega
  change tryShrink h = some (CrownRecovery.compress h)
  unfold tryShrink
  rw [normal]
  change (if check (Plan.make h).prepare &&
    decide ((CrownRecovery.compress h).1.length < h.1.length)
    then some (CrownRecovery.compress h) else none) = _
  simp [checked,smaller]

theorem nested_lift_first_output (g : Graph) {inner outer : Nat} (width : 4 ≤ outer)
    (scope : PairQuotient.ScopedEdges g) :
    let h := lift inner (frame g)
    tryShrink (lift outer (frame h)) = some (CrownRecovery.compress (lift outer (frame h))) :=
  framed_lift_shrinks width (lift_scoped (frame_scoped scope) _) (lift_loopless _ _)

theorem nested_lift_first_count (g : Graph) {inner outer : Nat} (innerWide : 2 < inner) (outerWide : 2 < outer) :
    let h := lift inner (frame g)
    (CrownRecovery.compress (lift outer (frame h))).1.length = h.1.length := by
  let h := lift inner (frame g)
  have full : nonisolated h = h.1 := by
    have unique : h.1.Nodup := List.nodup_dedup _
    unfold nonisolated
    rw [unique.dedup]
    apply List.filter_eq_self.mpr
    intro v hv
    obtain ⟨w,hw,_,edge⟩ := lift_neighbour_avoiding (frame_without_isolates g) [] (by simpa using innerWide) hv
    have seen : w ∈ CrownRecovery.neighbours h v := CrownRecovery.mem_neighbours.mpr ⟨hw,edge⟩
    have notEmpty := List.ne_nil_of_mem seen
    simpa using notEmpty
  change (CrownRecovery.compress (lift outer (frame h))).1.length = h.1.length
  rw [recovered_cardinality h outerWide,full]

end CanonicalResidual.ColourApexFold.CrownAdmission
