import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairPath

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 1900000

private def scaleLoad (k : Nat) (d : Nat × Nat) : Nat × Nat := (d.1,k*d.2)
private def raiseWire (k : Nat) (w : Key × Nat) : Key × Nat := (w.1,k*w.2+1)

private theorem scaled_mass (k : Nat) (ds : Demands) (s : Nat → Bool) :
    mass (ds.map (scaleLoad k)) s = k*mass ds s := by
  unfold mass
  rw [List.map_map,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  cases h : s d.1 <;> simp [scaleLoad,h]

private theorem raised_capacity (k : Nat) (ws : Wires) (s : Nat → Bool) :
    k*capacity ws s ≤ capacity (ws.map (raiseWire k)) s ∧
      capacity (ws.map (raiseWire k)) s ≤ k*capacity ws s+ws.length := by
  induction ws with
  | nil => simp [capacity]
  | cons w ws ih =>
    have front : capacity (w::ws) s = (if s w.1.1 != s w.1.2 then w.2 else 0)+capacity ws s := rfl
    have added : capacity (raiseWire k w :: ws.map (raiseWire k)) s =
        (if s w.1.1 != s w.1.2 then k*w.2+1 else 0)+capacity (ws.map (raiseWire k)) s := rfl
    rw [List.map_cons,front,added,List.length_cons]
    cases (s w.1.1 != s w.1.2) <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,Nat.mul_add] <;> omega

/-- Scale by more than the number of edges so that adding one to each edge preserves strict
    cut violations, including witnesses whose original deficit was exactly one. -/
private theorem raising_preserves_violation (q : Network) {k : Nat} (size : q.2.length < k) (side : Nat → Bool) :
    violates (q.1.map (scaleLoad k),q.2.map (raiseWire k)) side ↔ violates q side := by
  have caps := raised_capacity k q.2 side
  have one {c m : Nat} (h : c < m) : k*c+k ≤ k*m := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
  have reflects {c m : Nat} (h : k*c < k*m) : c < m := by
    by_contra off
    exact (not_lt_of_ge (Nat.mul_le_mul_left k (Nat.le_of_not_gt off))) h
  change capacity (q.2.map (raiseWire k)) side <
    min (mass (q.1.map (scaleLoad k)) side) (mass (q.1.map (scaleLoad k)) (fun v => !side v)) ↔ _
  rw [scaled_mass,scaled_mass,lt_min_iff]
  change (_ ∧ _) ↔ capacity q.2 side < min _ _
  rw [lt_min_iff]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨reflects (lt_of_le_of_lt caps.1 a),reflects (lt_of_le_of_lt caps.1 b)⟩
  · rintro ⟨a,b⟩
    have x := one a
    have y := one b
    constructor <;> omega

private def raisedStations (xs : Stations) : Stations :=
  xs.map fun d => ((xs.length+1)*d.1,(xs.length+1)*d.2+1)

private theorem raised_path_network (xs : Stations) :
    pathNetwork (raisedStations xs) =
      ((pathNetwork xs).1.map (scaleLoad (xs.length+1)),(pathNetwork xs).2.map (raiseWire (xs.length+1))) := by
  simp only [pathNetwork,raisedStations,List.zipIdx_map,List.length_map,List.filter_map,List.map_map,Function.comp_def,
    scaleLoad,raiseWire]
  rfl

private theorem raised_path_positive (xs : Stations) : PositivePath (raisedStations xs) := by
  intro w hw
  rw [raised_path_network] at hw
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hw
  simp [raiseWire]

theorem violating_path_has_initial_side (xs : Stations) :
    pathNetwork xs ∈ ViolatingCut ↔ ∃ i < xs.length, violates (pathNetwork xs) (initialSide i) := by
  have size : (pathNetwork xs).2.length < xs.length+1 := by
    simp only [pathNetwork,List.length_map]
    apply Nat.lt_succ_of_le
    simpa only [List.length_zipIdx] using
      (List.length_filter_le (p := fun p => decide (p.2+1 < xs.length)) (l := xs.zipIdx))
  have agrees (s : Nat → Bool) : violates (pathNetwork (raisedStations xs)) s ↔ violates (pathNetwork xs) s := by
    rw [raised_path_network]
    exact raising_preserves_violation _ size s
  have same : pathNetwork xs ∈ ViolatingCut ↔ pathNetwork (raisedStations xs) ∈ ViolatingCut := by
    change ¬ CutPays (pathNetwork xs).1 (pathNetwork xs).2 ↔
      ¬ CutPays (pathNetwork (raisedStations xs)).1 (pathNetwork (raisedStations xs)).2
    rw [cut_counterexample_iff,cut_counterexample_iff]
    exact exists_congr (fun s => (lt_min_iff.symm.trans ((agrees s).symm.trans lt_min_iff)))
  have test := violating_path_has_prefix (raised_path_positive xs)
  rw [← same] at test
  have length : (raisedStations xs).length = xs.length := by simp [raisedStations]
  rw [length] at test
  exact test.trans (exists_congr (fun i => and_congr_right (fun _ => agrees (initialSide i))))

theorem check_all_path_prefixes_exact (xs : Stations) :
    checkPrefixes xs = true ↔ CutPays (pathNetwork xs).1 (pathNetwork xs).2 := by
  have read (i : Nat) : (fun v => (List.range i).contains v) = initialSide i := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [initialSide]
  simp only [checkPrefixes,List.all_eq_true,List.mem_range,Bool.not_eq_true',checkCut,read]
  have no (i : Nat) : decide (violates (pathNetwork xs) (initialSide i)) = false ↔
      ¬ violates (pathNetwork xs) (initialSide i) := by simp
  simp only [no]
  constructor
  · intro every
    by_contra none
    obtain ⟨i,room,bad⟩ := (violating_path_has_initial_side xs).mp none
    exact every i room bad
  · intro good i room bad
    exact ((violating_path_has_initial_side xs).mpr ⟨i,room,bad⟩) good

#print axioms violating_path_has_initial_side
#print axioms check_all_path_prefixes_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
