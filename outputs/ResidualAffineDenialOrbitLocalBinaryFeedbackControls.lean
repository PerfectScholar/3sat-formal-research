import ResidualAffineDenialOrbitLocalBinaryFeedbackReplay
import ResidualHornPairLinearFixtures

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.Controls

open Cslib.Logic.PL
open AffineComparison (rawQuery)

set_option maxRecDepth 32000
set_option maxHeartbeats 850000

private def original : CNF Nat := HornPair.exampleUnsat

private def initialScopes : List Scope := [(0,2),(1,2),(1,28),(19,21)]

private def laterScopes : List Scope := [(0,1)]

private def seeds : CNF Nat :=
  [[(0,false),(2,true)],[(1,true),(2,true)],[(1,false),(28,false)],[(19,false),(21,true)]]

private def seeded : CNF Nat := original ++ seeds

private def move (a b c : Int) (choice : Fin 3) : Move :=
  let lit (x : Int) : Literal Nat := (x.natAbs-1,decide (0 < x))
  ⟨lit a,lit b,lit c,choice⟩

private theorem cut_of_replay {f : CNF Nat} {x y : Nat} {b c : Bool}
    (ordered : x < y) {moves : List Move} {pivot : Nat}
    (ok : replay (f.restrictList [(x,b),(y,c)]) moves pivot = true) :
    cut f (x,y) (b,c) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true ordered,replay_sound ok⟩

private def firstEast : List Move :=
  [move (-2) (31) (25) 1, move (-25) (-20) (-23) 2, move (-25) (22) (21) 2, move (23) (-21) (-24) 1,
   move (-20) (24) (22) 0, move (-2) (-18) (-12) 2, move (-25) (18) (40) 2, move (-22) (-2) (-28) 1,
   move (17) (-2) (11) 1, move (29) (-27) (30) 0, move (18) (-33) (26) 0, move (-2) (41) (-35) 2,
   move (-2) (34) (40) 2, move (29) (26) (-31) 1, move (28) (31) (27) 0, move (41) (42) (39) 1,
   move (19) (-41) (20) 0, move (-38) (20) (-14) 1, move (-34) (20) (12) 0, move (14) (-18) (16) 1,
   move (-41) (23) (-17) 2, move (-16) (22) (-40) 0, move (40) (-10) (28) 0, move (-41) (-29) (-11) 2,
   move (14) (-28) (-35) 0, move (-16) (28) (34) 0, move (-19) (17) (-14) 0, move (-43) (40) (39) 0,
   move (-19) (-15) (16) 0, move (43) (-41) (38) 0, move (-35) (-23) (11) 1, move (-17) (35) (-29) 1,
   move (-39) (31) (10) 1, move (-43) (15) (22) 0]

set_option maxHeartbeats 0 in
private theorem firstEastChecked : replay (original.restrictList [(0,true),(2,false)]) firstEast 9 = true := by
  decide +kernel

private def firstNorth : List Move :=
  [move (-43) (40) (39) 1, move (17) (1) (16) 1, move (43) (1) (-42) 1, move (1) (-11) (-10) 2,
   move (1) (-34) (35) 2, move (1) (-39) (38) 2, move (-20) (1) (21) 1, move (19) (1) (-18) 1,
   move (41) (42) (39) 1, move (43) (-41) (38) 1, move (-38) (20) (-14) 2, move (15) (27) (33) 0,
   move (-38) (-26) (-8) 1, move (11) (8) (13) 1, move (-9) (13) (10) 0, move (42) (-13) (-28) 1,
   move (-21) (-33) (9) 1, move (-43) (15) (22) 0, move (-19) (-15) (16) 0, move (43) (19) (25) 1,
   move (19) (-41) (20) 2, move (14) (-18) (16) 0, move (-15) (-17) (18) 0, move (-25) (18) (40) 1,
   move (14) (-28) (-35) 0, move (-16) (28) (34) 2, move (17) (24) (-39) 0, move (28) (31) (27) 1,
   move (-34) (20) (12) 0, move (-35) (-23) (11) 2, move (-25) (-20) (-23) 1, move (23) (-21) (-24) 0,
   move (-39) (31) (10) 0]

set_option maxHeartbeats 0 in
private theorem firstNorthChecked : replay (original.restrictList [(1,false),(2,false)]) firstNorth 7 = true := by
  decide +kernel

private def firstWest : List Move :=
  [move (-35) (-23) (11) 0, move (-41) (23) (-17) 0, move (35) (3) (-42) 2, move (14) (-28) (-35) 1,
   move (1) (-34) (35) 0, move (-19) (17) (-14) 1, move (17) (24) (-39) 2, move (41) (-1) (-40) 2,
   move (41) (-34) (-3) 2, move (41) (42) (39) 2, move (19) (-41) (20) 0, move (17) (1) (16) 2,
   move (43) (1) (-42) 1, move (-24) (3) (-31) 2, move (-20) (24) (22) 2, move (-16) (22) (-40) 2,
   move (-25) (18) (40) 2, move (-16) (28) (34) 1, move (1) (-39) (38) 0, move (-20) (1) (21) 0,
   move (-22) (34) (10) 0, move (-43) (40) (39) 1, move (43) (19) (25) 1, move (-1) (25) (24) 0,
   move (-34) (20) (12) 0, move (-23) (-30) (-3) 1, move (-25) (-20) (-23) 1, move (23) (-1) (-22) 1,
   move (-25) (22) (21) 1, move (23) (-21) (-24) 0]

set_option maxHeartbeats 0 in
private theorem firstWestChecked : replay (original.restrictList [(1,true),(28,true)]) firstWest 0 = true := by
  decide +kernel

private def firstSouth : List Move :=
  [move (-24) (3) (-31) 2, move (23) (-21) (-24) 0, move (29) (26) (-31) 2, move (43) (19) (25) 0,
   move (-3) (25) (-26) 1, move (-2) (31) (25) 0, move (-23) (-30) (-3) 1, move (35) (3) (-42) 1,
   move (-39) (31) (10) 1, move (-2) (-18) (-12) 0, move (17) (-2) (11) 0, move (23) (2) (29) 1,
   move (18) (11) (-3) 1, move (-40) (3) (33) 1, move (2) (-15) (9) 2, move (18) (-33) (26) 1,
   move (-38) (-26) (-8) 1, move (2) (39) (-33) 2, move (-1) (2) (3) 0, move (-2) (34) (40) 0,
   move (3) (8) (15) 2, move (-43) (40) (39) 1, move (-19) (2) (-13) 1, move (-35) (-23) (11) 1,
   move (17) (1) (16) 1, move (43) (1) (-42) 1, move (1) (28) (29) 2, move (1) (-11) (-10) 2,
   move (-9) (13) (10) 1, move (42) (-13) (-28) 2, move (1) (-34) (35) 2, move (1) (-39) (38) 2,
   move (41) (42) (39) 1, move (43) (-41) (38) 1, move (-17) (35) (-29) 1, move (40) (-10) (28) 1,
   move (11) (8) (13) 0]

set_option maxHeartbeats 0 in
private theorem firstSouthChecked : replay (original.restrictList [(19,true),(21,false)]) firstSouth 7 = true := by
  decide +kernel

private def bothTrue : List Move :=
  [move (-3) (25) (-26) 2, move (41) (-34) (-3) 0, move (43) (-41) (38) 1, move (19) (-41) (20) 1,
   move (-23) (-30) (-3) 0, move (-25) (-20) (-23) 0, move (-28) (-3) (21) 1, move (29) (-27) (30) 2,
   move (29) (26) (-31) 2, move (28) (31) (27) 1, move (-43) (15) (22) 0, move (-19) (-15) (16) 2,
   move (-38) (20) (-14) 1, move (-34) (20) (12) 1, move (14) (-18) (16) 2, move (-25) (22) (21) 1,
   move (23) (-21) (-24) 1, move (-16) (22) (-40) 1, move (-25) (18) (40) 1, move (15) (27) (33) 2,
   move (18) (-33) (26) 2, move (-38) (23) (16) 0]

set_option maxHeartbeats 0 in
private theorem bothTrueChecked : replay (seeded.restrictList [(0,true),(1,true)]) bothTrue 14 = true := by
  decide +kernel

private def onlySecond : List Move :=
  [move (-43) (15) (22) 0, move (41) (-34) (-3) 0, move (19) (-41) (20) 0, move (-38) (20) (-14) 1,
   move (-34) (20) (12) 1, move (-25) (22) (21) 1, move (-28) (-3) (21) 2, move (-16) (22) (-40) 1,
   move (29) (-27) (30) 2, move (14) (-28) (-35) 1, move (42) (-13) (-28) 0, move (-19) (17) (-14) 0,
   move (-38) (23) (16) 0, move (-43) (40) (39) 0, move (14) (-18) (16) 0, move (-15) (-17) (18) 1,
   move (-41) (23) (-17) 0, move (-19) (-15) (16) 0, move (43) (19) (25) 2, move (41) (42) (39) 1,
   move (43) (-41) (38) 1, move (-3) (38) (-37) 0, move (-35) (-23) (11) 0, move (-23) (-30) (-3) 2,
   move (35) (3) (-42) 1, move (23) (-21) (-24) 0, move (-18) (30) (-36) 0, move (-40) (3) (33) 2,
   move (15) (27) (33) 1, move (18) (-33) (26) 1, move (-38) (-26) (-8) 1, move (11) (8) (13) 0,
   move (-9) (13) (10) 0, move (-21) (-33) (9) 0, move (3) (8) (15) 0]

set_option maxHeartbeats 0 in
private theorem onlySecondChecked : replay (seeded.restrictList [(0,false),(1,true)]) onlySecond 2 = true := by
  decide +kernel

private def onlyFirst : List Move :=
  [move (-3) (25) (-26) 2, move (41) (-34) (-3) 0, move (-3) (38) (-37) 2, move (-23) (-30) (-3) 0,
   move (-25) (-20) (-23) 0, move (-28) (-3) (21) 1, move (22) (-3) (-29) 1, move (-18) (30) (-36) 1,
   move (29) (-27) (30) 0, move (18) (11) (-3) 0, move (29) (26) (-31) 1, move (17) (-3) (-10) 1,
   move (28) (31) (27) 2, move (19) (-41) (20) 0, move (-38) (20) (-14) 1, move (-35) (-23) (11) 1,
   move (-17) (35) (-29) 0, move (-41) (-29) (-11) 1, move (-22) (34) (10) 2, move (40) (-10) (28) 2,
   move (-25) (18) (40) 0, move (18) (-33) (26) 0, move (11) (8) (13) 0, move (14) (-28) (-35) 0,
   move (-16) (28) (34) 2, move (-33) (-35) (36) 0, move (-19) (17) (-14) 0, move (-43) (40) (39) 1,
   move (43) (-41) (38) 0, move (-39) (31) (10) 1, move (34) (33) (37) 0]

set_option maxHeartbeats 0 in
private theorem onlyFirstChecked : replay (seeded.restrictList [(0,true),(1,false)]) onlyFirst 9 = true := by
  decide +kernel

private def bothFalse : List Move :=
  [move (41) (-34) (-3) 0, move (-3) (38) (-37) 2, move (-23) (-30) (-3) 0, move (-28) (-3) (21) 1,
   move (22) (-3) (-29) 1, move (29) (-27) (30) 0, move (-41) (-29) (-11) 1, move (18) (11) (-3) 0,
   move (11) (8) (13) 0, move (17) (-3) (-10) 1, move (-22) (34) (10) 2, move (19) (-41) (20) 0,
   move (-38) (20) (-14) 0, move (-35) (-23) (11) 0, move (14) (-18) (16) 0, move (-17) (35) (-29) 0,
   move (-38) (-26) (-8) 0, move (-33) (-35) (36) 0, move (-19) (17) (-14) 0, move (-38) (23) (16) 0,
   move (-41) (23) (-17) 0, move (34) (33) (37) 0]

set_option maxHeartbeats 0 in
private theorem bothFalseChecked : replay (seeded.restrictList [(0,false),(1,false)]) bothFalse 9 = true := by
  decide +kernel

private theorem seeds_learned : seeds ⊆ batch original initialScopes := by
  intro r hr
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact batch_mem.mpr ⟨(0,2),by decide,(true,false),by decide,
      cut_of_replay (by decide) firstEastChecked,rfl⟩
  · exact batch_mem.mpr ⟨(1,2),by decide,(false,false),by decide,
      cut_of_replay (by decide) firstNorthChecked,rfl⟩
  · exact batch_mem.mpr ⟨(1,28),by decide,(true,true),by decide,
      cut_of_replay (by decide) firstWestChecked,rfl⟩
  · exact batch_mem.mpr ⟨(19,21),by decide,(true,false),by decide,
      cut_of_replay (by decide) firstSouthChecked,rfl⟩

private theorem seeded_into_first : seeded ⊆ add original initialScopes := by
  intro r hr
  rcases List.mem_append.mp hr with prior | fresh
  · exact List.mem_append_left _ prior
  · exact List.mem_append_right _ (seeds_learned fresh)

private theorem final_cuts (bits : Bool × Bool) : cut seeded (0,1) bits = true := by
  rcases bits with ⟨a,b⟩
  cases a <;> cases b
  · exact cut_of_replay (by decide) bothFalseChecked
  · exact cut_of_replay (by decide) onlySecondChecked
  · exact cut_of_replay (by decide) onlyFirstChecked
  · exact cut_of_replay (by decide) bothTrueChecked

attribute [local irreducible] rejectCore LocalBinary.saturate batch in
private theorem scheduled_control : scheduled original initialScopes laterScopes = true := by
  let g := add (add original initialScopes) laterScopes
  change rejectCore g = true
  apply (core_rejects_iff g).mpr
  rintro ⟨a,fit⟩
  let bits := (a 0,a 1)
  have hit := cut_monotone seeded_into_first (final_cuts bits)
  have learned : clause (0,1) bits ∈ g := List.mem_append_right _ (batch_mem.mpr
    ⟨(0,1),by decide,bits,by obtain ⟨a,b⟩ := bits; cases a <;> cases b <;> decide,hit,rfl⟩)
  have binary : clause (0,1) bits ∈ (LocalBinary.start g).1 := List.mem_filter.mpr ⟨learned,rfl⟩
  have yes := (CNF.eval_eq_true_iff ..).mp (LocalBinary.saturated_initial_binary g a fit) _ binary
  have no := (clause_false (0,1) bits a).mpr ⟨rfl,rfl⟩
  exact Bool.false_ne_true (no.symm.trans yes)

private theorem initial_offered : initialScopes ⊆ allScopes original := by
  have exact : initialScopes.all (fun x => (allScopes original).contains x) = true := by decide +kernel
  exact fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp exact _ hx)

private theorem later_offered : laterScopes ⊆ allScopes original := by
  have exact : laterScopes.all (fun x => (allScopes original).contains x) = true := by decide +kernel
  exact fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp exact _ hx)

theorem raw_control_rejects : run HornPair.exampleUnsat = some false := by
  have hit : rejects HornPair.exampleUnsat = true :=
    rejects_of_schedule initial_offered later_offered scheduled_control
  simp only [run,hit,ite_true]

theorem raw_control_strict :
    CollectiveCover.closureRun (rawQuery HornPair.exampleUnsat) = none ∧
      run HornPair.exampleUnsat = some false :=
  ⟨AffineComparison.verified_raw_linear_control.2,raw_control_rejects⟩

theorem satisfiable_control_safe : run HornPair.exampleSat ≠ some false := by
  intro wrong
  exact Bool.false_ne_true ((run_exact wrong).mpr HornPair.example_sat)

#print axioms raw_control_rejects
#print axioms raw_control_strict
#print axioms satisfiable_control_safe

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.Controls
