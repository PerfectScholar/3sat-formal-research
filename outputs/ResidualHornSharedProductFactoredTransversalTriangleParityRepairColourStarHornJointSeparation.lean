import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointTrace
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornShortCyclesTerminal
import ResidualColourDegreeAttachmentGirth
import ResidualColourLargeGirthPiece

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (ShortCycleFree adjacent adjacent_iff adjacent_symm shadows mem_shadows)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.DegreeAttachment (attach attach_scope attach_short_cycle_free attach_min_degree)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)

set_option maxRecDepth 28000
set_option maxHeartbeats 850000

private abbrev seed : ColourGraph := ColourApexFold.LargeGirthPiece.closed

private theorem probe_0 :
    rejects (board seed) ((false,(2,3)),(false,(0,5))) = true :=
  rejects_via_trace (steps :=
    [.symm false 0 5,  .edge 0 13,  .transport 5 0 13,  .symm false 2 3,  .edge 2 14,  .transport 3 2 14,
       .symm true 3 14,  .edge 5 15,  .transport 0 5 15,  .edge 2 15,  .transport 3 2 15,  .symm true 3 15,
       .star 0 15 3,  .symm false 0 3,  .edge 0 16,  .transport 3 0 16,  .star 14 3 16,  .edge 3 10,
       .transport 2 3 10,  .edge 0 10,  .transport 5 0 10,  .symm true 5 10,  .star 2 10 5,  .edge 5 16,
       .transport 2 5 16,  .symm true 2 16,  .edge 3 21,  .transport 2 3 21,  .transport 0 3 21,  .edge 5 6,
       .transport 2 5 6,  .symm true 2 6,  .star 6 2 21,  .symm false 6 21,  .transport 0 5 6,
       .symm true 0 6,  .edge 3 12,  .transport 0 3 12,  .star 6 0 12,  .edge 12 18,  .transport 6 12 18,
       .transport 21 6 18,  .star 0 21 18,  .edge 18 7,  .transport 0 18 7,  .transport 5 0 7,
       .symm true 5 7,  .star 7 5 10,  .symm false 7 10,  .edge 7 20,  .transport 10 7 20,  .edge 6 20,
       .transport 21 6 20,  .symm true 21 20,  .star 10 20 21,  .symm false 10 21,  .edge 10 11,
       .transport 21 10 11,  .star 2 21 11,  .edge 11 17,  .transport 2 11 17,  .star 16 2 17,  .edge 17 13,
       .transport 16 17 13,  .transport 14 16 13,  .symm true 14 13,  .star 5 13 14,  .edge 14 2,
       .transport 5 14 2,  .star 5 2 10,  .trans 0 5 10,  .edge 10 0,  .transport 0 10 0])
    (clash := 0) (by decide +kernel)

private theorem probe_1 :
    rejects (board seed) ((false,(2,3)),(false,(0,21))) = true :=
  rejects_via_trace (steps :=
    [.edge 21 8,  .transport 0 21 8,  .edge 3 10,  .transport 2 3 10,  .symm false 0 21,  .edge 0 10,
       .transport 21 0 10,  .symm true 21 10,  .edge 21 3,  .transport 0 21 3,  .symm true 0 3,
       .transport 2 3 0,  .star 2 0 8,  .edge 8 7,  .transport 2 8 7,  .symm true 2 7,  .star 7 2 10,
       .symm false 7 10,  .edge 7 20,  .transport 10 7 20,  .symm true 10 20,  .star 20 10 21,
       .symm false 20 21,  .trans 0 21 20,  .edge 20 6,  .transport 0 20 6,  .symm true 0 6,  .symm false 2 3,
       .edge 2 15,  .transport 3 2 15,  .star 0 3 15,  .edge 15 5,  .transport 0 15 5,  .edge 3 21,
       .transport 2 3 21,  .transport 21 20 6,  .star 2 21 6,  .edge 6 5,  .transport 2 6 5,  .symm true 2 5,
       .star 5 2 7,  .edge 7 18,  .transport 5 7 18,  .star 0 5 18,  .edge 18 12,  .transport 0 18 12,
       .star 6 0 12,  .edge 12 2,  .transport 6 12 2,  .star 6 2 21,  .symm false 6 21,  .edge 6 20,
       .transport 21 6 20,  .star 10 21 20,  .edge 20 7,  .transport 10 20 7,  .star 2 10 7,  .edge 7 8,
       .transport 2 7 8,  .symm true 2 8,  .star 0 8 2,  .transport 0 2 0])
    (clash := 0) (by decide +kernel)

private theorem probe_2 :
    rejects (board seed) ((false,(2,3)),(false,(5,21))) = true :=
  rejects_via_trace (steps :=
    [.symm false 5 21,  .edge 5 6,  .transport 21 5 6,  .symm true 21 6,  .edge 3 21,  .transport 2 3 21,
       .symm true 2 21,  .transport 5 21 2,  .edge 3 10,  .transport 2 3 10,  .star 5 2 10,  .edge 10 11,
       .transport 5 10 11,  .transport 21 5 11,  .star 6 21 11,  .star 2 21 11,  .symm false 2 11,
       .edge 2 19,  .transport 11 2 19,  .edge 10 0,  .transport 5 10 0,  .symm true 5 0,  .edge 21 3,
       .transport 5 21 3,  .symm false 2 3,  .edge 11 17,  .transport 2 11 17,  .transport 3 2 17,
       .star 5 3 17,  .edge 17 19,  .transport 5 17 19,  .star 0 5 19,  .symm false 0 19,  .edge 0 13,
       .transport 19 0 13,  .star 11 19 13,  .edge 13 6,  .transport 11 13 6,  .transport 6 11 6])
    (clash := 6) (by decide +kernel)

private theorem probe_3 :
    rejects (board seed) ((false,(2,13)),(true,(9,19))) = true :=
  rejects_via_trace (steps :=
    [.symm false 2 13,  .edge 2 19,  .transport 13 2 19,  .symm true 13 19,  .star 9 19 13,
       .symm false 9 13,  .trans 2 13 9,  .edge 9 5,  .transport 2 9 5,  .transport 13 9 5,  .symm true 13 5,
       .edge 2 14,  .transport 13 2 14,  .star 5 13 14,  .edge 2 1,  .transport 13 2 1,  .symm true 13 1,
       .edge 9 3,  .transport 13 9 3,  .edge 9 4,  .transport 2 9 4,  .symm true 2 4,  .edge 13 6,
       .transport 2 13 6,  .star 4 2 6,  .transport 9 13 6,  .symm true 9 6,  .edge 2 15,  .transport 13 2 15,
       .transport 9 13 15,  .star 6 9 15,  .trans 4 6 15,  .symm false 4 15,  .edge 4 18,  .transport 15 4 18,
       .symm true 15 18,  .symm false 6 15,  .edge 6 20,  .transport 15 6 20,  .star 18 15 20,  .edge 20 3,
       .transport 18 20 3,  .symm true 18 3,  .star 13 3 18,  .edge 18 16,  .transport 13 18 16,
       .star 1 13 16,  .symm false 1 16,  .edge 1 8,  .transport 16 1 8,  .symm true 16 8,  .symm false 5 14,
       .edge 5 16,  .transport 14 5 16,  .symm true 14 16,  .star 8 16 14,  .symm false 8 14,  .edge 8 7,
       .transport 14 8 7,  .transport 5 14 7,  .star 2 5 7,  .edge 7 18,  .transport 2 7 18,  .star 2 18 3,
       .edge 3 9,  .transport 2 3 9,  .transport 13 2 9,  .star 13 9 19,  .trans 2 13 19,  .edge 19 2,
       .transport 2 19 2])
    (clash := 2) (by decide +kernel)

private theorem probe_4 :
    rejects (board seed) ((false,(3,18)),(false,(3,13))) = true :=
  rejects_via_trace (steps :=
    [.edge 18 4,  .transport 3 18 4,  .symm true 3 4,  .edge 13 0,  .transport 3 13 0,  .symm false 3 18,
       .transport 18 3 0,  .symm true 18 0,  .edge 3 21,  .transport 18 3 21,  .star 0 18 21,  .edge 21 8,
       .transport 0 21 8,  .edge 13 6,  .transport 3 13 6,  .symm true 3 6,  .edge 18 7,  .transport 3 18 7,
       .star 6 3 7,  .edge 7 15,  .transport 6 7 15,  .symm false 3 13,  .edge 3 10,  .transport 13 3 10,
       .symm true 13 10,  .edge 18 16,  .transport 3 18 16,  .transport 13 3 16,  .star 10 13 16,
       .symm false 10 16,  .edge 10 15,  .transport 16 10 15,  .symm true 16 15,  .star 6 15 16,
       .symm false 6 16,  .edge 7 8,  .transport 6 7 8,  .transport 16 6 8,  .symm true 16 8,  .edge 6 14,
       .transport 16 6 14,  .star 8 16 14,  .edge 14 2,  .transport 8 14 2,  .star 0 8 2,  .edge 2 15,
       .transport 0 2 15,  .star 3 0 15,  .edge 15 5,  .transport 3 15 5,  .star 4 3 5,  .edge 5 6,
       .transport 4 5 6,  .symm false 6 7,  .edge 6 5,  .transport 7 6 5,  .edge 16 5,  .transport 10 16 5,
       .symm true 10 5,  .star 7 5 10,  .edge 10 11,  .transport 7 10 11,  .transport 6 7 11,  .star 4 6 11,
       .edge 11 17,  .transport 4 11 17,  .star 3 4 17,  .edge 13 17,  .transport 3 13 17,  .symm true 3 17,
       .transport 3 17 3])
    (clash := 3) (by decide +kernel)

private theorem probe_5 :
    rejects (board seed) ((false,(9,19)),(false,(3,18))) = true :=
  rejects_via_trace (steps :=
    [.symm false 3 18,  .edge 18 7,  .transport 3 18 7,  .symm false 9 19,  .edge 9 5,  .transport 19 9 5,
       .symm true 19 5,  .edge 3 9,  .transport 18 3 9,  .symm true 18 9,  .transport 19 9 18,  .star 5 19 18,
       .edge 3 21,  .transport 18 3 21,  .star 19 18 21,  .trans 9 19 21,  .edge 21 14,  .transport 9 21 14,
       .symm true 9 14,  .star 14 9 18,  .symm false 14 18,  .edge 14 2,  .transport 18 14 2,
       .transport 5 18 2,  .symm true 5 2,  .transport 5 18 7,  .star 2 5 7,  .symm false 2 7,
       .symm true 18 2,  .edge 3 10,  .transport 18 3 10,  .transport 5 18 10,  .star 2 5 10,  .edge 10 0,
       .transport 2 10 0,  .symm true 2 0,  .edge 7 8,  .transport 2 7 8,  .star 0 2 8,  .edge 8 21,
       .transport 0 8 21,  .symm true 18 21,  .star 0 21 18,  .symm false 0 18,  .edge 0 13,
       .transport 18 0 13,  .star 2 18 13,  .edge 13 6,  .transport 2 13 6,  .transport 7 2 6,  .star 3 7 6,
       .edge 6 5,  .transport 3 6 5,  .transport 18 3 5,  .star 18 5 19,  .trans 3 18 19,  .edge 9 3,
       .transport 19 9 3,  .transport 3 19 3])
    (clash := 3) (by decide +kernel)

private theorem probe_6 :
    rejects (board seed) ((true,(2,3)),(false,(9,13))) = true :=
  rejects_via_trace (steps :=
    [.symm false 9 13,  .edge 9 3,  .transport 13 9 3,  .symm true 13 3,  .star 2 3 13,  .edge 9 5,
       .transport 13 9 5,  .symm true 13 5,  .symm false 2 13,  .edge 2 14,  .transport 13 2 14,
       .star 5 13 14,  .symm false 5 14,  .transport 2 13 5,  .symm true 2 5,  .edge 9 4,  .transport 13 9 4,
       .transport 2 13 4,  .symm true 2 4,  .edge 13 6,  .transport 2 13 6,  .star 4 2 6,  .transport 9 13 6,
       .symm true 9 6,  .trans 9 13 2,  .edge 2 15,  .transport 9 2 15,  .star 6 9 15,  .trans 4 6 15,
       .symm false 4 15,  .edge 4 18,  .transport 15 4 18,  .symm true 15 18,  .symm false 6 15,  .edge 6 20,
       .transport 15 6 20,  .star 18 15 20,  .edge 20 3,  .transport 18 20 3,  .symm true 18 3,  .star 2 3 18,
       .edge 18 7,  .transport 2 18 7,  .star 5 2 7,  .edge 7 8,  .transport 5 7 8,  .transport 14 5 8,
       .edge 2 1,  .transport 13 2 1,  .symm true 13 1,  .star 13 3 18,  .edge 18 16,  .transport 13 18 16,
       .star 1 13 16,  .symm false 1 16,  .edge 1 8,  .transport 16 1 8,  .symm true 16 8,  .star 14 8 16,
       .edge 16 5,  .transport 14 16 5,  .symm true 14 5,  .star 13 5 14,  .edge 14 2,  .transport 13 14 2,
       .transport 2 13 2])
    (clash := 2) (by decide +kernel)

private theorem probe_7 :
    rejects (board seed) ((true,(9,13)),(false,(9,14))) = true :=
  rejects_via_trace (steps :=
    [.symm false 9 14,  .edge 9 5,  .transport 14 9 5,  .symm true 14 5,  .transport 14 9 13,
       .star 5 14 13,  .edge 14 11,  .transport 9 14 11,  .symm true 9 11,  .star 11 9 13,  .symm false 11 13,
       .edge 11 10,  .transport 13 11 10,  .edge 14 6,  .transport 9 14 6,  .edge 9 3,  .transport 14 9 3,
       .symm true 13 10,  .symm false 5 13,  .edge 5 16,  .transport 13 5 16,  .star 10 13 16,
       .symm false 10 16,  .edge 10 3,  .transport 16 10 3,  .symm true 16 3,  .star 14 3 16,  .trans 9 14 16,
       .edge 16 19,  .transport 9 16 19,  .star 11 9 19,  .edge 19 2,  .transport 11 19 2,  .symm true 11 2,
       .edge 13 6,  .transport 11 13 6,  .star 2 11 6,  .symm false 2 6,  .edge 2 15,  .transport 6 2 15,
       .star 9 6 15,  .edge 15 10,  .transport 9 15 10,  .symm true 9 10,  .edge 14 21,  .transport 9 14 21,
       .star 10 9 21,  .edge 21 16,  .transport 10 21 16,  .star 13 10 16,  .edge 16 5,  .transport 13 16 5,
       .transport 5 13 5])
    (clash := 5) (by decide +kernel)

private theorem probe_8 :
    rejects (board seed) ((true,(9,14)),(false,(2,18))) = true :=
  rejects_via_trace (steps :=
    [.symm false 2 18,  .edge 2 14,  .transport 18 2 14,  .symm true 18 14,  .star 9 14 18,
       .symm false 9 18,  .trans 2 18 9,  .edge 18 16,  .transport 9 18 16,  .trans 9 18 2,  .edge 18 4,
       .transport 2 18 4,  .symm true 2 4,  .edge 9 3,  .transport 2 9 3,  .edge 2 15,  .transport 18 2 15,
       .transport 9 18 15,  .symm true 9 15,  .star 15 9 16,  .symm false 15 16,  .edge 15 10,
       .transport 16 15 10,  .symm true 16 10,  .transport 2 18 16,  .symm true 2 16,  .edge 9 17,
       .transport 2 9 17,  .star 16 2 17,  .edge 17 13,  .transport 16 17 13,  .star 10 16 13,
       .symm false 10 13,  .edge 10 3,  .transport 13 10 3,  .symm true 13 3,  .star 2 3 13,  .edge 13 6,
       .transport 2 13 6,  .star 4 2 6,  .edge 6 5,  .transport 4 6 5,  .edge 9 5,  .transport 18 9 5,
       .symm true 18 5,  .edge 2 19,  .transport 18 2 19,  .star 5 18 19,  .edge 19 17,  .transport 5 19 17,
       .star 4 5 17,  .edge 17 11,  .transport 4 17 11,  .star 2 4 11,  .edge 11 10,  .transport 2 11 10,
       .transport 9 2 10,  .symm true 9 10,  .edge 18 12,  .transport 9 18 12,  .star 10 9 12,  .edge 12 13,
       .transport 10 12 13,  .symm true 16 13,  .star 10 13 16,  .symm false 10 16,  .edge 10 15,
       .transport 16 10 15,  .star 9 16 15,  .edge 15 2,  .transport 9 15 2,  .transport 2 9 2])
    (clash := 2) (by decide +kernel)

theorem seed_refutes_equality :
    HornSAT.solve (negateTest (compiled seed) (true,(2,3))) = false := by
  apply compiled_refutes_via_trace
    (probes := [((false,(2,3)),(false,(0,5))), ((false,(2,3)),(false,(5,21))), ((false,(2,3)),(false,(0,21)))])
    (steps :=
    [.imp (false, (2, 3)) (false, (0, 5)),  .imp (false, (2, 3)) (false, (5, 21)),  .star 0 5 21,
       .imp (false, (2, 3)) (false, (0, 21)),  .symm true 0 21,  .transport 0 21 0])
    (clash := 0) ?_ (by decide +kernel)
  intro q used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact ⟨mem_combinations.mpr ⟨target_listed _ (by decide) (by decide),
      target_listed _ (by decide) (by decide)⟩, probe_0⟩
  · exact ⟨mem_combinations.mpr ⟨target_listed _ (by decide) (by decide),
      target_listed _ (by decide) (by decide)⟩, probe_2⟩
  · exact ⟨mem_combinations.mpr ⟨target_listed _ (by decide) (by decide),
      target_listed _ (by decide) (by decide)⟩, probe_1⟩

theorem seed_refutes_difference :
    HornSAT.solve (negateTest (compiled seed) (false,(2,3))) = false := by
  apply compiled_refutes_via_trace
    (probes := [((true,(2,3)),(false,(9,13))), ((true,(9,13)),(false,(9,14))), ((true,(9,14)),(false,(2,18))), ((false,(3,18)),(false,(3,13))), ((false,(2,13)),(true,(9,19))), ((false,(9,19)),(false,(3,18)))])
    (steps :=
    [.symm true 2 3,  .imp (true, (2, 3)) (false, (9, 13)),  .imp (true, (9, 13)) (false, (9, 14)),
       .imp (true, (9, 14)) (false, (2, 18)),  .star 3 2 18,  .imp (false, (3, 18)) (false, (3, 13)),
       .star 2 3 13,  .imp (false, (2, 13)) (true, (9, 19)),  .imp (false, (9, 19)) (false, (3, 18)),
       .star 2 3 18,  .symm true 2 18,  .transport 2 18 2])
    (clash := 2) ?_ (by decide +kernel)
  intro q used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨mem_combinations.mpr ⟨target_listed _ (by decide) (by decide),
      target_listed _ (by decide) (by decide)⟩, probe_6⟩
  · exact ⟨mem_combinations.mpr ⟨target_listed _ (by decide) (by decide),
      target_listed _ (by decide) (by decide)⟩, probe_7⟩
  · exact ⟨mem_combinations.mpr ⟨target_listed _ (by decide) (by decide),
      target_listed _ (by decide) (by decide)⟩, probe_8⟩
  · exact ⟨mem_combinations.mpr ⟨target_listed _ (by decide) (by decide),
      target_listed _ (by decide) (by decide)⟩, probe_4⟩
  · exact ⟨mem_combinations.mpr ⟨target_listed _ (by decide) (by decide),
      target_listed _ (by decide) (by decide)⟩, probe_3⟩
  · exact ⟨mem_combinations.mpr ⟨target_listed _ (by decide) (by decide),
      target_listed _ (by decide) (by decide)⟩, probe_5⟩


private theorem seed_scope : Scoped seed := by
  have checked : seed.2.all (fun e => seed.1.contains e.1 && seed.1.contains e.2) = true := by
    decide +kernel
  intro e used
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ used)
  exact ⟨List.contains_iff_mem.mp left,List.contains_iff_mem.mp right⟩

private theorem seed_loopless : Loopless seed := by
  have checked : seed.2.all (fun e => e.1 != e.2) = true := by decide +kernel
  exact fun _ used => bne_iff_ne.mp (List.all_eq_true.mp checked _ used)

private theorem seed_ends {a b : Nat} (link : adjacent seed a b = true) : a ∈ seed.1 ∧ b ∈ seed.1 :=
  (adjacent_iff.mp link).elim (seed_scope _) (fun used => (seed_scope _ used).symm)

private def common (a b : Nat) : List Nat := (shadows seed a).filter (adjacent seed b)

private def shortCheck (a b : Nat) : Bool :=
  (a == b) || decide ((common a b).length ≤ if adjacent seed a b then 0 else 1)

private theorem common_bound {a b : Nat} (ha : a ∈ seed.1) (hb : b ∈ seed.1) (apart : a ≠ b) :
    (common a b).length ≤ if adjacent seed a b then 0 else 1 := by
  have checked : seed.1.all (fun a => seed.1.all (shortCheck a)) = true := by decide +kernel
  have test := List.all_eq_true.mp (List.all_eq_true.mp checked _ ha) _ hb
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp test).resolve_left (fun eq => apart (beq_iff_eq.mp eq)))

private theorem common_mem {a b x : Nat} (ax : adjacent seed a x = true)
    (bx : adjacent seed b x = true) : x ∈ common a b :=
  List.mem_filter.mpr ⟨mem_shadows.mpr ⟨(seed_ends ax).2,ax⟩,bx⟩

private theorem seed_free : ShortCycleFree seed := by
  refine ⟨seed_loopless,?_,?_⟩
  · intro a b c ab bc ca
    have apart : a ≠ b := by
      rintro rfl
      rcases adjacent_iff.mp ab with loop | loop <;> exact seed_loopless _ loop rfl
    obtain ⟨ha,hb⟩ := seed_ends ab
    have limit : (common a b).length ≤ 0 := by simpa [ab] using common_bound ha hb apart
    obtain ⟨i,h, _⟩ := List.mem_iff_getElem.mp (common_mem ((adjacent_symm seed _ _).trans ca) bc)
    omega
  · intro a b c d ac bd ab bc cd da
    have upper := common_bound (seed_ends ab).1 (seed_ends bc).2 ac
    have limit : (common a c).length ≤ 1 := upper.trans (by split <;> omega)
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (common_mem ab ((adjacent_symm seed _ _).trans bc))
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (common_mem ((adjacent_symm seed _ _).trans da) cd)
    have same : i = j := by omega
    subst j
    exact bd (ei.symm.trans ej)

private def enlarged (cap : Nat) : ColourGraph := attach (cap+3) seed

private def decoded (cap : Nat) : ColourGraph := ((enlarged cap).1.dedup,(enlarged cap).2)

def separationInput (cap : Nat) : CNF Nat := rawColourQuery (enlarged cap)

attribute [local irreducible] attach

private theorem enlarged_free (cap : Nat) : ShortCycleFree (enlarged cap) :=
  attach_short_cycle_free (d := cap+3) seed_scope seed_free

private theorem enlarged_degree (cap : Nat) : ShortCycles.LargeDegree (enlarged cap) cap :=
  attach_min_degree (cap+3) seed

private theorem enlarged_incident (cap : Nat) : Incident (enlarged cap) := by
  intro v used
  have large := enlarged_degree cap v used
  have nonempty : neighbours (enlarged cap) v ≠ [] := by
    intro empty
    rw [empty,List.length_nil] at large
    omega
  obtain ⟨x,found⟩ := List.exists_mem_of_ne_nil _ nonempty
  rcases adjacent_iff.mp (mem_neighbours.mp found).2.2 with forward | backward
  · exact ⟨(v,x),forward,Or.inl rfl⟩
  · exact ⟨(x,v),backward,Or.inr rfl⟩

private theorem reads_input (cap : Nat) :
    readColourGraph (paritySource (separationInput cap)) = some (decoded cap) := by
  unfold separationInput
  rw [raw_colour_source_exact (enlarged_incident cap)]
  exact read_colour_recovers (g := enlarged cap) (attach_scope (d := cap+3) seed_scope) (enlarged_free cap).noLoop

private theorem decoded_extension (cap : Nat) : ExtendsGraph seed (decoded cap) := by
  constructor
  · intro v used
    change v ∈ (enlarged cap).1.dedup
    exact List.mem_dedup.mpr (ColourApexFold.DegreeAttachment.source_vertex (d := cap+3) (g := seed) used)
  · intro e used
    unfold decoded enlarged attach
    exact List.mem_append_left _ used

theorem separation_old_pending (cap : Nat) : Probe.solveCNF cap (separationInput cap) = none := by
  simp only [Probe.solveCNF,reads_input,Option.bind_some]
  have free := enlarged_free cap
  have decodedFree : ShortCycleFree (decoded cap) := ⟨free.noLoop,free.noTriangle,free.noSquare⟩
  apply ShortCycles.two_stage_stalls decodedFree
  intro v used
  have same : neighbours (decoded cap) v = neighbours (enlarged cap) v := by
    simp [decoded,neighbours,adjacent,List.dedup_idem]
  rw [same]
  exact enlarged_degree cap v (List.mem_dedup.mp used)

theorem separation_new_refutes (cap : Nat) : solveCNF cap (separationInput cap) = some false := by
  have rejected : HornSAT.solve (finish (decoded cap)) = false :=
    portable_refutation (decoded_extension cap) (t := (false,(2,3)))
      (target_listed true (by decide) (by decide)) seed_refutes_difference seed_refutes_equality
  have noneLeft : reduce (decoded cap) = none := by
    simp only [reduce,rejected,Bool.false_eq_true,ite_false]
  simp only [solveCNF,reads_input,Option.bind_some,solveGraph,noneLeft,Option.elim_none]

theorem separation_unsatisfiable (cap : Nat) : ¬ (separationInput cap).Satisfiable := by
  intro sats
  have bad := (solve_cnf_exact cap (separation_new_refutes cap)).mpr sats
  cases bad

#print axioms rule_subset
#print axioms compiled_restrict
#print axioms opposite_trial_rejects_of_extension
#print axioms learned_of_failed_trial
#print axioms opposite_trials_refute
#print axioms portable_refutation
#print axioms compiled_keeps_original_model
#print axioms closes_contradiction
#print axioms rejects_via_trace
#print axioms compiled_refutes_via_trace
#print axioms seed_refutes_equality
#print axioms seed_refutes_difference
#print axioms separation_old_pending
#print axioms separation_new_refutes
#print axioms separation_unsatisfiable

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint
