import ResidualBinaryExactClosurePackets

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryExactClosurePackets.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open AffineConditionedPackets (System Source)
open GuardComponents (Block)
open PrivatePivotBinaryInterface (raw blocks)
open BinaryComponentInterface (inside)
open GuardedCoreProjection (Projects)

set_option maxHeartbeats 9500000
set_option maxRecDepth 24000

def heads : Clause Nat := [(0,true),(1,true)]

def guarded (v : Nat) (phase : Bool) : Clause Nat := heads ++ [(v,phase)]

def packet : CNF Nat :=
  [guarded 10 false,guarded 10 true,guarded 11 false,guarded 11 true,
    guarded 12 false,guarded 12 true,[(10,false),(10,true),(11,true)],
    [(11,false),(11,true),(12,true)]]

def block : Block := (blocks (packet,[0,1])).headD []

def source : Source := (AffineCoordinatePackets.board (raw block),raw block)

private theorem source_member (r : Clause Nat) : r ∈ source.2 ↔ r ∈ packet := by
  have forward : source.2.all packet.contains = true := by decide +kernel
  have backward : packet.all source.2.contains = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward r h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp backward r h)⟩

private theorem port_zero : 0 ∈ inside block := by decide +kernel
private theorem port_one : 1 ∈ inside block := by decide +kernel

private theorem guard_mem (s : Bool) : guarded 10 s ∈ source.2 :=
  (source_member _).mpr (by cases s <;> simp [packet])

theorem source_exact (a : Assignment) : source.2.eval a = true ↔ heads.eval a = true := by
  constructor
  · intro yes
    have each := (CNF.eval_eq_true_iff ..).mp yes
    exact RelativeBinaryClosurePackets.eliminate_guard source.1 heads 10 a
      (AffineCoordinatePackets.board_sound (f := raw block) yes)
      (each _ (guard_mem false)) (each _ (guard_mem true))
  · intro on
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have singleton := (source_member r).mp used
    simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at singleton
    rcases singleton with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (apply (Clause.eval_eq_true_iff ..).mpr
         obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp on
         exact ⟨l,List.mem_append_left _ used,yes⟩)
      | (cases h10 : a 10 <;> cases h11 : a 11 <;> simp [Clause.eval_cons,Literal.eval,h10,h11])

theorem projection_exact (a : Assignment) : Projects (raw block) (inside block) a ↔ heads.eval a = true := by
  constructor
  · rintro ⟨w,model,agree⟩
    have equal0 : w 0 = a 0 := agree _ port_zero
    have equal1 : w 1 = a 1 := agree _ port_one
    have yes := (source_exact w).mp model
    simpa only [heads,Clause.eval_cons,Clause.eval_nil,Literal.eval,equal0,equal1] using yes
  · intro on
    exact ⟨a,(source_exact a).mpr on,fun _ _ => rfl⟩

theorem disjunction_in_close : heads ∈ RelativeBinaryClosurePackets.close source := by
  have ready := RelativeBinaryClosurePackets.pool_of_source_subclause (guard_mem false)
    (by decide : heads.length ≤ 2) (List.subset_append_left heads [(10,false)])
  exact RelativeBinaryClosurePackets.close_adds ready (List.mem_append_left _ (guard_mem false))
    (List.mem_append_left _ (guard_mem true))
    (RelativeBinaryClosurePackets.eliminate_guard source.1 heads 10)

theorem disjunction_compiles : (binary block).isSome = true := by
  have h : (certify source).isSome = true := by
    apply certify_of_presentation (h := [heads])
    · intro r used
      have equal : r = heads := by simpa using used
      subst r
      exact (RelativeBinaryClosurePackets.closure_characterized _ _).mp disjunction_in_close
    · intro a on
      exact (source_exact a).mpr ((CNF.eval_eq_true_iff ..).mp on heads (by simp))
  obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp h
  change ((certify source).map _).isSome = true
  simp [hit]

theorem disjunction_not_affine (G : System) :
    ¬ ∀ a : Assignment,G.Holds a ↔ Projects (raw block) (inside block) a := by
  intro exact_
  let x : Assignment := fun v => v == 0
  let y : Assignment := fun v => v == 1
  let z : Assignment := fun v => (v == 0) || (v == 1)
  have first : G.Holds x := (exact_ x).mpr ((projection_exact x).mpr (by decide +kernel))
  have second : G.Holds y := (exact_ y).mpr ((projection_exact y).mpr (by decide +kernel))
  have third : G.Holds z := (exact_ z).mpr ((projection_exact z).mpr (by decide +kernel))
  have zero : (fun v => x v + y v + z v) = fun _ => false := by
    funext v
    by_cases atZero : v = 0
    · subst v
      rfl
    · by_cases atOne : v = 1
      · subst v
        rfl
      · have h0 : (v == 0) = false :=
          Bool.eq_false_of_not_eq_true (fun h => atZero (beq_iff_eq.mp h))
        have h1 : (v == 1) = false :=
          Bool.eq_false_of_not_eq_true (fun h => atOne (beq_iff_eq.mp h))
        simp only [x,y,z,h0,h1]
        rfl
  have model := AffineWidthTwo.mix3 first second third
  rw [zero] at model
  have bad := (projection_exact _).mp ((exact_ _).mp model)
  contradiction

theorem preceding_affine_interface_declines : RelativeBinaryClosurePackets.affine block = none := by
  cases h : RelativeBinaryClosurePackets.affine block with
  | none => rfl
  | some G => exact False.elim (disjunction_not_affine G (RelativeBinaryClosurePackets.affine_exact h))

theorem packet_decides : solveWith 0 packet = some true := by
  have split : blocks (packet,[0,1]) = [block] := by decide +kernel
  have complete : (decideCut (packet,[0,1])).isSome = true := by
    apply cut_binary_ready
    intro b used
    rw [split] at used
    have equal : b = block := by simpa using used
    subst b
    obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp disjunction_compiles
    exact ⟨g,by simp [report,hit]⟩
  obtain ⟨answer,hit⟩ := Option.isSome_iff_exists.mp complete
  have candidate : [0,1] ∈ CoveredPairClosure.candidates packet := by decide +kernel
  have sat : packet.Satisfiable := ⟨fun v => v == 0,by decide +kernel⟩
  exact (solve_with_admits candidate hit).trans (congrArg some ((cut_exact hit).mpr sat))

end CanonicalResidual.PinSummary.ExteriorScope.BinaryExactClosurePackets.Controls
