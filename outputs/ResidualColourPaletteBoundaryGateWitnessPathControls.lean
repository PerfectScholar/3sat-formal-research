import ResidualColourPaletteBoundaryGateWitnessPathEntry
import ResidualColourPaletteBoundaryGateWitnessPairLearningControls

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPath

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Scope Table)
open WitnessSplit (Covered)

set_option maxRecDepth 7500
set_option maxHeartbeats 2000000

private def colourRow (i : Nat) : Clause Nat :=
  [(3*i,true),(3*i+1,true),(3*i+2,true)]

private def fourRows : CNF Nat := [colourRow 0,colourRow 1,colourRow 2,colourRow 3]
private def tailRows : CNF Nat := [colourRow 1,colourRow 2,colourRow 3]

private def table (repair : Bool) : Table :=
  let ls := WitnessBinary.alphabet fourRows
  GuardImplicationTable.recordRows ls fun p => ls.filter fun q =>
    if repair then (p.1 / 3 == q.1 / 3) || (p.1 % 3 != q.1 % 3) ||
      ((p.1 / 3 == 2 && q.1 / 3 == 3) || (p.1 / 3 == 3 && q.1 / 3 == 2))
    else (p.1 / 3 == q.1 / 3) || (p.1 % 3 != q.1 % 3)

private def exampleScope (repair : Bool) : Scope := (table repair,fourRows)

private def raw : State := (fourRows,initial (exampleScope false))

private def hue (p : Literal Nat) : Fin 3 := ⟨p.1 % 3,Nat.mod_lt _ (by decide)⟩

private theorem unused_hue : ∀ a b : Fin 3,∃ c : Fin 3,c ≠ a ∧ c ≠ b := by
  decide +kernel

private theorem allows {p q : Literal Nat}
    (hp : p ∈ WitnessBinary.alphabet fourRows) (hq : q ∈ WitnessBinary.alphabet fourRows)
    (safe : p.1 / 3 = q.1 / 3 ∨ hue p ≠ hue q) : Support.allowedPair (table false) p q = true := by
  unfold Support.allowedPair table
  rw [GuardImplicationTable.read_records,ite_eq_left hp,List.contains_iff_mem]
  apply List.mem_filter.mpr
  refine ⟨hq,?_⟩
  change ((p.1 / 3 == q.1 / 3) || (p.1 % 3 != q.1 % 3)) = true
  rcases safe with same | different
  · exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr same))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (bne_iff_ne.mpr (fun h => different (Fin.ext h))))

private theorem row_is_palette {r : Clause Nat} (listed : r ∈ fourRows) : ∃ i,r = colourRow i := by
  simp only [fourRows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

theorem unconditioned_path_is_fixed : step raw.1 raw.2 = raw.2 := by
  apply (step_fixed_iff _ _).mpr
  intro e used r hr
  have present : e ∈ initial (exampleScope false) := used
  obtain ⟨ha,hb,aa,bb,_,_⟩ := WitnessPairLearning.edges_exact.mp present
  obtain ⟨i,ident⟩ := row_is_palette hr
  obtain ⟨k,left,right⟩ := unused_hue (hue e.1) (hue e.2)
  let p : Literal Nat := (3*i+k.val,true)
  have hp : p ∈ r := by
    rw [ident]
    have little := k.isLt
    have vals : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases vals with h | h | h <;> simp [p,h,colourRow]
  have ph : hue p = k := by
    apply Fin.ext
    have little := k.isLt
    change (3*i+k.val) % 3 = k.val
    omega
  have pa : p ∈ WitnessBinary.alphabet fourRows :=
    WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨r,hr,hp⟩)
  have ap : hue e.1 ≠ hue p := fun eq => left (ph.symm.trans eq.symm)
  have bp : hue e.2 ≠ hue p := fun eq => right (ph.symm.trans eq.symm)
  have pp := allows pa pa (Or.inl rfl)
  refine ⟨p,hp,?_,?_⟩
  · exact WitnessPairLearning.edges_exact.mpr ⟨ha,pa,aa,pp,allows ha pa (Or.inr ap),
      allows pa ha (Or.inr ap.symm)⟩
  · exact WitnessPairLearning.edges_exact.mpr ⟨hb,pa,bb,pp,allows hb pa (Or.inr bp),
      allows pa hb (Or.inr bp.symm)⟩

theorem unconditioned_path_is_open : basic (exampleScope false) = none := by
  have stable : close raw = raw.2 := Function.iterate_fixed unconditioned_path_is_fixed raw.2.length
  have notKilled : killed raw ≠ true := by
    intro dead
    obtain ⟨r,hr,absent⟩ := List.any_eq_true.mp dead
    obtain ⟨i,ident⟩ := row_is_palette hr
    let p : Literal Nat := (3*i,true)
    have hp : p ∈ r := by rw [ident]; exact List.mem_cons_self
    have pa : p ∈ WitnessBinary.alphabet fourRows :=
      WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨r,hr,hp⟩)
    have pp := allows pa pa (Or.inl rfl)
    have diagonal : (p,p) ∈ raw.2 := WitnessPairLearning.edges_exact.mpr ⟨pa,pa,pp,pp,pp,pp⟩
    have yes : (r.any fun l => raw.2.contains (l,l)) = true :=
      List.any_eq_true.mpr ⟨p,hp,List.contains_iff_mem.mpr diagonal⟩
    change (!(r.any fun l => raw.2.contains (l,l))) = true at absent
    rw [yes] at absent
    cases absent
  have tooMany : ¬ raw.1.length ≤ 3 := by decide
  change report (raw.1,close raw) = none
  rw [stable]
  change report raw = none
  unfold report
  rw [ite_eq_right notKilled,ite_eq_right tooMany]

private def pinRows : CNF Nat := WitnessSeparator.pinned ((table false,(0,true)),tailRows)
private def pinBoard : State := (pinRows,initial (table false,pinRows))

private theorem pin_step_one_nonempty : (step pinBoard.1 pinBoard.2).isEmpty = false := by
  decide +kernel

private theorem pin_step_two_empty : step pinBoard.1 (step pinBoard.1 pinBoard.2) = [] := by
  decide +kernel

theorem pin_then_two_rounds :
    (step pinBoard.1 pinBoard.2).isEmpty = false ∧ close pinBoard = [] := by
  have within : 2 ≤ pinBoard.2.length := by decide +kernel
  have second : (step pinBoard.1)^[2] pinBoard.2 = [] := by
    simpa only [Function.iterate_succ_apply,Function.iterate_one,Function.iterate_zero_apply] using pin_step_two_empty
  have fixed : step pinBoard.1 ((step pinBoard.1)^[2] pinBoard.2) = (step pinBoard.1)^[2] pinBoard.2 := by
    rw [second]
    rfl
  exact ⟨pin_step_one_nonempty,(close_of_iterate within fixed).trans second⟩

private theorem solve_small_report {s : Scope} {b : Bool} (size : s.2.length ≤ 4)
    (answer : b = true ↔ Covered s.1 s.2) : solve s = some b := by
  obtain ⟨a,ha,proof⟩ := solve_complete (s := s) size
  exact ha.trans (congrArg some (Bool.eq_iff_iff.mpr (proof.trans answer.symm)))

theorem conditioned_four_way_refutes : solve (exampleScope false) = some false :=
  solve_small_report (s := exampleScope false) (by decide)
    ⟨Bool.noConfusion,fun h => (WitnessPairLearning.four_way_has_no_joint_cover h).elim⟩

private def repairWitness : Clause Nat := [(0,true),(4,true),(8,true),(11,true)]

private theorem repaired_cover : Covered (table true) fourRows := by
  refine ⟨repairWitness,?_,by decide +kernel,?_⟩
  · intro p hp
    simp only [repairWitness,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  · intro r hr
    simp only [fourRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0,true),by decide,by decide⟩
    · exact ⟨(4,true),by decide,by decide⟩
    · exact ⟨(8,true),by decide,by decide⟩
    · exact ⟨(11,true),by decide,by decide⟩

theorem one_link_repair_accepts : solve (exampleScope true) = some true :=
  solve_small_report (s := exampleScope true) (by decide) ⟨fun _ => repaired_cover,fun _ => rfl⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPath
