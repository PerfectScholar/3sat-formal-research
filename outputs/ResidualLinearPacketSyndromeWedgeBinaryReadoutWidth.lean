import ResidualAffinePhaseMaskJointFactors
import ResidualAffineWidthTwoStructure

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)
open BoundaryStates (majority)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout
  (board board_rows board_exact equation support support_sublist support_assign sum_single sum_zero)
open CanonicalResidual.SignedAffineStamps (certificate stamp)

set_option maxHeartbeats 2900000
set_option maxRecDepth 12500

theorem wide_readout_witness {F : Equations} {e : Eqn} (used : e ∈ board F)
    (wide : 2 < e.vars.length) :
    ∃ a b c : Nat → Bool, F.Holds a ∧ F.Holds b ∧ F.Holds c ∧
      ¬ e.Holds (fun v => majority (a v) (b v) (c v)) := by
  classical
  by_cases live : XORSAT.Satisfiable F
  · have source := used
    rw [board_rows live] at source
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp source
    let ns := XORSAT.labels F
    let st := stamp (certificate F).1 ns v
    let ds := support ns st.2.coeffs
    change 2 < (v::ds).length at wide
    have long : 1 < ds.length := by simp only [List.length_cons] at wide; omega
    have two : ∃ x y rest, ds = x::y::rest := by
      cases hs : ds with
      | nil => simp [hs] at long
      | cons x tail =>
        cases tail with
        | nil => simp [hs] at long
        | cons y rest => exact ⟨x,y,rest,rfl⟩
    obtain ⟨x,y,rest,hds⟩ := two
    have uniq : ds.Nodup := (XORSAT.nodup_labels F).sublist (support_sublist _ _)
    have hx : x ∈ ds := by simp [hds]
    have hy : y ∈ ds := by simp [hds]
    have unequal : x ≠ y := by
      intro h
      exact (List.nodup_cons.mp (hds ▸ uniq)).1 (by simp [h])
    obtain ⟨a,ha,readA⟩ := support_assign F live v (fun _ => false)
    obtain ⟨b,hb,readB⟩ := support_assign F live v (fun w => w == x)
    obtain ⟨c,hc,readC⟩ := support_assign F live v (fun w => w == y)
    have equationAt (m : Nat → Bool) (good : F.Holds m) :
        m v + ((ds.map m).sum : Bool) = st.2.rhs :=
      (board_exact F m).mpr good _ used
    have z : ((ds.map a).sum : Bool) = false := by
      rw [List.map_congr_left (g := fun _ => false) (fun w hw => readA w hw),sum_zero]
    have p : ((ds.map b).sum : Bool) = true := by
      rw [List.map_congr_left (g := fun w => w == x) (fun w hw => readB w hw)]
      exact sum_single ds uniq hx
    have q : ((ds.map c).sum : Bool) = true := by
      rw [List.map_congr_left (g := fun w => w == y) (fun w hw => readC w hw)]
      exact sum_single ds uniq hy
    have rawA := equationAt a ha
    have rawB := equationAt b hb
    have rawC := equationAt c hc
    have aValue : a v = st.2.rhs := by simpa [z,← Bool.zero_eq_false] using rawA
    have flip (d rhs : Bool) : d + true = rhs → d = !rhs := by cases d <;> cases rhs <;> decide
    have bValue := flip _ _ (p ▸ rawB)
    have cValue := flip _ _ (q ▸ rawC)
    let m := fun w => majority (a w) (b w) (c w)
    have empty (w : Nat) (hw : w ∈ ds) : m w = false := by
      change majority (a w) (b w) (c w) = false
      rw [readA w hw,readB w hw,readC w hw]
      by_cases fixed : w = x
      · subst w
        simp [unequal,majority]
      · simp [beq_eq_false_iff_ne.mpr fixed,majority]
    have other : m v = !st.2.rhs := by
      change majority (a v) (b v) (c v) = !st.2.rhs
      rw [aValue,bValue,cValue]
      cases st.2.rhs <;> rfl
    refine ⟨a,b,c,ha,hb,hc,fun bad => ?_⟩
    change m v + ((ds.map m).sum : Bool) = st.2.rhs at bad
    rw [List.map_congr_left (g := fun _ => false) empty,sum_zero,other] at bad
    have impossible (bit : Bool) : (!bit) + false ≠ bit := by cases bit <;> decide
    exact impossible _ bad
  · have dead : (CanonicalResidual.SignedAffineStamps.analyze F).1 ≠ true :=
      fun h => live ((CanonicalResidual.SignedAffineStamps.analyze_live F).mp h)
    have rows : board F = [⟨[],true⟩] := by simp [board,dead]
    rw [rows,List.mem_singleton] at used
    subst e
    simp at wide

theorem subboard_width_exact {F G : Equations} (sub : G ⊆ board F) :
    AffineWidthTwo.Narrow G ↔ (AffineWidthTwo.replace G).isSome = true := by
  constructor
  · intro h
    exact (AffineWidthTwo.replace_complete G).mpr ⟨G,h,fun _ => Iff.rfl⟩
  · intro success e he
    obtain ⟨H,narrow,eqv⟩ := (AffineWidthTwo.replace_complete G).mp success
    by_contra! wide
    obtain ⟨a,b,c,ha,hb,hc,violates⟩ := wide_readout_witness (sub he) wide
    have lift (a : Nat → Bool) (source : F.Holds a) : H.Holds a :=
      (eqv a).mp (fun r hr => (board_exact F a).mpr source r (sub hr))
    have stays := AffineWidthTwo.majorityClosed_narrow narrow a b c (lift a ha) (lift b hb) (lift c hc)
    exact violates (((eqv _).mpr stays) e he)

theorem packet_affine_subboard {q p : AffineClauseVolume.Query} (hp : p ∈ Joint.packets q) :
    p.1 ⊆ board (observed q).1 := by
  let t := Joint.normalized (observed q)
  change p ∈ Joint.nullary t :: (Joint.groups t).map (Joint.packet t) at hp
  intro e he
  rcases List.mem_cons.mp hp with rfl | grouped
  · exact (List.mem_filter.mp he).1
  · obtain ⟨B,_,rfl⟩ := List.mem_map.mp grouped
    exact (List.mem_filter.mp he).1

theorem packet_width_exact {q p : AffineClauseVolume.Query} (hp : p ∈ Joint.packets q) :
    AffineWidthTwo.Narrow p.1 ↔ (AffineWidthTwo.replace p.1).isSome = true :=
  subboard_width_exact (packet_affine_subboard hp)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout
