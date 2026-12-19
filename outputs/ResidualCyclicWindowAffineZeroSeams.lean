import ResidualCyclicWindowAffineHigherOverlayNative

/-! Recognize all zero-rank seams compatible with the ordinary clauses
before constructing any local bounded-rank stream. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Seam

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

local notation "mixModel" =>
  CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.merge

set_option maxHeartbeats 1400000
set_option maxRecDepth 15500

def frame (s : State) : State := (s.1,Marginal.ambient s)

def normalized (s : State) : State := Joint.normalized (frame s)

def regions (s : State) : List Names := Joint.groups (normalized s)

def packets (s : State) : List State := Joint.split (normalized s)

theorem normalized_exact (s : State) : Satisfiable (normalized s) ↔ Satisfiable s := by
  refine (Joint.normalized_sat (frame s)).trans ?_
  apply exists_congr
  intro a
  simp [frame,Marginal.ambient,CNF.eval_append,marks_true]

theorem packets_exact (s : State) : Satisfiable s ↔ ∀ p ∈ packets s,Satisfiable p :=
  (normalized_exact s).symm.trans (Joint.split_sat (normalized s))

theorem packets_width {s : State} {p : State} (width : ∀ r ∈ s.2,r.length ≤ 2)
    (picked : p ∈ packets s) : ∀ r ∈ p.2,r.length ≤ 2 := by
  intro r hr
  have comes : r ∈ Marginal.ambient s := Joint.split_clause picked hr
  rcases List.mem_append.mp comes with used | marked
  · exact width r used
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp marked
    exact le_rfl

private theorem board_names {es : Rows} (live : XORSAT.Satisfiable es) {e : Eqn}
    (used : e ∈ Readout.board es) : e.vars ⊆ XORSAT.labels es := by
  rw [Readout.board_rows live] at used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
  intro w hw
  rcases List.mem_cons.mp hw with eq | tail
  · exact eq.symm ▸ hv
  · exact (Readout.support_sublist ..).subset tail

theorem zero_rank_iff_independent {es : Rows} (live : XORSAT.Satisfiable es) (past : Names) :
    (CutStream.cutRows es past).length = 0 ↔ Independent es past := by
  constructor
  · intro empty
    have packed : CutStream.axes es past = some (Pair.pad,Pair.pad) := by
      unfold CutStream.axes
      rw [List.length_eq_zero_iff.mp empty]
      rfl
    apply (independent_iff_merge live).mpr
    intro a b ha hb
    have splice : CutStream.splice past b a = mixModel past a b := by
      funext v
      change CutStream.splice past b a v = if v ∈ past then b v else a v
      simp [CutStream.splice]
    rw [← splice]
    apply (CutStream.splice_exact packed hb ha).mpr
    rfl
  · intro separates
    have localRows := (Readout.detects_all_cuts live past).mp separates
    have small := PathOrder.cut_rank_le_crossing es (Readout.board es) past live
      (Readout.board_exact es) (fun _ => board_names live)
    have none : (Readout.board es).filter (PathOrder.crosses past) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he hit
      simp only [PathOrder.crosses,Bool.and_eq_true,List.any_eq_true] at hit
      obtain ⟨⟨v,hv,known⟩,⟨w,hw,outside⟩⟩ := hit
      have inside := localRows e he v hv w hw (List.contains_iff_mem.mp known)
      simp [inside] at outside
    rw [none] at small
    exact Nat.le_zero.mp small

private theorem ambient_respects {s : State} {past : Names} :
    Joint.Respects (Marginal.ambient s) past ↔ Joint.Respects s.2 past := by
  constructor
  · intro full r used
    exact full r (List.mem_append_left _ used)
  · intro localOnly r used
    rcases List.mem_append.mp used with original | marked
    · exact localOnly r original
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp marked
      intro v hv w hw inside
      simp at hv hw
      simpa [hv,hw] using inside

/-- A cut through whole ordinary clauses has zero rank exactly when it does
not split any block of the reduced joint incidence graph. -/
theorem zero_seam_iff (s : State) (live : XORSAT.Satisfiable s.1) (past : Names) :
    (Joint.Respects s.2 past ∧ (CutStream.cutRows s.1 past).length = 0) ↔
      ∀ g ∈ regions s, Readout.Localizes g past := by
  constructor
  · rintro ⟨ordinary,zero⟩ g hg v hv w hw inside
    have independent := (zero_rank_iff_independent live past).mp zero
    have stays := Joint.groups_finest (frame s) live (ambient_respects.mpr ordinary) independent hg hv inside
    exact stays hw
  · intro whole
    have closed : Joint.Respects (Joint.scaffold (normalized s)) past := by
      intro r hr v hv w hw inside
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
      have active : l.1 ∈ (Joint.scaffold (normalized s)).vars :=
        CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
      obtain ⟨g,hg,inG⟩ := Joint.groups_cover (normalized s) active
      have stays := Joint.group_respects hg r hr l.1 (List.mem_map_of_mem hl) w hw inG
      exact whole g hg l.1 inG w stays inside
    have parts := (Joint.scaffold_cut (frame s) live past).mp closed
    exact ⟨ambient_respects.mp parts.1,(zero_rank_iff_independent live past).mpr parts.2⟩

theorem union_zero (s : State) (live : XORSAT.Satisfiable s.1) {sub : List Names}
    (taken : sub ⊆ regions s) : (CutStream.cutRows s.1 sub.flatten).length = 0 := by
  apply ((zero_seam_iff s live sub.flatten).mpr ?_).2
  intro g hg v hv w hw inUnion
  obtain ⟨h,hh,atH⟩ := List.mem_flatten.mp inUnion
  have same := Bridge.groups_overlap hg (taken hh) hv atH
  exact List.mem_flatten.mpr ⟨h,hh,same ▸ hw⟩

/-- Equivalent affine presentations have the same cuts into whole
regions when the ordinary clauses stay fixed. -/
theorem region_cuts_congr {s t : State} (live : XORSAT.Satisfiable s.1)
    (affine : ∀ a, s.1.Holds a ↔ t.1.Holds a) (clauses : s.2 = t.2) (past : Names) :
    (∀ g ∈ regions s, Readout.Localizes g past) ↔
      (∀ g ∈ regions t, Readout.Localizes g past) := by
  have tLive : XORSAT.Satisfiable t.1 := by
    obtain ⟨a,ha⟩ := live
    exact ⟨a,(affine a).mp ha⟩
  rw [← zero_seam_iff s live past,← zero_seam_iff t tLive past,
    Overlay.cut_rank_congr past live affine,clauses]

#print axioms normalized_exact
#print axioms packets_exact
#print axioms packets_width
#print axioms zero_rank_iff_independent
#print axioms zero_seam_iff
#print axioms union_zero
#print axioms region_cuts_congr

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Seam
