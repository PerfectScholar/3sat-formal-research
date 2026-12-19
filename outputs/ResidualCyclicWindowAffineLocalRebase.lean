import ResidualCyclicWindowAffinePartialJoinNative
import ResidualBinaryExactClosurePacketsNative
import ResidualAffineHornNative

/-! Local affine consequences can eliminate generators of the relative cut
before its parity words are formed. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (Presents holds_append select)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors (outsideNames)

set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

def OnSide (g : Names) (e : Eqn) : Prop :=
  e.vars ⊆ g ∨ ∀ v ∈ e.vars,v ∉ g

private theorem carry {e : Eqn} {a b : Nat → Bool} (same : ∀ v ∈ e.vars,a v = b v)
    (valid : e.Holds a) : e.Holds b := by
  unfold AffineEquation.Holds at valid ⊢
  rwa [← List.map_congr_left same]

private theorem project_model (es : Rows) (g : Names) {a : Nat → Bool} (valid : es.Holds a) :
    (Marginal.projectTo es g).Holds a :=
  (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,valid⟩

private theorem board_model (es : Rows) (g : Names) {a : Nat → Bool} (valid : es.Holds a) :
    (CutStream.cutBoard es g).Holds a :=
  (holds_append ..).mpr ⟨project_model es g valid,project_model es _ valid⟩

private theorem known_scope {es : Rows} {g : Names} {a : Nat → Bool}
    (base : (Marginal.projectTo es g).Holds a) {e : Eqn} (fromFull : e ∈ es)
    (scope : e.vars ⊆ g) : e.Holds a := by
  obtain ⟨b,agree,valid⟩ := (AffineRows.project_exact ..).mp base
  exact carry (fun v hv => agree v (by simp [outsideNames,scope hv])) (valid _ fromFull)

theorem local_board {es extra : Rows} {g : Names} {a : Nat → Bool}
    (localRows : ∀ e ∈ extra,OnSide g e) (new : (CutStream.cutBoard (es ++ extra) g).Holds a) :
    extra.Holds a := by
  obtain ⟨left,right⟩ := (holds_append ..).mp new
  intro e he
  have listed : e ∈ es ++ extra := List.mem_append_right _ he
  rcases localRows e he with inside | outside
  · exact known_scope (g := g) left listed inside
  · apply known_scope (g := outsideNames (es ++ extra) g) right listed
    intro v hv
    simp only [outsideNames,List.mem_filter,Bool.not_eq_true']
    exact ⟨XORSAT.mem_labels.mpr ⟨e,listed,hv⟩,by simpa using outside v hv⟩

theorem base_mono {es extra : Rows} {g : Names} {a : Nat → Bool}
    (new : (CutStream.cutBoard (es ++ extra) g).Holds a) : (CutStream.cutBoard es g).Holds a := by
  obtain ⟨left,right⟩ := (holds_append ..).mp new
  have transfer {p q : Names} (fit : p ⊆ q) (proj : (Marginal.projectTo (es ++ extra) q).Holds a) :
      (Marginal.projectTo es p).Holds a := by
    obtain ⟨b,agree,full⟩ := (AffineRows.project_exact ..).mp proj
    have before : es.Holds b := (holds_append ..).mp full |>.1
    intro e he
    have atB := project_model es p before e he
    apply carry _ atB
    intro v hv
    exact agree v (by simp [outsideNames,fit (Marginal.projectTo_scope he hv)])
  have subset : outsideNames es g ⊆ outsideNames (es ++ extra) g := by
    intro v hv
    obtain ⟨named,off⟩ := List.mem_filter.mp hv
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp named
    exact List.mem_filter.mpr ⟨XORSAT.mem_labels.mpr ⟨e,List.mem_append_left _ he,hv⟩,off⟩
  exact (holds_append ..).mpr ⟨transfer (fun _ h => h) left,transfer subset right⟩

theorem prior_cut_presents (es extra : Rows) (g : Names)
    (localRows : ∀ e ∈ extra,OnSide g e) :
    Presents (CutStream.cutBoard (es ++ extra) g) (es ++ extra) (CutStream.cutRows es g) := by
  intro a new
  exact (AffineRelativeBasis.select_exact (CutStream.cutBoard es g) es a (base_mono new)).trans
    ⟨fun h => (holds_append ..).mpr ⟨h,local_board localRows new⟩,fun h => ((holds_append ..).mp h).1⟩

theorem local_rank_exact (es extra : Rows) (g : Names) (localRows : ∀ e ∈ extra,OnSide g e)
    (live : XORSAT.Satisfiable (es ++ extra)) :
    (CutStream.cutRows (es ++ extra) g).length =
      (select (CutStream.cutBoard (es ++ extra) g) (CutStream.cutRows es g)).length := by
  let h := CutStream.cutBoard (es ++ extra) g
  let old := CutStream.cutRows es g
  have source := prior_cut_presents es extra g localRows
  obtain ⟨a,valid⟩ := live
  have ambient : h.Holds a := board_model (es ++ extra) g valid
  have baseLive : XORSAT.Satisfiable ((es ++ extra) ++ h) :=
    ⟨a,(holds_append ..).mpr ⟨valid,ambient⟩⟩
  have oldLive : XORSAT.Satisfiable (old ++ h) :=
    ⟨a,(holds_append ..).mpr ⟨(source a ambient).mpr valid,ambient⟩⟩
  exact Nat.le_antisymm
    (AffineRelativeBasis.select_minimal h (es ++ extra) (select h old) baseLive
      (fun b hb => (AffineRelativeBasis.select_exact h old b hb).trans (source b hb)))
    (AffineRelativeBasis.select_minimal h old (CutStream.cutRows (es ++ extra) g) oldLive
      (fun b hb => (AffineRelativeBasis.select_exact h (es ++ extra) b hb).trans (source b hb).symm))

theorem local_rank_le (es extra : Rows) (g : Names) (localRows : ∀ e ∈ extra,OnSide g e)
    (live : XORSAT.Satisfiable (es ++ extra)) :
    (CutStream.cutRows (es ++ extra) g).length ≤ (CutStream.cutRows es g).length := by
  rw [local_rank_exact es extra g localRows live]
  exact AffineRelativeBasis.select_length _ _

#print axioms local_board
#print axioms base_mono
#print axioms prior_cut_presents
#print axioms local_rank_exact
#print axioms local_rank_le

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase
