import ResidualCyclicWindowAffinePathOrderNative

/-! A graph obtained from pair projections can propose an order even when
an additional affine relation is needed to present the source. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Overlay

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineRelativeBasis (holds_append select)

set_option maxHeartbeats 1550000
set_option maxRecDepth 15500

abbrev Blocks := List Names

def pairBoard (s : State) : Rows :=
  let cs := PathOrder.charts s
  PathOrder.reconstruction cs (PathOrder.links s.1 cs)

def higher (s : State) : Rows :=
  select (pairBoard s) s.1

def augmented (s : State) : State := (pairBoard s ++ higher s,s.2)

theorem higher_exact (s : State) :
    AffineRelativeBasis.Presents (pairBoard s) s.1 (higher s) :=
  AffineRelativeBasis.select_exact _ _

theorem augmented_rows (s : State) (a : Nat → Bool) :
    (augmented s).1.Holds a ↔ s.1.Holds a := by
  change ((pairBoard s ++ higher s) : Rows).Holds a ↔ s.1.Holds a
  rw [holds_append]
  exact ⟨fun ⟨back,left⟩ => (higher_exact s a back).mp left,
    fun src =>
      let back := PathOrder.reconstruction_entailed s src
      ⟨back,(higher_exact s a back).mpr src⟩⟩

theorem augmented_sat (s : State) : Satisfiable (augmented s) ↔ Satisfiable s :=
  exists_congr fun a => (augmented_rows s a).and Iff.rfl

theorem higher_sub {s : State} {e : Eqn} (used : e ∈ higher s) : e ∈ s.1 :=
  List.mem_reverse.mp ((AffineRelativeBasis.select_sublist (pairBoard s) s.1).subset used)

theorem higher_minimal (s : State) (live : XORSAT.Satisfiable s.1) {other : Rows}
    (same : AffineRelativeBasis.Presents (pairBoard s) s.1 other) : (higher s).length ≤ other.length := by
  refine AffineRelativeBasis.select_minimal _ _ _ ?_ same
  obtain ⟨a,src⟩ := live
  exact ⟨a,(holds_append ..).mpr ⟨src,PathOrder.reconstruction_entailed s src⟩⟩

private theorem cutBoard_model (es : Rows) (past : Names) {a : Nat → Bool} (src : es.Holds a) :
    (CutStream.cutBoard es past).Holds a := by
  have project (g : Names) : (Marginal.projectTo es g).Holds a :=
    (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,src⟩
  exact (holds_append ..).mpr ⟨project past,project _⟩

private theorem project_side (es : Rows) (past : Names) (side : Bool) (a : Nat → Bool) :
    let g := if side then past else outsideNames es past
    (Marginal.projectTo es g).Holds a ↔
      ∃ b, es.Holds b ∧ ∀ v, past.contains v = side → b v = a v := by
  let g := if side then past else outsideNames es past
  have belongs (v : Nat) (used : v ∈ XORSAT.labels es) : v ∈ g ↔ past.contains v = side := by
    cases side <;> simp [g,outsideNames,used]
  have copied (b : Nat → Bool) (valid : es.Holds b) :
      es.Holds (CutStream.splice (XORSAT.labels es) b a) := by
    intro e he
    have eq (v : Nat) (hv : v ∈ e.vars) : CutStream.splice (XORSAT.labels es) b a v = b v := by
      have labeled := XORSAT.mem_labels.mpr ⟨e,he,hv⟩
      simp [CutStream.splice,labeled]
    unfold AffineEquation.Holds
    rw [List.map_congr_left eq]
    exact valid e he
  change (Marginal.projectTo es g).Holds a ↔ _
  rw [Marginal.projectTo,AffineRows.project_exact]
  constructor
  · rintro ⟨b,agrees,valid⟩
    let c := CutStream.splice (XORSAT.labels es) b a
    refine ⟨c,copied b valid,?_⟩
    intro v hv
    by_cases used : v ∈ XORSAT.labels es
    · have visible := (belongs v used).mpr hv
      simpa [c,CutStream.splice,used] using agrees v (by simp [outsideNames,visible])
    · simp [c,CutStream.splice,used]
  · rintro ⟨b,valid,agrees⟩
    let c := CutStream.splice (XORSAT.labels es) b a
    refine ⟨c,?_,copied b valid⟩
    intro v hv
    by_cases used : v ∈ XORSAT.labels es
    · have visible : v ∈ g := by simpa [outsideNames,used] using hv
      simpa [c,CutStream.splice,used] using agrees v ((belongs v used).mp visible)
    · simp [c,CutStream.splice,used]

theorem cut_rank_congr {es back : Rows} (past : Names) (live : XORSAT.Satisfiable es)
    (same : ∀ a, es.Holds a ↔ back.Holds a) :
    (CutStream.cutRows es past).length = (CutStream.cutRows back past).length := by
  have sameBase (a : Nat → Bool) :
      (CutStream.cutBoard es past).Holds a ↔ (CutStream.cutBoard back past).Holds a := by
    have sameSide (side : Bool) :
        (Marginal.projectTo es (if side then past else outsideNames es past)).Holds a ↔
        (Marginal.projectTo back (if side then past else outsideNames back past)).Holds a :=
      (project_side es past side a).trans ((exists_congr fun b => (same b).and Iff.rfl).trans
        (project_side back past side a).symm)
    exact (holds_append ..).trans (((sameSide true).and (sameSide false)).trans (holds_append ..).symm)
  obtain ⟨a,src⟩ := live
  have rear := (same a).mp src
  have live1 : XORSAT.Satisfiable (es ++ CutStream.cutBoard es past) :=
    ⟨a,(holds_append ..).mpr ⟨src,cutBoard_model es past src⟩⟩
  have live2 : XORSAT.Satisfiable (back ++ CutStream.cutBoard back past) :=
    ⟨a,(holds_append ..).mpr ⟨rear,cutBoard_model back past rear⟩⟩
  exact Nat.le_antisymm
    (AffineRelativeBasis.select_minimal _ _ _ live1 (fun b h =>
      (AffineRelativeBasis.select_exact _ _ b ((sameBase b).mp h)).trans (same b).symm))
    (AffineRelativeBasis.select_minimal _ _ _ live2 (fun b h =>
      (AffineRelativeBasis.select_exact _ _ b ((sameBase b).mpr h)).trans (same b)))

private theorem select_append (base first rest : Rows) :
    select base (first ++ rest) = select (select base first ++ base) rest ++ select base first := by
  let kept := select base first
  have loop (todo fresh : Rows) :
      todo.foldl (AffineRelativeBasis.step base) (fresh ++ kept) =
        todo.foldl (AffineRelativeBasis.step (kept ++ base)) fresh ++ kept := by
    induction todo generalizing fresh with
    | nil => rfl
    | cons row todo ih =>
      have one : AffineRelativeBasis.step base (fresh ++ kept) row =
          AffineRelativeBasis.step (kept ++ base) fresh row ++ kept := by
        unfold AffineRelativeBasis.step
        rw [List.append_assoc]
        split <;> rfl
      rw [List.foldl_cons,List.foldl_cons,one,ih]
  simpa only [kept,select,List.foldl_append,List.nil_append] using loop rest []

def pairCut (s : State) (past : Names) : Rows :=
  select (CutStream.cutBoard s.1 past) (pairBoard s)

def higherCut (s : State) (past : Names) : Rows :=
  select (pairCut s past ++ CutStream.cutBoard s.1 past) (higher s)

/-- The exact increase at a cut is the remaining rank of the higher-order
equations after accounting for both cut-local projections and the pair part. -/
theorem cut_rank_split (s : State) (past : Names) (live : XORSAT.Satisfiable s.1) :
    (CutStream.cutRows s.1 past).length = (pairCut s past).length + (higherCut s past).length := by
  let base := CutStream.cutBoard s.1 past
  let reb := (augmented s).1
  obtain ⟨a,src⟩ := live
  have onBase := cutBoard_model s.1 past src
  have liveSrc : XORSAT.Satisfiable (s.1 ++ base) :=
    ⟨a,(holds_append ..).mpr ⟨src,onBase⟩⟩
  have liveReb : XORSAT.Satisfiable (reb ++ base) :=
    ⟨a,(holds_append ..).mpr ⟨(augmented_rows s a).mpr src,onBase⟩⟩
  have equalRank : (select base s.1).length = (select base reb).length := by
    apply Nat.le_antisymm
    · exact AffineRelativeBasis.select_minimal _ _ _ liveSrc (fun b localFit =>
        (AffineRelativeBasis.select_exact base reb b localFit).trans (augmented_rows s b))
    · exact AffineRelativeBasis.select_minimal _ _ _ liveReb (fun b localFit =>
        (AffineRelativeBasis.select_exact base s.1 b localFit).trans (augmented_rows s b).symm)
  change (select base s.1).length = (select base (pairBoard s)).length +
    (select (select base (pairBoard s) ++ base) (higher s)).length
  rw [equalRank,show reb = pairBoard s ++ higher s from rfl,select_append,List.length_append,Nat.add_comm]

theorem cut_rank_budget (s : State) (past : Names) (live : XORSAT.Satisfiable s.1) :
    (CutStream.cutRows s.1 past).length ≤ (pairCut s past).length + (higher s).length := by
  rw [cut_rank_split s past live]
  exact Nat.add_le_add_left (AffineRelativeBasis.select_length ..) _

theorem cut_rank_crossing (s : State) (past : Names) (live : XORSAT.Satisfiable s.1) :
    (CutStream.cutRows s.1 past).length ≤
      ((pairBoard s).filter (PathOrder.crosses past)).length +
      ((higher s).filter (PathOrder.crosses past)).length := by
  have names : ∀ e ∈ (augmented s).1,e.vars ⊆ XORSAT.labels s.1 := by
    intro e he
    rcases List.mem_append.mp he with pair | rest
    · exact PathOrder.reconstruction_names s pair
    · exact fun v hv => XORSAT.mem_labels.mpr ⟨e,higher_sub rest,hv⟩
  have bound := PathOrder.cut_rank_le_crossing s.1 (augmented s).1 past live
    (augmented_rows s) names
  simpa only [augmented,List.filter_append,List.length_append] using bound

/-- Construct the pair data once. A successful order is checked against the
original clause partition, and the ordered instance contains the full relation. -/
def prepare (s : State) : State × Option Blocks :=
  let cs := PathOrder.charts s
  let ls := PathOrder.links s.1 cs
  let back := PathOrder.reconstruction cs ls
  ((back ++ select back s.1,s.2),PathOrder.order (cs.map Prod.fst) ls)

theorem prepare_augmented (s : State) : (prepare s).1 = augmented s := rfl

theorem prepare_perm {s : State} {gs : Blocks} (ready : (prepare s).2 = some gs) :
    gs.Perm (Marginal.layout s) := by
  have eq : (PathOrder.charts s).map Prod.fst = Marginal.layout s := by
    simp [PathOrder.charts,List.map_map,Function.comp_def]
  have nodup : (Marginal.layout s).Nodup := Bridge.groups_nodup ([],Marginal.ambient s)
  simpa only [eq] using
    PathOrder.order_perm (eq.symm ▸ nodup) (show PathOrder.order ((PathOrder.charts s).map Prod.fst)
      (PathOrder.links s.1 (PathOrder.charts s)) = some gs from ready)

#print axioms augmented_rows
#print axioms augmented_sat
#print axioms higher_minimal
#print axioms cut_rank_congr
#print axioms cut_rank_split
#print axioms cut_rank_budget
#print axioms cut_rank_crossing
#print axioms prepare_augmented
#print axioms prepare_perm

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Overlay
