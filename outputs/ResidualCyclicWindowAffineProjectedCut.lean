import ResidualCyclicWindowAffineLocalRebaseNative
import ResidualAffineLocalBinaryInterfaceNative

/-! Use one binary implication table to project both sides of a split onto
their affine labels. The two witnesses can then be spliced at the original cut. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names mem_local mem_outside)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)

namespace BoundaryCNF
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundaryCNF boundary_exact boundary_length boundary_scope boundary_width visiblePorts)
end BoundaryCNF

set_option maxHeartbeats 3100000
set_option maxRecDepth 17000

abbrev Oracle := GuardImplicationTable.Oracle

def leftNames (es : Rows) (g : Names) : Names := (XORSAT.labels es).filter g.contains

def rightNames (es : Rows) (g : Names) : Names := (XORSAT.labels es).filter fun v => !g.contains v

def project (f : CNF Nat) (o : Oracle) (ports : Names) : CNF Nat :=
  (BinaryCoreSummary.catalog (BoundaryCNF.visiblePorts f ports)).filter (clauseCheck o)

def trim (s : State) (o : Oracle) (g : Names) : State :=
  (s.1,project s.2 o (leftNames s.1 g) ++ project s.2 o (rightNames s.1 g))

theorem trim_width (s : State) (g : Names) :
    ∀ c ∈ (trim s (GuardImplicationTable.build s.2) g).2,c.length ≤ 2 :=
  fun c hr => (List.mem_append.mp hr).elim (BoundaryCNF.boundary_width s.2 (leftNames s.1 g) c) (BoundaryCNF.boundary_width s.2 (rightNames s.1 g) c)

theorem trim_label {s : State} {g : Names} {v : Nat}
    (inBody : v ∈ (trim s (GuardImplicationTable.build s.2) g).2.vars) : v ∈ XORSAT.labels s.1 := by
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp inBody
  rcases List.mem_append.mp hc with left | right
  · exact (List.mem_filter.mp (BoundaryCNF.boundary_scope s.2 (leftNames s.1 g) left hb)).1
  · exact (List.mem_filter.mp (BoundaryCNF.boundary_scope s.2 (rightNames s.1 g) right hb)).1

theorem trim_local (s : State) (g : Names) :
    CutStream.LocalOn (TwoTerminal.localRows (trim s (GuardImplicationTable.build s.2) g).2 g) g := by
  intro v hv
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp hv
  obtain ⟨used,l,hl,inside⟩ := mem_local.mp hc
  rcases List.mem_append.mp used with left | right
  · exact List.contains_iff_mem.mp (List.mem_filter.mp (BoundaryCNF.boundary_scope s.2 (leftNames s.1 g) left hb)).2
  · have off := (List.mem_filter.mp (BoundaryCNF.boundary_scope s.2 (rightNames s.1 g) right hl)).2
    simp [inside] at off

theorem trim_length (s : State) (g : Names) :
    (trim s (GuardImplicationTable.build s.2) g).2.length ≤
      (1 + 2 * (leftNames s.1 g).length + 4 * (leftNames s.1 g).length^2) +
      (1 + 2 * (rightNames s.1 g).length + 4 * (rightNames s.1 g).length^2) := by
  unfold trim
  rw [List.length_append]
  exact Nat.add_le_add (BoundaryCNF.boundary_length s.2 _) (BoundaryCNF.boundary_length s.2 _)

theorem trim_body (s : State) {g : Names} (width : ∀ c ∈ s.2,c.length ≤ 2)
    (locality : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) (a : Nat → Bool) :
    (trim s (GuardImplicationTable.build s.2) g).2.eval a = true ↔
      ∃ b : Nat → Bool,s.2.eval b = true ∧ ∀ v ∈ XORSAT.labels s.1,b v = a v := by
  have l := BoundaryCNF.boundary_exact width (leftNames s.1 g) a
  have r := BoundaryCNF.boundary_exact width (rightNames s.1 g) a
  change (BoundaryCNF.boundaryCNF s.2 (leftNames s.1 g) ++ BoundaryCNF.boundaryCNF s.2 (rightNames s.1 g)).eval a = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true,l,r]
  constructor
  · rintro ⟨⟨x,xModel,xAgree⟩,⟨y,yModel,yAgree⟩⟩
    let b := CutStream.splice g x y
    have holdsInside : (TwoTerminal.localRows s.2 g).eval b = (TwoTerminal.localRows s.2 g).eval x :=
      CNF.eval_congr fun v hv => by simp [b,CutStream.splice,locality hv]
    have holdsOutside : (TwoTerminal.outsideRows s.2 g).eval b = (TwoTerminal.outsideRows s.2 g).eval y := by
      apply CNF.eval_congr
      intro v hv
      obtain ⟨c,hc,sign,used⟩ := CNF.mem_vars.mp hv
      simp [b,CutStream.splice,(mem_outside.mp hc).2 (v,sign) used]
    have fromLeft (v : Nat) (hv : v ∈ XORSAT.labels s.1) (inside : v ∈ g) : b v = a v := by
      simpa [b,CutStream.splice,inside] using xAgree v (by simp [leftNames,hv,inside])
    have fromRight (v : Nat) (hv : v ∈ XORSAT.labels s.1) (outside : v ∉ g) : b v = a v := by
      simpa [b,CutStream.splice,outside] using yAgree v (by simp [rightNames,hv,outside])
    refine ⟨b,?_,fun v hv => if h : v ∈ g then fromLeft v hv h else fromRight v hv h⟩
    rw [LeafContraction.ordinary_join s.2 g b,holdsInside,holdsOutside,Bool.and_eq_true]
    exact ⟨(CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp xModel c (mem_local.mp hc).1,
      (CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp yModel c (mem_outside.mp hc).1⟩
  · rintro ⟨b,model,agrees⟩
    exact ⟨⟨b,model,fun v hv => agrees v (List.mem_filter.mp hv).1⟩,
      ⟨b,model,fun v hv => agrees v (List.mem_filter.mp hv).1⟩⟩

theorem eqn_carry {e : Eqn} {a b : Nat → Bool} (agree : ∀ v ∈ e.vars,b v = a v)
    (one : e.Holds a) : e.Holds b := by
  unfold AffineEquation.Holds at one ⊢
  rwa [List.map_congr_left agree]

theorem trim_exact (s : State) {g : Names} (width : ∀ c ∈ s.2,c.length ≤ 2)
    (locality : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) :
    Satisfiable (trim s (GuardImplicationTable.build s.2) g) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,rows,body⟩
    obtain ⟨b,bModel,agrees⟩ := (trim_body s width locality a).mp body
    exact ⟨b,fun e he => eqn_carry (fun v hv => agrees v (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)) (rows e he),bModel⟩
  · rintro ⟨a,rows,body⟩
    exact ⟨a,rows,(trim_body s width locality a).mpr ⟨a,body,fun _ _ => rfl⟩⟩

#print axioms trim_label
#print axioms trim_local
#print axioms trim_length
#print axioms trim_body
#print axioms trim_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut
