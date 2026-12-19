import ResidualColourPairRigidSelectorOwnershipNative
import ResidualColourPairRigidRowSelectorsControls
import ResidualAffineLocalPreparedRank

/-! Contrast private selectors with an external binary scaffold whose signs change satisfiability. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Equations)

namespace Layout
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (layout piece prepare BasisFits attempt_of_prepared_two_ports)
end Layout

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private def site (x y : Nat) : ChoicesList :=
  [([⟨[x],true⟩],[⟨[y],true⟩]),([⟨[y],true⟩],[⟨[x,y],true⟩])]

private def twoSites : ChoicesList := site 0 1 ++ site 2 3

private def counts (s : AffineAbsorption.State) : List Nat :=
  let region := Layout.layout s
  region.1.map fun b => (b.filter region.2.distinctVars.contains).length

private def cross (xs ys : List Nat) (last : Bool) : Choices :=
  ([⟨xs,false⟩],[⟨ys,last⟩])

private def joint (changed : Bool) : ChoicesList :=
  twoSites ++
    [cross [0] [2] false,cross [0] [2,3] false,
     cross [0,1] [2] false,cross [0,1] [2,3] changed]

private def enough (s : AffineAbsorption.State) (b : Names) : Bool :=
  let p := Layout.boundary (Layout.layout s).2.distinctVars b
  decide (p.length ≤ 2) && ((Layout.prepare (Layout.piece s b) p).all fun part =>
    decide (part.1.length ≤ 1))

private theorem available {qs : ChoicesList}
    (good : ((Layout.layout (localize (close qs))).1.all (enough (localize (close qs)))) = true) :
    ∃ b, primary (close qs) = some b := by
  let s := close qs
  have small : ∀ r ∈ (localize s).2,r.length ≤ 2 := Selectors.clauses_width _ _
  apply Layout.attempt_of_prepared_two_ports small (by decide : 4 ≤ 4)
  intro b hb
  let p := Layout.boundary (Layout.layout (localize s)).2.distinctVars b
  have tests := List.all_eq_true.mp good b hb
  have checked : decide (p.length ≤ 2) && ((Layout.prepare (Layout.piece (localize s) b) p).all fun part =>
      decide (part.1.length ≤ 1)) = true := tests
  obtain ⟨short,rank⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨of_decide_eq_true short,fun part h => ?_⟩
  rw [h] at rank
  exact of_decide_eq_true rank

private theorem available_yes {qs : ChoicesList} (known : ∃ b, primary (close qs) = some b)
    (h : ∃ a,Models qs a) : primary (close qs) = some true := by
  obtain ⟨b,found⟩ := known
  obtain ⟨a,fit⟩ := h
  have eq := (primary_exact found).mpr ⟨a,(close_exact qs a).mpr fit⟩
  exact eq ▸ found

private theorem available_no {qs : ChoicesList} (known : ∃ b, primary (close qs) = some b)
    (h : ¬ ∃ a,Models qs a) : primary (close qs) = some false := by
  obtain ⟨b,found⟩ := known
  have eq : b = false := Bool.eq_false_iff.mpr (fun yes => by
    obtain ⟨a,fit⟩ := (primary_exact found).mp yes
    exact h ⟨a,(close_exact qs a).mp fit⟩)
  exact eq ▸ found

theorem independent_sites :
    Selectors.solveBoard twoSites = none ∧
      counts (Selectors.compile (close twoSites)) = [3,3] ∧
      counts (localize (close twoSites)) = [0,0] ∧
      primary (close twoSites) = some true := by
  have known : ∃ b, primary (close twoSites) = some b := available (by decide +kernel)
  exact ⟨Selectors.Controls.two_independent_sites_escape.1,by decide +kernel,by decide +kernel,
    available_yes known Selectors.Controls.two_independent_sites_escape.2⟩

theorem two_ports (changed : Bool) :
    counts (Selectors.compile (close (joint changed))) = [3,3] ∧
    counts (localize (close (joint changed))) = [2,2] := by
  cases changed <;> constructor <;> decide +kernel

private theorem sat_joint : ∃ a,Models (joint true) a := by
  refine ⟨fun v => v == 1 || v == 3,fun q used => ?_⟩
  simp only [joint,twoSites,site,cross,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [HoldsEither,AffineSystem.Holds,AffineEquation.Holds]
  decide

private theorem unsat_joint : ¬ ∃ a,Models (joint false) a := by
  rintro ⟨a,model⟩
  have a0 := model ([⟨[0],true⟩],[⟨[1],true⟩]) (by simp [joint,twoSites,site])
  have a2 := model ([⟨[2],true⟩],[⟨[3],true⟩]) (by simp [joint,twoSites,site])
  have c00 := model (cross [0] [2] false) (by simp [joint])
  have c01 := model (cross [0] [2,3] false) (by simp [joint])
  have c10 := model (cross [0,1] [2] false) (by simp [joint])
  have c11 := model (cross [0,1] [2,3] false) (by simp [joint])
  simp only [cross,HoldsEither,AffineSystem.Holds,List.forall_mem_singleton,
    AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at a0 a2 c00 c01 c10 c11
  have expos (x y : Bool) : x = true ∨ y = true → x = true ∨ x + y = true := by
    cases x <;> cases y <;> decide
  rcases expos _ _ a0 with hx | hx <;> rcases expos _ _ a2 with hy | hy
  · simp [hx,hy] at c00
  · simp [hx,hy] at c01
  · simp [hx,hy] at c10
  · simp [hx,hy] at c11

theorem connected_verdicts :
    primary (close (joint false)) = some false ∧ primary (close (joint true)) = some true := by
  have left : ∃ b, primary (close (joint false)) = some b := available (by decide +kernel)
  have right : ∃ b, primary (close (joint true)) = some b := available (by decide +kernel)
  exact ⟨available_no left unsat_joint,available_yes right sat_joint⟩

theorem board_verdicts :
    solveBoard twoSites = some true ∧
      solveBoard (joint false) = some false ∧ solveBoard (joint true) = some true := by
  have report {qs : ChoicesList} {b : Bool} (after : primary (close qs) = some b) : solveBoard qs = some b := by
    cases old : Selectors.primary (close qs) with
    | none => simp [solveBoard,solveState,old,after]
    | some v =>
      have eq : v = b := Bool.eq_iff_iff.mpr ((Selectors.primary_exact old).trans (primary_exact after).symm)
      simp [solveBoard,solveState,old,eq]
  exact ⟨report independent_sites.2.2.2,report connected_verdicts.1,report connected_verdicts.2⟩

private def thirdPort : ChoicesList := cross [1] [3] false :: joint true

theorem third_port_outside :
    counts (localize (close thirdPort)) = [3,3] := by
  decide +kernel

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves Selectors.Controls.cyclic_entry_regression.1,
    attempt_preserves Selectors.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Controls
