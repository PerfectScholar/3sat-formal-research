import ResidualAffinePhaseMaskMinimumClause
import ResidualAffinePhaseMaskImplicationControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.MinimumClause.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000

def source : Row := [(1,true),(2,true),(3,true)]

def independent : Query := ([],[source])

def linked (sign : Bool) : Query := ([⟨[1,2,4],sign⟩,⟨[4],false⟩],[source])

theorem independent_keeps : (normalize independent).2 = [source] := by decide +kernel

theorem linked_shortens : (normalize (linked false)).2 = [[(1,true),(3,true)]] := by decide +kernel

theorem complemented_link_drops : (normalize (linked true)).2 = [] := by decide +kernel

theorem independent_no_binary {alt : Row} (same : ∀ a : Assignment, alt.eval a = source.eval a) :
    3 ≤ alt.length := by
  have used : source ∈ independent.2 := by simp [independent]
  have hit : trim (SharedAffineDenialReplay.build (SeedBinary.extend independent),source) = some source := by
    decide +kernel
  exact trim_minimum (fun _ => SeedBinary.ordinary_named used) hit (fun a _ => same a)

theorem linked_needs_two {alt : Row} (same : ∀ a : Assignment, (linked false).1.Holds a →
    alt.eval a = source.eval a) : 2 ≤ alt.length := by
  have used : source ∈ (linked false).2 := by simp [linked]
  have hit : trim (SharedAffineDenialReplay.build (SeedBinary.extend (linked false)),source) =
      some [(1,true),(3,true)] := by decide +kernel
  exact trim_minimum (fun _ => SeedBinary.ordinary_named used) hit
    (fun a ha => same a ((SeedBinary.extend_holds (linked false) a).mp ha))

def padding (f : CNF Nat) : CNF Nat := f.map fun r => r ++ [(30,true)]

def padded (b : Bool) : Query :=
  (⟨[30],false⟩ :: ImplicationAbsorption.Controls.base, padding (ImplicationAbsorption.Controls.body b))

def narrow (b : Bool) : Query := ((padded b).1, ImplicationAbsorption.Controls.body b)

theorem padded_normalizes (b : Bool) : normalize (padded b) = narrow b := by cases b <;> decide +kernel

theorem padded_prior_declines (b : Bool) : ImplicationAbsorption.solve (padded b) = none := by
  cases b <;> decide +kernel

theorem padded_decided : solve (padded true) = some false ∧ solve (padded false) = some true := by
  have negative : ImplicationAbsorption.solve (narrow true) = some false := by decide +kernel
  have positive : ImplicationAbsorption.solve (narrow false) = some true := by decide +kernel
  simp [solve,padded_normalizes,negative,positive]

def rawBody (b : Bool) : CNF Nat := (ImplicationAbsorption.Controls.body b).take 9

def raw (b : Bool) : CNF Nat :=
  AffineCertificate.rows (1,2,3,false) ++
  AffineCertificate.rows (30,31,32,false) ++
  AffineCertificate.rows (31,33,34,false) ++
  AffineCertificate.rows (32,33,34,false) ++ padding (rawBody b)

theorem raw_is_ternary (b : Bool) : ∀ r ∈ raw b, r.length = 3 := by
  have fits : (raw b).all (fun c => decide (c.length = 3)) = true := by cases b <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp fits r hr)

theorem raw_board_forces_pad (b : Bool) : AffineWidthTwo.implies ((ofCNF (raw b)).1,⟨[30],false⟩) = true := by
  cases b <;> decide +kernel

theorem raw_normalizes (b : Bool) : (normalize (ofCNF (raw b))).2 = rawBody b := by
  cases b <;> decide +kernel

theorem raw_prior_declines (b : Bool) : ImplicationAbsorption.solve (ofCNF (raw b)) = none := by
  cases b <;> decide +kernel

theorem raw_decided : solveCNF (raw true) = some false ∧ solveCNF (raw false) = some true := by
  have normalized (b : Bool) : normalize (ofCNF (raw b)) =
      ((ofCNF (raw b)).1, rawBody b) := by
    exact Prod.ext rfl (raw_normalizes b)
  have negative : ImplicationAbsorption.solve ((ofCNF (raw true)).1,rawBody true) =
      some false := by decide +kernel
  have positive : ImplicationAbsorption.solve ((ofCNF (raw false)).1,rawBody false) =
      some true := by decide +kernel
  simp [solveCNF,solve,normalized,negative,positive]

theorem raw_answers : ¬ (raw true).Satisfiable ∧ (raw false).Satisfiable :=
  ⟨fun sat => Bool.false_ne_true ((solveCNF_exact raw_decided.1).mpr sat),
    (solveCNF_exact raw_decided.2).mp rfl⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.MinimumClause.Controls
