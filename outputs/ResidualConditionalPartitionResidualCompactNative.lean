import ResidualConditionalPartitionResidualWidths
import BinaryCoreBarrier

namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)

set_option maxRecDepth 9000
set_option maxHeartbeats 2500000

def tidyPair (p : Residual) : Residual := (tidy p.1,tidy p.2)

theorem tidyPair_sat (p : Residual) : Satisfiable (tidyPair p) ↔ Satisfiable p :=
  or_congr (tidy_sat p.1) (tidy_sat p.2)

def compactAt (p : Query × Nat) : Option Residual := (partialProjectAt p).map tidyPair

theorem compactAt_exact {p : Query × Nat} {out : Residual} (hit : compactAt p = some out) :
    Satisfiable out ↔ ∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1 a := by
  obtain ⟨out,base,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (tidyPair_sat out).trans (partialProjectAt_exact base)

def compactSolveAt (p : Query × Nat) : Option Bool := (compactAt p).bind decideResidual

theorem compactSolveAt_exact {p : Query × Nat} {b : Bool} (hit : compactSolveAt p = some b) :
    b = true ↔ ∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1 a := by
  obtain ⟨out,compiled,solved⟩ := Option.bind_eq_some_iff.mp hit
  exact (decideResidual_exact solved).trans (compactAt_exact compiled)

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Lit := encPair N B
private abbrev C := encCNF
private abbrev R := encPair C C
private abbrev P := encPair encQuery N

theorem tidy_poly : ComputableInPolyTime tidy C C :=
  map (CanonicalResidual.AutarkyProfile.dedup_poly Lit)

private theorem tidyPair_poly : ComputableInPolyTime tidyPair R R :=
  (tidy_poly.comp (fst C C)).prod (tidy_poly.comp (snd C C))

theorem compactAt_poly : ComputableInPolyTime compactAt P (encOption R) :=
  optionMapWithInput (f := fun (_ : Query × Nat) p => tidyPair p)
    partialProjectAt_poly (tidyPair_poly.comp (snd P R))

theorem compactSolveAt_poly : ComputableInPolyTime compactSolveAt P (encOption B) := by
  let run := optionElimWithInput (body := fun (_ : Query × Nat) p => decideResidual p)
    compactAt_poly (const none) (decideResidual_poly.comp (snd P R))
  exact run.of_enc_eq (fun p => by cases h : compactAt p <;> simp [compactSolveAt,h])

def repeatedBlockRaw : Query :=
  ([],deficientRaw.2 ++ [[(3,true),(4,true),(5,true)]])

def threeBlockRaw : Query :=
  ([],deficientRaw.2 ++ [[(5,true),(6,true),(7,true)]])

set_option maxHeartbeats 23000000 in
theorem repeated_block_now_decides :
    partialSolveAt (repeatedBlockRaw,0) = none ∧ compactSolveAt (repeatedBlockRaw,0) = some true := by
  decide +kernel

set_option maxHeartbeats 23000000 in
theorem three_blocks_still_ternary :
    compactAt (threeBlockRaw,0) = some ([[(5,true),(6,true),(7,true)]],[[(5,true),(6,true),(7,true)]]) ∧
      compactSolveAt (threeBlockRaw,0) = none := by
  decide +kernel

theorem three_block_no_binary_projection (g : CNF Nat) (small : ∀ r ∈ g,r.length ≤ 2) :
    ¬ ∀ a : Assignment, GuardedCoreProjection.Projects g [5,6,7] a ↔
      CNF.eval a [[(5,true),(6,true),(7,true)]] = true := by
  intro exactModels
  let core : CNF Nat := [[(5,true),(6,true),(7,true)]]
  let only (x : Nat) : Assignment := fun v => v == x
  have good5 : core.eval (only 5) = true := by decide +kernel
  have good6 : core.eval (only 6) = true := by decide +kernel
  have good7 : core.eval (only 7) = true := by decide +kernel
  have major := BinaryCoreSummary.projected_majority g [5,6,7] small
    (only 5) (only 6) (only 7) ((exactModels _).mpr good5)
    ((exactModels _).mpr good6) ((exactModels _).mpr good7)
  have accepts : core.eval (fun v => BoundaryStates.majority (only 5 v) (only 6 v) (only 7 v)) = true :=
    (exactModels _).mp major
  have rejects : core.eval (fun v => BoundaryStates.majority (only 5 v) (only 6 v) (only 7 v)) = false := by
    decide +kernel
  exact Bool.false_ne_true (rejects.symm.trans accepts)

end CanonicalResidual.ConditionalPartitionParity.Transversal
