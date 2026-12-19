import ResidualAffineBoundarySyndromeChartNormalize

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)

local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1350000

def family (ps : List State) : Equations := ps.flatMap directions

theorem family_extends {ps : List State} {d : Assignment} (old : (Prune.family ps).Holds d) :
    (family ps).Holds d := by
  intro e he
  obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp he
  have localOld : (Prune.directions p).Holds d := fun r hr => old r (List.mem_flatMap.mpr ⟨p,hp,hr⟩)
  exact directions_extend localOld e ht

theorem family_zero (ps : List State) : (family ps).Holds (fun _ => false) :=
  family_extends (Prune.family_zero ps)

theorem family_preserve {ps : List State} {a d : Assignment} (fit : JointFit ps a)
    (period : (family ps).Holds d) : JointFit ps (translate a d) := by
  intro p hp
  exact directions_preserve (fit p hp) fun e he => period e (List.mem_flatMap.mpr ⟨p,hp,he⟩)

def reduce (p : Plan) : Plan := reduceWith p (family p.2)

theorem reduce_exact (p : Plan) : Fits (reduce p) ↔ Fits p :=
  reduceWith_exact p (family p.2) (family_zero _) family_preserve

theorem reduce_width_le_prior {p : Plan} (live : XORSAT.Satisfiable (p.1 ++ mergeBoards p.2)) :
    (reduce p).1.length ≤ (Prune.reduce p).1.length :=
  reduceWith_width_mono live (Prune.family_zero p.2) fun _ => family_extends

theorem reduce_support {p : Plan} (within : Support.Local (scope (p.2.map Prod.snd)) p.1) :
    Support.Local (scope ((reduce p).2.map Prod.snd)) (reduce p).1 := by
  intro e he v hv
  have sub := AffineRelativeBasis.select_sublist (mergeBoards p.2) (relax p.1 (family p.2))
  exact relax_support within e (List.mem_reverse.mp (sub.subset he)) hv

attribute [local irreducible] makePlan trim Reach relax family AffineRelativeBasis.select in
theorem reduced_reach (q : State) :
    let r := reduce (makePlan (trim q))
    Reach r.1 (Local r.1) r.2 (target r.1) ↔ Satisfiable q := by
  let p : Plan := makePlan (trim q)
  change Reach (reduce p).1 (Local (reduce p).1) (reduce p).2 (target (reduce p).1) ↔ Satisfiable q
  have h : StateScope p.2 ∧ Apart (p.2.map Prod.snd) ∧ Support.Local (scope (p.2.map Prod.snd)) p.1 :=
    prepare_shape q
  have within : Support.Local (scope ((reduce p).2.map Prod.snd)) (reduce p).1 :=
    reduce_support (p := p) h.2.2
  exact (reach_fits (p := reduce p) h.1 h.2.1 within).trans
    ((reduce_exact p).trans (prepare_fits q))

def tryPlan (cap : Nat) (p : Plan) : Option Bool :=
  let r := reduce p
  if r.1.length < p.1.length then inspect cap r else none

def tryDirect (cap : Nat) (q : State) : Option Bool := tryPlan cap (makePlan (trim q))

attribute [local irreducible] makePlan trim inspect Reach reduce in
theorem tryDirect_exact {cap : Nat} {q : State} {b : Bool} (ok : tryDirect cap q = some b) :
    b = true ↔ Satisfiable q := by
  simp only [tryDirect,tryPlan] at ok
  split at ok
  · exact (inspect_exact (p := reduce (makePlan (trim q))) ok).trans (reduced_reach q)
  · contradiction

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize
