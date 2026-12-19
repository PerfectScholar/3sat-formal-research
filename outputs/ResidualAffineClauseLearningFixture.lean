import ResidualAffineHornLearned

namespace CanonicalResidual.PhaseJoin.AffineClauseLearning.Fixture

open Cslib.Logic.PL Cslib.Complexity
open Cofactor.AffineHorn (evaluateLearned evaluateCNFLearned evaluateCNFRecovered)

def parity : AffineRows.Equations := [⟨[0,1,2],false⟩]

def clauses : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,false)],[(2,false),(3,true)]]

def query : Query := (parity,clauses)

def ctx : Context := (query,pool query)

def learned (i : Nat) : AffineRows.Equations := active ctx (run ctx i).2

theorem pair_necessary :
    derives ((parity,[[(0,true),(1,true)]]),⟨[2],true⟩) = false ∧
    derives ((parity,[[(0,false),(1,false)]]),⟨[2],true⟩) = false ∧
    derives (query,⟨[2],true⟩) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem second_round_new : (learned 1).contains ⟨[3],true⟩ = false ∧
    (learned 2).contains ⟨[3],true⟩ = true := by decide +kernel

def source : Cofactor.HornBlock.Query :=
  (AffineCertificate.rows (0,1,2,false) ++ clauses ++ [[(3,false),(4,true)]],[0,1,2,3])

theorem prior_refuses : evaluateCNFRecovered (source,[4]) = none := by decide +kernel

set_option maxHeartbeats 4500000 in
theorem learned_projection (b : Bool) : evaluateCNFLearned (source,if b then [4] else []) = some b := by
  cases b <;> decide +kernel

private def bits := [false,true]

def onlyZero : CNF Nat := bits.flatMap fun x => bits.flatMap fun y =>
  (bits.filter fun z => x || y || z).map fun z => [(0,!x),(1,!y),(3,!z)]

def limit : Cofactor.AffineHorn.Query := ((parity,onlyZero),[0,1,2,3])

theorem limit_has_model : Cofactor.AffineHorn.original limit (fun _ => false) = true := by decide +kernel

def fourBits (p q r s : Bool) (v : Nat) : Bool :=
  if v = 0 then p else if v = 1 then q else if v = 2 then r else if v = 3 then s else false

theorem limit_only_zero (p q r s : Bool) :
    Cofactor.AffineHorn.original limit (fourBits p q r s) = !(((p || q) || r) || s) := by
  cases p <;> cases q <;> cases r <;> cases s <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem limit_only_old_consequences :
    (enrich (parity,onlyZero)).all (fun e => AffineWidthTwo.implies (parity,e)) = true := by decide +kernel

theorem limit_affine_unchanged : AffineWidthTwo.Equivalent parity (enrich (parity,onlyZero)) := by
  intro a
  constructor
  · intro model e he
    exact (AffineWidthTwo.implies_exact parity e).mp (List.all_eq_true.mp limit_only_old_consequences e he) a model
  · intro model e he
    exact model e (List.mem_append_left _ he)

theorem pair_closure_refuses : evaluateLearned (limit,[]) = none := by
  let q : Query := (parity,onlyZero)
  have shape : Cofactor.AffineHorn.conditionInput (limit,[]) = q := by rfl
  have before : AffineWidthTwo.replace parity = none := by decide +kernel
  have after : AffineWidthTwo.replace (enrich q) = none := by
    cases written : AffineWidthTwo.replace (enrich q) with
    | none => rfl
    | some rows =>
      have someRows := (AffineWidthTwo.replace_complete (enrich q)).mp (by simp [written])
      obtain ⟨out,small,same⟩ := someRows
      have old := (AffineWidthTwo.replace_complete parity).mpr
        ⟨out,small,fun a => (limit_affine_unchanged a).trans (same a)⟩
      simp [before] at old
  have model : parity.Holds (fun _ => false) := by
    intro e he
    have eq : e = ⟨[0,1,2],false⟩ := by simpa [parity] using he
    rw [eq]
    rfl
  have affineBefore : XORSAT.solve parity = true := (XORSAT.solve_eq_true_iff _).mpr ⟨_,model⟩
  have affineAfter : XORSAT.solve (enrich q) = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨_,(limit_affine_unchanged _).mp model⟩
  change Cofactor.AffineHorn.solveWithLearning (Cofactor.AffineHorn.conditionInput (limit,[])) = none
  rw [shape]
  change Cofactor.AffineHorn.solveWithLearning (parity,onlyZero) = none
  simp [Cofactor.AffineHorn.solveWithLearning,Cofactor.AffineHorn.solveResidual,
    Cofactor.AffineHorn.enrichResidual,affineBefore,affineAfter,before,after,q]

end CanonicalResidual.PhaseJoin.AffineClauseLearning.Fixture

#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.Fixture.second_round_new
#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.Fixture.learned_projection
#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.Fixture.pair_closure_refuses
#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.Fixture.limit_only_zero
#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.Fixture.limit_affine_unchanged
