import ResidualLinearPacketSyndromeWedgeCoverFour

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.CoverFour.Replay

open Cslib.Logic.PL
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes

set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

def partition : State :=
  ([⟨[1,3],true⟩,⟨[2,4],true⟩],[],[(0,1,2),(0,3,2),(0,1,4),(0,3,4)])

def repeated : State :=
  (partition.1,[],[(0,1,2),(0,3,2),(0,1,4),(0,1,2)])

theorem partition_vs_overlap :
    (step partition).2.2.length = 4 ∧ (step repeated).2.2.length = 4 ∧
      AffineSource.solve partition = none ∧ AffineSource.solve repeated = none ∧
      solve partition = some false ∧ solve repeated = some true := by
  decide +kernel

def five : State :=
  ([],[((1,4),true),((2,5),true),((3,6),true)],
    [(0,1,2),(0,1,3),(0,4,2),(0,4,3),(0,5,6)])

private theorem complement_edge (a : Potential) (u v : Nat) (opposite : edgeBit a (u,v) = true) :
    edgeBit a (0,v) = !edgeBit a (0,u) := by
  unfold edgeBit at *
  cases hp : a 0 <;> cases hu : a u <;> cases hv : a v <;> simp_all

private theorem five_boolean (x y z : Bool) :
    (x = true ∨ y = true) → (x = true ∨ z = true) →
    ((!x) = true ∨ y = true) → ((!x) = true ∨ z = true) →
    ((!y) = true ∨ (!z) = true) → False := by
  cases x <;> cases y <;> cases z <;> decide

theorem five_covers :
    ¬ ∃ a, Fulfills five a := by
  rintro ⟨a,base,all⟩
  have pins := (Contraction.pins_hold five.2.1 a).mp (by simpa [active,five] using base)
  have hx := complement_edge a 1 4 (pins ((1,4),true) (by simp [five]))
  have hy := complement_edge a 2 5 (pins ((2,5),true) (by simp [five]))
  have hz := complement_edge a 3 6 (pins ((3,6),true) (by simp [five]))
  have w₁ := all (0,1,2) (by simp [five])
  have w₂ := all (0,1,3) (by simp [five])
  have w₃ := all (0,4,2) (by simp [five])
  have w₄ := all (0,4,3) (by simp [five])
  have w₅ := all (0,5,6) (by simp [five])
  simp only [wedgeHolds,Prod.fst,Prod.snd,hx,hy,hz] at w₁ w₂ w₃ w₄ w₅
  exact five_boolean _ _ _ w₁ w₂ w₃ w₄ w₅

theorem five_has_no_four_partition :
    (step five).2.2.length = 5 ∧ solve five = none ∧
      ∀ i : Fin 5, overlaps (active five,five.2.2.eraseIdx i.val) = true := by
  decide +kernel

def raw : CNF Nat := [[(0,true),(4,true),(5,true)]]

#eval
  let closed := fastClose (fromPositive (SourceSeeds.intermediate raw))
  let request := (active closed,closed.2.2)
  let pairs := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  (closed.2.2.length,pairs.filter (fun ij => probeAt request ij.1 ij.2),solveCNF raw)

#guard solveCNF raw == some true

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.CoverFour.Replay
