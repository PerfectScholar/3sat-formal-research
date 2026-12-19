import ResidualColourNeighbourhoodBoundaryNAENeutralWiresReduction
import ResidualColourNeighbourhoodBoundaryNAEJointFixedNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev T := encPair N (encPair N N)

private theorem port_poly : ComputableInPolyTime port N N :=
  binary_add' (binary_mul' (const 2) id') (const 3)

private theorem copy_poly : ComputableInPolyTime copy N N :=
  binary_add' (binary_mul' (const 2) id') (const 4)

private theorem wire_poly : ComputableInPolyTime (fun p : Nat × Nat × Nat => wire p.1 p.2.1 p.2.2) T C := by
  let u := fst N (encPair N N)
  let pair := snd N (encPair N N)
  let row (s : Bool) : ComputableInPolyTime (fun p : Nat × Nat × Nat => [(p.1,true),(p.2.1,false),(p.2.2,s)]) T R :=
    cons' (u.prod (const true)) (cons' (pair.fst'.prod (const false)) (cons' (pair.snd'.prod (const s)) (const [])))
  exact cons' (row true) (cons' (row false) (const []))

private theorem links_poly : ComputableInPolyTime links N C :=
  listAppend' (wire_poly.comp ((const 0).prod ((const 1).prod port_poly)))
    (wire_poly.comp (port_poly.prod (copy_poly.prod (const 0))))

theorem wired_poly : ComputableInPolyTime wired C C :=
  listAppend' (const header) (listAppend' (CNF.computableInPolyTime_relabel port_poly)
    (flatMapWithInput (f := fun (_ : Formula) x => links x)
      (CNF.computableInPolyTime_distinctVars N) (links_poly.comp (snd C N))))

def ExactAutarky : Set Formula := {f | f.IsExactThreeDistinct ∧ HasAutarky f}

def toExactAutarky (f : Formula) : Formula := wired (JointFixed.toJointFixed f)

theorem to_exact_autarky_poly : ComputableInPolyTime toExactAutarky C C :=
  wired_poly.comp JointFixed.to_joint_fixed_poly

theorem to_exact_autarky_width (f : Formula) : (toExactAutarky f).IsExactThreeDistinct :=
  wired_shape (JointFixed.to_joint_fixed_promise f).1

theorem to_exact_autarky_exact (f : Formula) : HasAutarky (toExactAutarky f) ↔ f ∈ NAEEUThreeSAT :=
  (wired_autarky_iff (JointFixed.to_joint_fixed_promise f).1).trans (JointFixed.to_joint_fixed_exact f)

theorem exact_autarky_npHard : NPHard C ExactAutarky := by
  apply NAEEUThreeSAT_npComplete.2.trans
  refine ⟨toExactAutarky,to_exact_autarky_poly,fun f => ?_⟩
  change f ∈ NAEEUThreeSAT ↔ (toExactAutarky f).IsExactThreeDistinct ∧ HasAutarky (toExactAutarky f)
  rw [and_iff_right (to_exact_autarky_width f),to_exact_autarky_exact]

theorem P_eq_NP_if_autarky_decider (fallback : Formula → Bool)
    (time : ComputableInPolyTime fallback C B)
    (correct : ∀ f, f.IsExactThreeDistinct → (fallback f = true ↔ HasAutarky f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have decideSource : NAEEUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fallback ∘ toExactAutarky,time.comp to_exact_autarky_poly,fun f => ?_⟩
    exact ((correct _ (to_exact_autarky_width f)).trans (to_exact_autarky_exact f)).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P decideSource enc

#print axioms wired_poly
#print axioms to_exact_autarky_poly
#print axioms exact_autarky_npHard
#print axioms P_eq_NP_if_autarky_decider

end CanonicalResidual.NAE.LowOccurrence.NeutralWires
