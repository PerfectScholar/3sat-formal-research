import ResidualTransversalClassRelaxation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

namespace CanonicalResidual.ConflictTransversal.ClassRelaxation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encSite := encPair encVertex BatchBinary.encLit
private abbrev encSites := encList encSite
private abbrev encColor := encSum encNat encVertex
private abbrev encEntry := encPair encVertex encColor
abbrev encInput : Input ↪ List Bool := encPair (encInstance encVertex) (encList encEntry)

private theorem entry_poly : ComputableInPolyTime
    (fun p : List Site × Site => (p.2.1,color p.1 p.2)) (encPair encSites encSite) encEntry := by
  let ctx := encPair encSites encSite
  let a := (fst ctx encSite).snd'
  let b := snd ctx encSite
  have test := bool_and' (beq a.snd'.fst' b.snd'.fst') (bool_not.comp (beq a.snd'.snd' b.snd'.snd'))
  have mixed := anyWithInput (test := fun (p : List Site × Site) t => opposite p.2 t)
    (fst encSites encSite) test
  let s := snd encSites encSite
  have name := (sumInl encNat encVertex).comp s.snd'.fst'
  have single := (sumInr encNat encVertex).comp s.fst'
  exact s.fst'.prod (mixed.ite name single)

theorem labeled_poly : ComputableInPolyTime labeled encCNF encInput := by
  have labels := mapWithInput (f := fun (ss : List Site) s => (s.1,color ss s)) id' entry_poly
  exact encode_poly.prod (labels.comp computableInPolyTime_sites)

theorem reduce_poly : ComputableInPolyTime reduce encCNF encInput :=
  labeled_poly.comp checkedSource_poly

def fromThreeSAT (f : CNF Nat) : Input := reduce (toThreeSATThree f)

theorem fromThreeSAT_poly : ComputableInPolyTime fromThreeSAT encCNF encInput :=
  reduce_poly.comp computableInPolyTime_toThreeSATThree

theorem fromThreeSAT_shape (f : CNF Nat) : Shape (fromThreeSAT f) := reduce_shape _

theorem fromThreeSAT_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ HasTransversal (fromThreeSAT f).1 :=
  (mem_ThreeSATThree_toThreeSATThree_iff f).symm.trans (reduce_exact _)

def Decision : Set Input := {q | Shape q ∧ HasTransversal q.1}

/-- The reduction lands inside the shape promise on yes- and no-instances alike. -/
theorem decision_hard : NPHard encInput Decision := by
  apply ThreeSAT_npHard.trans
  refine ⟨fromThreeSAT,fromThreeSAT_poly,fun f => ?_⟩
  exact (fromThreeSAT_exact f).trans ⟨fun h => ⟨fromThreeSAT_shape f,h⟩,And.right⟩

/-- Even an algorithm whose correctness is restricted to the shape promise would suffice. -/
theorem P_eq_NP_of_shape_decider (solve : Input → Bool)
    (poly : ComputableInPolyTime solve encInput encBool)
    (exactOnShape : ∀ q, Shape q → (solve q = true ↔ HasTransversal q.1))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ fromThreeSAT,poly.comp fromThreeSAT_poly,fun f => ?_⟩
  exact (fromThreeSAT_exact f).trans (exactOnShape _ (fromThreeSAT_shape f)).symm

end CanonicalResidual.ConflictTransversal.ClassRelaxation
