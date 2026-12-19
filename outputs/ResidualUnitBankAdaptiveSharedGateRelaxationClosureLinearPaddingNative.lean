import ResidualUnitBankAdaptiveSharedGateRelaxationClosureLinearPaddingBank
import ResidualHornPairLinearFixtures

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.LinearBarrier.Padding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseLinearPadding (home localName)

set_option maxHeartbeats 650000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat

private theorem home_poly : ComputableInPolyTime home N N :=
  binary_mul' (const 16) id'

private theorem gadget_row_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => p.2.relabel (localName p.1)) (encPair N R) R := by
  let root := (fst (encPair N R) L).fst'
  let lit := snd (encPair N R) L
  have coded : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat => localName p.1.1 p.2.1)
      (encPair (encPair N R) L) N := binary_add' (home_poly.comp root) lit.fst'
  exact mapWithInput (f := fun (p : Nat × Clause Nat) (l : Literal Nat) => (localName p.1 l.1,l.2))
    (snd N R) (coded.prod lit.snd')

private theorem gadget_poly : ComputableInPolyTime gadget N C := by
  exact mapWithInput (f := fun (v : Nat) (r : Clause Nat) => r.relabel (localName v))
    (const (encIn := N) (encOut := C) table) gadget_row_poly

theorem pad_poly : ComputableInPolyTime pad C C := by
  have newLit : ComputableInPolyTime (fun l : Literal Nat => (home l.1,l.2)) L L :=
    (home_poly.comp (fst N encBool)).prod (snd N encBool)
  have main := map (map newLit)
  have blocks := flatMapWithInput (f := fun (_ : CNF Nat) v => gadget v)
    (CNF.computableInPolyTime_distinctVars N) (gadget_poly.comp (snd C N))
  exact listAppend' main blocks

theorem pad_row_count (f : CNF Nat) : (pad f).length = f.length + 35 * f.distinctVars.length := by
  have each (v : Nat) : (gadget v).length = 35 := by simp [gadget,CNF.relabel,table]
  simp [pad,CNF.relabel,List.length_flatMap,each,List.map_const',List.sum_replicate,Nat.mul_comm]

abbrev Fixed := {f : CNF Nat // (∀ c ∈ f,c.length ≤ 3) ∧ RelaxationClosure.step f = f}

def encFixed : Fixed ↪ List Bool := (Function.Embedding.subtype _).trans C
def fixedSAT : Set Fixed := {p | p.1.Satisfiable}

def toFixed (f : DenseLinearPadding.Fixed) : Fixed :=
  ⟨pad f.1,fun c hc => ((pad_linear f.2.1).1 c hc).1.le,pad_fixed f.2.1⟩

theorem toFixed_poly : ComputableInPolyTime toFixed DenseLinearPadding.encFixed encFixed := by
  have read : ComputableInPolyTime (fun p : DenseLinearPadding.Fixed => p.1) DenseLinearPadding.encFixed C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  exact (pad_poly.comp read).of_enc_eq (g := toFixed) (fun _ => rfl)

theorem reduction : PolyTimeReducible DenseLinearPadding.encFixed encFixed DenseLinearPadding.fixedSAT fixedSAT :=
  ⟨toFixed,toFixed_poly,fun f => (pad_sat f.1).symm⟩

theorem fixed_complete : NPComplete encFixed fixedSAT := by
  have project : ComputableInPolyTime (fun p : Fixed => p.1) encFixed C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encFixed C fixedSAT ThreeSAT := by
    refine ⟨Subtype.val,project,?_⟩
    intro p
    change p.1.Satisfiable ↔ (∀ c ∈ p.1,c.length ≤ 3) ∧ p.1.Satisfiable
    exact (and_iff_right p.2.1).symm
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,DenseLinearPadding.fixed_hard.trans reduction⟩

theorem fixed_residual (p : Fixed) : RelaxationClosure.pick p.1 = none :=
  (RelaxationClosure.step_fixed_iff p.2.1).mp p.2.2

theorem preparation_unchanged (p : Fixed) : RelaxationClosure.prepare p.1 = p.1 :=
  Function.iterate_fixed p.2.2 _

theorem negative_control : ¬ (pad HornPair.exampleUnsat).Satisfiable ∧
    (snapshot (pad HornPair.exampleUnsat)).1 = [] ∧ RelaxationClosure.pick (pad HornPair.exampleUnsat) = none :=
  ⟨fun sat => HornPair.example_unsat ((pad_sat _).mp sat),closed_empty (pad_linear HornPair.example_linear),
    pick_none (pad_linear HornPair.example_linear) (pad_obstruction HornPair.example_linear)⟩

private def oneRow : CNF Nat := [[(0,true),(1,true),(2,true)]]
private theorem oneRow_linear : HornPair.LinearThree oneRow := by
  constructor
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    decide +kernel
  · intro r hr q hq different
    exact (different ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hq).symm)).elim

theorem positive_control : (pad oneRow).Satisfiable ∧ (snapshot (pad oneRow)).1 = [] ∧
    RelaxationClosure.pick (pad oneRow) = none :=
  ⟨(pad_sat _).mpr ⟨fun _ => true,rfl⟩,closed_empty (pad_linear oneRow_linear),
    pick_none (pad_linear oneRow_linear) (pad_obstruction oneRow_linear)⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.LinearBarrier.Padding
