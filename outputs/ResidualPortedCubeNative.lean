import ResidualPortedCubeThreshold
import ResidualDenseLinearPaddingNative
import ResidualUniformAutarkyRecoveryNative

namespace CanonicalResidual.PortedLinearPadding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat

private theorem home_poly (stride : Nat) : ComputableInPolyTime (home stride) N N :=
  binary_mul' (const stride) id'

private theorem row_poly (stride : Nat) :
    ComputableInPolyTime (fun p : Nat × Clause Nat => p.2.relabel (address stride p.1)) (encPair N R) R := by
  let root := (fst (encPair N R) L).fst'
  let lit := snd (encPair N R) L
  have label : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat => address stride p.1.1 p.2.1)
      (encPair (encPair N R) L) N := binary_add' ((home_poly stride).comp root) lit.fst'
  exact mapWithInput
    (f := fun (p : Nat × Clause Nat) (l : Literal Nat) => (address stride p.1 l.1,l.2))
    (snd N R) (label.prod lit.snd')

private theorem block_poly (stride : Nat) (t : CNF Nat) :
    ComputableInPolyTime (block stride t) N C :=
  mapWithInput (f := fun (v : Nat) (r : Clause Nat) => r.relabel (address stride v))
    (const (encIn := N) (encOut := C) t) (row_poly stride)

theorem pad_poly (stride : Nat) (t : CNF Nat) : ComputableInPolyTime (pad stride t) C C := by
  have main := CNF.computableInPolyTime_relabel (home_poly stride)
  have branches := flatMapWithInput (f := fun (_ : CNF Nat) v => block stride t v)
    (CNF.computableInPolyTime_distinctVars N) ((block_poly stride t).comp (snd C N))
  exact listAppend' main branches

end CanonicalResidual.PortedLinearPadding

namespace CanonicalResidual.PortedCube

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.SharedXORFactors.BinaryFeedback
open SemanticSupport

private abbrev C := encCNF

structure Stalled (f : CNF Nat) : Prop where
  linear : HornPair.LinearThree f
  dense : CNFPinHall.Dense f
  signs : UniformAutarky.MonochromaticOccurrences f
  neutral : ∀ k ≤ 25, NeutralFlood.prepare k f = f
  forced : ∀ k ≤ 25, ForcedFlood.prepare k f = f

abbrev Fixed := {f : CNF Nat // Stalled f}

def encFixed : Fixed ↪ List Bool := (Function.Embedding.subtype _).trans C
def fixedSAT : Set Fixed := {p | p.1.Satisfiable}

theorem fixed_operations (p : Fixed) :
    (∀ scope, CNFPinHall.trim (p.1,scope) = p.1) ∧ PureSweep.prepare p.1 = p.1 ∧
      Pairs.learned (Pairs.factorize p.1) = seed (Pairs.factorize p.1) ∧
      (∀ b, UniformAutarky.step p.1 b = p.1) ∧ UniformAutarky.prepare p.1 = p.1 ∧
      ∀ k ≤ 25, NeutralFlood.prepare k p.1 = p.1 ∧ ForcedFlood.prepare k p.1 = p.1 := by
  have both : PureSweep.BothSigns p.1 := fun v hv b => by
    obtain ⟨r,hr,hl,_⟩ := p.2.signs v hv b
    exact ⟨r,hr,hl⟩
  let simple : DenseLinearPadding.Fixed := ⟨p.1,p.2.linear,p.2.dense,both⟩
  obtain ⟨hall,pure,factorized⟩ := DenseLinearPadding.fixed_operations simple
  have uniform := UniformAutarky.fixed_of_monochromatic p.2.signs
  exact ⟨hall,pure,factorized,uniform,UniformAutarky.prepare_of_fixed (uniform true) (uniform false),
    fun k small => ⟨p.2.neutral k small,p.2.forced k small⟩⟩

theorem runPositive_eq_hall (p : Fixed) :
    UniformAutarky.runPositive p.1 = CNFPinHall.run p.1 := by
  have same := UniformAutarky.fixed_of_monochromatic p.2.signs true
  cases reply : CNFPinHall.run p.1 <;> simp [UniformAutarky.runPositive,same,reply]

theorem pad_stalled {f : CNF Nat} (linear : HornPair.LinearThree f) : Stalled (pad f) :=
  ⟨PortedLinearPadding.linear template linear,PortedLinearPadding.dense template f,
    PortedLinearPadding.signs template f,fun _ cap => neutral_fixed cap f,fun _ cap => forced_fixed cap f⟩

namespace Source

open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

def toFixed (g : Padding.Gadget) (f : CNF Nat) : Fixed :=
  ⟨pad (Encoding.reduce g f),pad_stalled (Encoding.reduce_shape g f).1.1⟩

theorem toFixed_poly (g : Padding.Gadget) : ComputableInPolyTime (toFixed g) C encFixed :=
  ((PortedLinearPadding.pad_poly 32 table).comp (Encoding.reduce_poly g)).of_enc_eq (fun _ => rfl)

theorem reduction (g : Padding.Gadget) : PolyTimeReducible C encFixed EUThreeSAT fixedSAT :=
  ⟨toFixed g,toFixed_poly g,fun f => ((sat _).trans (Encoding.reduce_exact g f)).symm⟩

end Source

theorem fixed_complete : NPComplete encFixed fixedSAT := by
  have project : ComputableInPolyTime (fun p : Fixed => p.1) encFixed C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encFixed C fixedSAT ThreeSAT :=
    ⟨Subtype.val,project,fun p => by
      change p.1.Satisfiable ↔ (∀ r ∈ p.1, r.length ≤ 3) ∧ p.1.Satisfiable
      exact (and_iff_right (fun r hr => (p.2.linear.1 r hr).1.le)).symm⟩
  obtain ⟨g⟩ :=
    PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding.gadget_exists
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,EUThreeSAT_npHard.trans (Source.reduction g)⟩

theorem P_eq_NP_of_fixed_solver (ask : Fixed → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ p, ask p = true ↔ p.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  fixed_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun p => (correct p).symm⟩) enc

end CanonicalResidual.PortedCube
