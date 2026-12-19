import ResidualTwoAnchorCubeConnectivity
import ResidualPortedLinearOnePortThreshold

namespace CanonicalResidual.TwoAnchorCube

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport PortedLinearPadding.OnePort
open PhaseJoin.SharedXORFactors.BinaryFeedback

private abbrev C := encCNF

theorem padding_poly (g : Block) : ComputableInPolyTime (image g) C C :=
  PortedLinearPadding.pad_poly g.stride g.rows

theorem table_size (n : Nat) : (table n).length = 36 * n := by
  have each (i : Nat) : (copy i).length = 36 := by simpa [copy,CNF.relabel] using PortedCube.table_size
  simp [table,List.length_flatMap,each,List.map_const',Nat.mul_comm]

theorem image_size (n : Nat) (positive : 0 < n) (f : CNF Nat) :
    (image (block n positive) f).length = f.length + (36 * n) * f.numVars := by
  let g := block n positive
  have each (i : Nat) : (PortedLinearPadding.block g.stride g.rows i).length = 36 * n := by
    simpa [PortedLinearPadding.block,CNF.relabel,g,block] using table_size n
  have added : (f.distinctVars.flatMap (PortedLinearPadding.block g.stride g.rows)).length =
      (36 * n) * f.numVars := by
    simp [List.length_flatMap,each,List.map_const',CNF.length_distinctVars,Nat.mul_comm]
  change (image g f).length = _
  simp [image,PortedLinearPadding.pad,CNF.relabel,added]

theorem threshold_drop (n : Nat) (positive : 0 < n) (f : CNF Nat) :
    (NeutralFlood.prepare (n * 25 + 1) (image (block n positive) f)).length +
      (36 * n) * f.numVars ≤ (image (block n positive) f).length := by
  rw [← block_capacity n positive,restrict_source_at_capacity,image_size]
  have subset : (TwoTerminal.outsideRows
      (f.relabel (PortedLinearPadding.home (block n positive).stride))
      (NeutralFlood.removed (capacity (block n positive)) (image (block n positive) f))).Sublist
      (f.relabel (PortedLinearPadding.home (block n positive).stride)) := List.filter_sublist
  exact Nat.add_le_add_right (by simpa [CNF.relabel] using subset.length_le) _

structure Stalled (cap : Nat) (f : CNF Nat) : Prop where
  linear : HornPair.LinearThree f
  dense : CNFPinHall.Dense f
  signs : UniformAutarky.MonochromaticOccurrences f
  neutral : ∀ k ≤ cap, NeutralFlood.prepare k f = f
  forced : ∀ k ≤ cap, ForcedFlood.prepare k f = f

abbrev Fixed (cap : Nat) := {f : CNF Nat // Stalled cap f}

def encFixed (cap : Nat) : Fixed cap ↪ List Bool := (Function.Embedding.subtype _).trans C
def fixedSAT (cap : Nat) : Set (Fixed cap) := {p | p.1.Satisfiable}

theorem fixed_operations {cap : Nat} (p : Fixed cap) :
    (∀ scope, CNFPinHall.trim (p.1,scope) = p.1) ∧ PureSweep.prepare p.1 = p.1 ∧
      Pairs.learned (Pairs.factorize p.1) = seed (Pairs.factorize p.1) ∧
      (∀ b, UniformAutarky.step p.1 b = p.1) ∧ UniformAutarky.prepare p.1 = p.1 ∧
      ∀ k ≤ cap, NeutralFlood.prepare k p.1 = p.1 ∧ ForcedFlood.prepare k p.1 = p.1 := by
  have both : PureSweep.BothSigns p.1 := fun v hv b => by
    obtain ⟨r,hr,hl,_⟩ := p.2.signs v hv b
    exact ⟨r,hr,hl⟩
  let simple : DenseLinearPadding.Fixed := ⟨p.1,p.2.linear,p.2.dense,both⟩
  obtain ⟨hall,pure,factorized⟩ := DenseLinearPadding.fixed_operations simple
  have uniform := UniformAutarky.fixed_of_monochromatic p.2.signs
  exact ⟨hall,pure,factorized,uniform,UniformAutarky.prepare_of_fixed (uniform true) (uniform false),
    fun k small => ⟨p.2.neutral k small,p.2.forced k small⟩⟩

theorem image_stalled (g : Block) {cap : Nat} (small : cap < capacity g) {f : CNF Nat}
    (linear : HornPair.LinearThree f) : Stalled cap (image g f) :=
  ⟨PortedLinearPadding.linear g.shape linear,PortedLinearPadding.dense g.shape f,
    PortedLinearPadding.signs g.shape f,fun _ below => neutral_fixed g (below.trans_lt small) f,
    fun _ below => forced_fixed g (below.trans_lt small) f⟩

def forCap (cap : Nat) : Block := block (cap+1) (Nat.zero_lt_succ _)

theorem forCap_larger (cap : Nat) : cap < capacity (forCap cap) := by
  unfold forCap
  rw [block_capacity]
  omega

namespace Source

open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

def toFixed (cap : Nat) (g : Padding.Gadget) (f : CNF Nat) : Fixed cap :=
  ⟨image (forCap cap) (Encoding.reduce g f),
    image_stalled _ (forCap_larger cap) (Encoding.reduce_shape g f).1.1⟩

theorem toFixed_poly (cap : Nat) (g : Padding.Gadget) :
    ComputableInPolyTime (toFixed cap g) C (encFixed cap) :=
  ((padding_poly (forCap cap)).comp (Encoding.reduce_poly g)).of_enc_eq (fun _ => rfl)

theorem reduction (cap : Nat) (g : Padding.Gadget) :
    PolyTimeReducible C (encFixed cap) EUThreeSAT (fixedSAT cap) :=
  ⟨toFixed cap g,toFixed_poly cap g,fun f => ((sat (forCap cap) _).trans (Encoding.reduce_exact g f)).symm⟩

end Source

theorem fixed_complete (cap : Nat) : NPComplete (encFixed cap) (fixedSAT cap) := by
  have project : ComputableInPolyTime (fun p : Fixed cap => p.1) (encFixed cap) C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible (encFixed cap) C (fixedSAT cap) ThreeSAT :=
    ⟨Subtype.val,project,fun p => by
      change p.1.Satisfiable ↔ (∀ r ∈ p.1, r.length ≤ 3) ∧ p.1.Satisfiable
      exact (and_iff_right (fun r hr => (p.2.linear.1 r hr).1.le)).symm⟩
  obtain ⟨g⟩ :=
    PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding.gadget_exists
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,EUThreeSAT_npHard.trans (Source.reduction cap g)⟩

theorem P_eq_NP_of_fixed_solver (cap : Nat) (ask : Fixed cap → Bool)
    (native : ComputableInPolyTime ask (encFixed cap) encBool)
    (correct : ∀ p, ask p = true ↔ p.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  (fixed_complete cap).P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun p => (correct p).symm⟩) enc

end CanonicalResidual.TwoAnchorCube
