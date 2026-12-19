import ResidualAffineCoverLeafSolve
import ResidualAffinePhaseMaskSignedCoverNative
import ResidualSameScopeAffineProjectionFamilyNative

namespace CanonicalResidual.PhaseJoin.AffineCoverLeaf

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (implies_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SmallCoverage (mass scale)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 13500
set_option maxHeartbeats 7200000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev T := encPair G G
private abbrev R := encList T
private abbrev S := encPair Q R
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encPair T D
private abbrev O := encOption B

theorem strip_poly :
    ComputableInPolyTime (fun p : Denials × Equations => strip p.1 p.2) (encPair D G) D := by
  let p := fst (encPair D G) G
  let r := snd (encPair D G) G
  let check := bool_not.comp (beq r p.snd')
  exact filterWithInput (test := fun (p : Denials × Equations) d => d != p.2) (fst D G) check

theorem covers_poly :
    ComputableInPolyTime (fun p : ParentQuery × Equations => covers p.1 p.2) (encPair I G) B := by
  let q := fst (encPair I G) G
  let other := snd (encPair I G) G
  let base := q.fst'.fst'.fst'
  let child := q.fst'.fst'.snd'
  let src := listAppend' (listAppend' child other) base
  let check := implies_poly.comp (src.prod q.snd')
  exact allWithInput (test := fun (p : ParentQuery × Equations) other =>
    AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.implies
      ((p.1.1.2 ++ other) ++ p.1.1.1,p.2)) (fst I G).snd' check

theorem parent_poly : ComputableInPolyTime parent I (encOption G) :=
  findWithInput (test := covers) (cons' (const bottom) (snd T D)) covers_poly

theorem tryChild_poly :
    ComputableInPolyTime (fun p : Query × Equations => tryChild p.1 p.2) (encPair Q G) (encOption T) := by
  let ctx := fst Q G
  let child := snd Q G
  let survivors := strip_poly.comp (ctx.snd'.prod child)
  let anchor := parent_poly.comp ((ctx.fst'.prod child).prod survivors)
  exact optionMapWithInput (f := fun (p : Query × Equations) ans => (p.2,ans)) anchor
    ((fst (encPair Q G) G).snd'.prod (snd (encPair Q G) G))

theorem leaf_poly : ComputableInPolyTime leaf Q (encOption T) :=
  findSome_poly (offer := tryChild) (snd G D) tryChild_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  let st := fst S T
  let leaf_ := snd S T
  let base := st.fst'.fst'
  let old := st.fst'.snd'
  let rem := strip_poly.comp (old.prod leaf_.fst')
  let trail := cons' leaf_ st.snd'
  let update := (base.prod rem).prod trail
  exact optionElimWithInput (body := fun (st : State) (t : Transfer) => ((st.1.1,strip st.1.2 t.1),t :: st.2))
    (leaf_poly.comp (fst Q R)) id' update

private def stateBound (n : Nat) : Nat := 2*n+1 + n*(2*(3*n+(G bottom).length+1)+1)

theorem sweep_size (q : Query) (i : Nat) (count : i ≤ q.2.length) :
    (S (advance^[i] (initial q))).length ≤ stateBound (Q q).length := by
  let n := (Q q).length
  let st := (advance^[i]) (initial q)
  have inv := rounds_invariants q i
  have denialsSize : (D q.2).length ≤ n := length_le_encPair_right G D q
  have stSize : (Q st.1).length ≤ n := by
    have sub := length_encList_sublist G inv.2.1
    change (D st.1.2).length ≤ (D q.2).length at sub
    change (Q st.1).length ≤ (Q q).length
    have eq : st.1.1 = q.1 := inv.1
    simp only [Q,length_encPair,eq]
    exact Nat.add_le_add_left sub _
  have each (t : Transfer) (used : t ∈ st.2) : (T t).length ≤ 3*n+(G bottom).length+1 := by
    have spec := inv.2.2.2 t used
    have child := (length_le_encList_of_mem G spec.1).trans denialsSize
    have parent : (G t.2).length ≤ n+(G bottom).length := by
      rcases spec.2 with h | later
      · simp [h]
      · exact ((length_le_encList_of_mem G later).trans denialsSize).trans (Nat.le_add_right _ _)
    simp only [T,length_encPair]
    omega
  have len : st.2.length ≤ n := inv.2.2.1.trans (count.trans
    ((length_le_length_encList G q.2).trans denialsSize))
  have trail : (R st.2).length ≤ n*(2*(3*n+(G bottom).length+1)+1) :=
    (length_encList_le T st.2 each).trans (Nat.mul_le_mul_right _ len)
  change (S st).length ≤ stateBound n
  have expanded : (S st).length = 2 * (Q st.1).length + 1 + (R st.2).length := length_encPair st
  rw [expanded]
  have leading : 2 * (Q st.1).length + 1 ≤ 2*n+1 := by omega
  exact Nat.add_le_add leading trail

theorem sweep_poly : ComputableInPolyTime sweep Q S := by
  have bound : Cslib.PolynomiallyBounded stateBound := by unfold stateBound; fun_prop
  exact iterate ((length_list G).comp (snd G D)) (id'.prod (const [])) advance_poly
    (PolyBounded.of_polynomiallyBounded (fun q : Query => (Q q).length) bound)
    sweep_size

theorem budget_poly : ComputableInPolyTime budget Q U := by
  let original := snd G D
  let rows := (length_list encEqn).comp ((flatten encEqn).comp original)
  exact unary_add' (unary_mul' (const 2) rows) (const 2)

theorem mass_poly :
    ComputableInPolyTime (fun p : Nat × (Equations × Equations) => mass p.1 p.2) (encPair U T) N := by
  let rows := snd U T
  let live := XORSAT.computableInPolyTime_solve.comp (listAppend' rows.snd' rows.fst')
  let rank := (length_list encEqn).comp (AffineRelativeBasis.select_poly.comp rows)
  let weight := binary_pow' (const 2) (unary_sub' (fst U T) rank)
  exact live.ite weight (const 0)

theorem delta_poly :
    ComputableInPolyTime (fun p : (Nat × Equations) × Transfer => delta p.1.1 p.1.2 p.2)
      (encPair (encPair U G) T) N := by
  let packed := fst (encPair U G) T
  let edge := snd (encPair U G) T
  let original := mass_poly.comp (packed.fst'.prod (packed.snd'.prod edge.fst'))
  let overlap := mass_poly.comp (packed.fst'.prod (packed.snd'.prod (listAppend' edge.fst' edge.snd')))
  exact binary_sub' original overlap

theorem total_poly :
    ComputableInPolyTime (fun p : (Nat × Equations) × Trace => total p.1.1 p.1.2 p.2)
      (encPair (encPair U G) R) N := by
  let q := fst (encPair (encPair U G) R) T
  let w := snd (encPair (encPair U G) R) T
  exact binary_sum.comp (mapWithInput
    (f := fun (p : (Nat × Equations) × Trace) t => delta p.1.1 p.1.2 t)
    (snd (encPair U G) R) (delta_poly.comp (q.fst'.prod w)))

theorem run_poly : ComputableInPolyTime run Q O := by
  let base := fst G D
  let ready := XORSAT.computableInPolyTime_solve.comp base
  let state := sweep_poly
  let found := (listIsEmpty' G).comp state.fst'.snd'
  let covered := total_poly.comp ((budget_poly.prod base).prod state.snd')
  let capacity := binary_pow' (const 2) budget_poly
  exact ready.ite (found.ite ((optionSome B).comp (binary_lt' covered capacity)) (const none)) (const (some false))

theorem runCNF_poly : ComputableInPolyTime runCNF encCNF O := by
  let source := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_poly
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite (run_poly.comp ((const []).prod source)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverLeaf

