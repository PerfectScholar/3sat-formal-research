import ResidualAffineCoverGroupedSaturationSolve
import ResidualAffineCoverGroupedNative

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (select select_sublist)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift_poly)

set_option maxRecDepth 14500
set_option maxHeartbeats 5300000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev S := encPair Q E
private abbrev Answer := encOption encBool

theorem offer_poly : ComputableInPolyTime offer Q (encOption E) :=
  (findWithInput (test := kills) candidates_poly kills_poly).comp prepare_poly

theorem ordinary_poly : ComputableInPolyTime ordinary Q encBool :=
  bool_or' (optionIsSome AffineCoverClosure.pick_poly) (optionIsSome AffineCoverPairClosure.pickPair_poly)

theorem spared_poly :
    ComputableInPolyTime (fun p : Query × Eqn => spared p.1 p.2) S D := by
  let ctx := fst S G
  let d := snd S G
  let source := listAppend' d ctx.fst'.fst'
  let implies := AffineWidthTwo.implies_poly.comp (source.prod ctx.snd')
  exact filterWithInput (test := fun (p : Query × Eqn) d => !AffineWidthTwo.implies (d ++ p.1.1,p.2))
    (fst Q E).snd' (bool_not.comp implies)

theorem commit_poly :
    ComputableInPolyTime (fun p : Query × Eqn => commit p.1 p.2) S Q := by
  let base := (fst Q E).fst'
  let newRow := AffineWidthTwo.negate_poly.comp (snd Q E)
  exact (listAppend' base (cons' newRow (const []))).prod spared_poly

theorem step_poly : ComputableInPolyTime step Q Q :=
  ordinary_poly.ite AffineCoverPairClosure.step_poly
    (optionElimWithInput (body := commit) offer_poly id' commit_poly)

private theorem chosen_bits {root q : Query} (subset : q.2 ⊆ root.2) {e : Eqn}
    (hit : offer q = some e) : (E e).length ≤ 2+2*(Q root).length := by
  have candidate : e ∈ candidates (prepare q) := List.mem_of_find?_eq_some hit
  obtain ⟨rows,used,listed⟩ := List.mem_flatMap.mp (List.mem_dedup.mp candidate)
  obtain ⟨d,src,_,_,rfl⟩ := prepare_mem.mp used
  have small (r : Eqn) (used : r ∈ (select q.1 d).take 2) : (E r).length ≤ (Q root).length := by
    have original : r ∈ d := List.mem_reverse.mp ((select_sublist ..).subset (List.mem_of_mem_take used))
    exact (length_le_encList_of_mem E original).trans
      ((length_le_encList_of_mem G (subset src)).trans (length_le_encPair_right G D root))
  have length : ((select q.1 d).take 2).length ≤ 2 := by simp
  exact (AffineCoverPairClosure.sums_budget _ _ small listed).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ length) _)

private theorem step_size {root q : Query} (subset : q.2 ⊆ root.2)
    (old : ∀ r ∈ q.1,(E r).length ≤ 2+2*(Q root).length) :
    (step q).1.length ≤ q.1.length+1 ∧ ∀ r ∈ (step q).1,(E r).length ≤ 2+2*(Q root).length := by
  cases ordinaryHere : ordinary q with
  | true => simpa [step,ordinaryHere] using AffineCoverPairClosure.step_budget subset old
  | false =>
    cases hit : offer q with
    | none =>
      rw [show step q = q by simp [step,ordinaryHere,hit]]
      exact ⟨Nat.le_succ _,old⟩
    | some e =>
      have size := chosen_bits subset hit
      rw [show step q = commit q e by simp [step,ordinaryHere,hit]]
      refine ⟨by simp [commit],?_⟩
      intro r used
      rcases List.mem_append.mp used with prior | added
      · exact old r prior
      · obtain rfl := List.mem_singleton.mp added
        simpa only [AffineCoverPairClosure.negation_preserves_bits] using size

private theorem size_invariant (q : Query) (n : Nat) :
    (step^[n] q).1.length ≤ q.1.length+n ∧ ∀ r ∈ (step^[n] q).1,(E r).length ≤ 2+2*(Q q).length := by
  induction n with
  | zero =>
    refine ⟨le_rfl,fun e he => ?_⟩
    change e ∈ q.1 at he
    have input : (E e).length ≤ (Q q).length :=
      (length_le_encList_of_mem E he).trans (length_le_encPair_left G D q)
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have next := step_size (rounds_geometry q n).2.subset ih.2
    exact ⟨next.1.trans (by omega),next.2⟩

private def capacity (m : Nat) : Nat := 2*(m*(2*(2+2*m)+1))+1+m

theorem rounds_bits (q : Query) (n : Nat) (hn : n ≤ q.2.length) :
    (Q (step^[n] q)).length ≤ capacity (Q q).length := by
  let st := step^[n] q
  have size := size_invariant q n
  have pending := (length_encList_sublist G (rounds_geometry q n).2).trans (length_le_encPair_right G D q)
  have whole : (Q q).length = 2*(G q.1).length+1+(D q.2).length := length_encPair q
  have count : st.1.length ≤ (Q q).length := by
    have base : q.1.length ≤ (G q.1).length := length_le_length_encList E q.1
    have raw : q.2.length ≤ (D q.2).length := length_le_length_encList G q.2
    have added : st.1.length ≤ q.1.length+n := size.1
    omega
  have board := (length_encList_le E st.1 size.2).trans (Nat.mul_le_mul_right _ count)
  change (Q st).length ≤ capacity (Q q).length
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 board) 1) pending

theorem close_poly : ComputableInPolyTime close Q Q := by
  let input : PolyBounded (fun q : Query => (Q q).length) (fun q => (Q q).length) := PolyBounded.self
  have perRow := (PolyBounded.const 2).add ((PolyBounded.const 2).mul input)
  have framed := ((PolyBounded.const 2).mul perRow).add (.const 1)
  have bound : PolyBounded (fun q : Query => (Q q).length) (fun q => capacity (Q q).length) :=
    (((PolyBounded.const 2).mul (input.mul framed)).add (.const 1)).add input
  exact iterate ((length_list G).comp (snd G D)) id' step_poly bound rounds_bits

theorem run_poly : ComputableInPolyTime run Q Answer := by
  let done := (listIsEmpty' G).comp (snd G D)
  let consistent := XORSAT.computableInPolyTime_solve.comp (fst G D)
  let finish := done.ite ((optionSome encBool).comp consistent) (const none)
  exact finish.comp close_poly

theorem runCNF_poly : ComputableInPolyTime runCNF encCNF Answer :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    (run_poly.comp (AffineCoverGuard.Restriction.ScopePair.Shared.compile_poly.comp shift_poly)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation

