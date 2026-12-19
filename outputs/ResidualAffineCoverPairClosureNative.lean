import ResidualAffineCoverPairClosure
import ResidualAffineCoverGuardUnionProbeNative
import ResidualAffineCoverClosureNative

namespace CanonicalResidual.PhaseJoin.AffineCoverPairClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encNames encSystem)
open AffineCoverLeaf (Query Denials strip)
open AffineCoverGuard.Restriction (findUnion findUnion_poly candidateRows)
open AffineRelativeBasis (select select_sublist)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank (xorRow sums)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 14500
set_option maxHeartbeats 5100000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev R := encPair G E
private abbrev P := encPair G R
private abbrev L := encPair Q G

theorem offerRight_poly :
    ComputableInPolyTime (fun p : (Query × Equations) × Equations => offerRight p.1.1 p.1.2 p.2)
      (encPair L G) (encOption R) := by
  let ctx := fst L G
  let right := snd L G
  let found := findUnion_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod right))
  exact optionMapWithInput (f := fun (p : (Query × Equations) × Equations) e => (p.2,e)) found
    ((fst (encPair L G) E).snd'.prod (snd (encPair L G) E))

theorem offerLeft_poly :
    ComputableInPolyTime (fun p : Query × Equations => offerLeft p.1 p.2) L (encOption P) := by
  let pending := (fst Q G).snd'
  let right := findSome_poly (offer := fun (p : Query × Equations) d => offerRight p.1 p.2 d)
    pending offerRight_poly
  exact optionMapWithInput (f := fun (p : Query × Equations) r => (p.2,r)) right
    ((fst L R).snd'.prod (snd L R))

theorem pickPair_poly : ComputableInPolyTime pickPair Q (encOption P) :=
  findSome_poly (offer := offerLeft) (snd G D) offerLeft_poly

theorem step_poly : ComputableInPolyTime step Q Q := by
  let original := fst Q P
  let move := snd Q P
  let newBoard := listAppend' original.fst'
    (cons' (AffineWidthTwo.negate_poly.comp move.snd'.snd') (const []))
  let leftRemoved := AffineCoverLeaf.strip_poly.comp (original.snd'.prod move.fst')
  let bothRemoved := AffineCoverLeaf.strip_poly.comp (leftRemoved.prod move.snd'.fst')
  let pairStep := optionElimWithInput (body := applyPair) pickPair_poly id' (newBoard.prod bothRemoved)
  exact (optionIsSome AffineCoverClosure.pick_poly).ite AffineCoverClosure.advance_poly pairStep

private theorem row_bits (e : Eqn) : (E e).length = 2 * (encNames e.vars).length + 2 := by
  change (encPair encNames encBool (e.vars,e.rhs)).length = _
  rw [length_encPair]
  cases e.rhs <;> rfl

private theorem negate_bits (e : Eqn) : (E (AffineWidthTwo.negate e)).length = (E e).length := by
  simp only [row_bits,AffineWidthTwo.negate]

private theorem xor_bits (e r : Eqn) : (E (xorRow e r)).length ≤ (E e).length + (E r).length := by
  simp only [row_bits,xorRow,encNames,encList_append,List.length_append]
  omega

private theorem sums_bits (rows : Equations) (cap : Nat) (small : ∀ e ∈ rows,(E e).length ≤ cap)
    {e : Eqn} (used : e ∈ sums rows) : (E e).length ≤ 2 + rows.length * cap := by
  induction rows generalizing e with
  | nil =>
    obtain rfl := List.mem_singleton.mp used
    change (2 : Nat) ≤ 2 + 0*cap
    omega
  | cons r rest ih =>
    have below : ∀ e ∈ rest,(E e).length ≤ cap := fun e h => small e (List.mem_cons_of_mem _ h)
    have headBits := small r List.mem_cons_self
    rw [sums,List.mem_append] at used
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    rcases used with old | combined
    · have row := ih below old
      omega
    · obtain ⟨x,old,rfl⟩ := List.mem_map.mp combined
      have tailBits := ih below old
      have together := xor_bits r x
      omega

private theorem source_bits {root : Query} {d : Equations} {e : Eqn}
    (hd : d ∈ root.2) (he : e ∈ d) : (E e).length ≤ (Q root).length :=
  (length_le_encList_of_mem E he).trans
    ((length_le_encList_of_mem G hd).trans (length_le_encPair_right G D root))

private theorem found_bits {root q : Query} (pending : q.2 ⊆ root.2) {p : PairMove}
    (hit : pickPair q = some p) : (E p.2.2).length ≤ 2 + 2 * (Q root).length := by
  obtain ⟨hc,_,found⟩ := pickPair_spec hit
  have listed : p.2.2 ∈ candidateRows (q.1,(p.1,p.2.1)) := by
    unfold findUnion at found
    split at found
    · exact List.mem_of_find?_eq_some found
    · contradiction
  change p.2.2 ∈ sums ((select q.1 p.1).take 2) at listed
  have small (e : Eqn) (used : e ∈ (select q.1 p.1).take 2) : (E e).length ≤ (Q root).length :=
    source_bits (pending hc) (List.mem_reverse.mp ((select_sublist ..).subset (List.mem_of_mem_take used)))
  have bound := sums_bits _ _ small listed
  have rows : ((select q.1 p.1).take 2).length ≤ 2 := by simp
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rows) _)

private theorem step_size {root q : Query} (pending : q.2 ⊆ root.2)
    (old : ∀ e ∈ q.1,(E e).length ≤ 2+2*(Q root).length) :
    (step q).1.length ≤ q.1.length+1 ∧ ∀ e ∈ (step q).1,(E e).length ≤ 2+2*(Q root).length := by
  cases first : AffineCoverClosure.pick q with
  | some p =>
    obtain ⟨src,found⟩ := AffineCoverClosure.pick_spec first
    have size := AffineCoverClosure.inspect_size found
    simp only [step,first,Option.isSome_some,ite_true,AffineCoverClosure.advance,Option.elim_some,List.length_append]
    refine ⟨by omega,?_⟩
    intro r used
    rcases List.mem_append.mp used with earlier | later
    · exact old r earlier
    · rcases size.2 r later with base | neg
      · have eq : r = (⟨[],true⟩ : Eqn) := by simpa [AffineCoverLeaf.bottom] using base
        subst r
        have bits : (E (⟨[],true⟩ : Eqn)).length = 2 := rfl
        omega
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp neg
        rw [negate_bits]
        have bits := source_bits (pending src) hs
        omega
  | none =>
    cases second : pickPair q with
    | none =>
      rw [show step q = q by simp [step,first,second]]
      exact ⟨Nat.le_succ _,old⟩
    | some p =>
      have size := found_bits pending second
      simp only [step,first,Option.isSome_none,Bool.false_eq_true,ite_false,second,Option.elim_some,applyPair,
        List.length_append,List.length_singleton]
      refine ⟨le_rfl,?_⟩
      intro e he
      rcases List.mem_append.mp he with prev | added
      · exact old e prev
      · obtain rfl := List.mem_singleton.mp added
        simpa only [negate_bits] using size

private theorem size_invariant (q : Query) (n : Nat) :
    (step^[n] q).1.length ≤ q.1.length+n ∧ ∀ e ∈ (step^[n] q).1,(E e).length ≤ 2+2*(Q q).length := by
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

private def capacity (m : Nat) : Nat := 2 * (m * (2 * (2+2*m) + 1)) + 1 + m

theorem rounds_bits (q : Query) (n : Nat) (hn : n ≤ q.2.length) :
    (Q (step^[n] q)).length ≤ capacity (Q q).length := by
  let st := step^[n] q
  have inv := size_invariant q n
  have pending := (length_encList_sublist G (rounds_geometry q n).2).trans (length_le_encPair_right G D q)
  have baseLength := length_le_length_encList E q.1
  have otherLength := length_le_length_encList G q.2
  have whole : (Q q).length = 2*(G q.1).length+1+(D q.2).length := length_encPair q
  have rowCount : st.1.length ≤ (Q q).length := by
    change q.1.length ≤ (G q.1).length at baseLength
    change q.2.length ≤ (D q.2).length at otherLength
    have count : st.1.length ≤ q.1.length+n := inv.1
    omega
  have boardSize := (length_encList_le E st.1 inv.2).trans (Nat.mul_le_mul_right _ rowCount)
  change (Q st).length ≤ capacity (Q q).length
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 boardSize) 1) pending

theorem close_poly : ComputableInPolyTime close Q Q := by
  let input : PolyBounded (fun q : Query => (Q q).length) (fun q => (Q q).length) := PolyBounded.self
  have perRow := (PolyBounded.const 2).add ((PolyBounded.const 2).mul input)
  have framed := ((PolyBounded.const 2).mul perRow).add (.const 1)
  have bound : PolyBounded (fun q : Query => (Q q).length) (fun q => capacity (Q q).length) :=
    (((PolyBounded.const 2).mul (input.mul framed)).add (.const 1)).add input
  exact iterate ((length_list G).comp (snd G D)) id' step_poly bound rounds_bits

/-- A mixed step adds at most one row drawn from a bounded original query. -/
theorem step_budget {root q : Query} (pending : q.2 ⊆ root.2)
    (old : ∀ e ∈ q.1,(E e).length ≤ 2+2*(Q root).length) :
    (step q).1.length ≤ q.1.length+1 ∧ ∀ e ∈ (step q).1,(E e).length ≤ 2+2*(Q root).length :=
  step_size pending old

/-- The encoding bound counts the row identifiers in a subset sum. -/
theorem sums_budget (rows : Equations) (cap : Nat) (small : ∀ e ∈ rows,(E e).length ≤ cap)
    {e : Eqn} (used : e ∈ sums rows) : (E e).length ≤ 2 + rows.length * cap :=
  sums_bits rows cap small used

theorem negation_preserves_bits (e : Eqn) : (E (AffineWidthTwo.negate e)).length = (E e).length :=
  negate_bits e

end CanonicalResidual.PhaseJoin.AffineCoverPairClosure

