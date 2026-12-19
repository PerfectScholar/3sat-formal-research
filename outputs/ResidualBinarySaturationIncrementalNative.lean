import ResidualBinarySaturationIncremental
import ResidualBinarySaturationIncrementalOracleNative
import ResidualBinarySaturationNative

namespace CanonicalResidual.LocalBinary.Incremental

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable
  (Rows Oracle encRows encOracle vertices vertices_poly conflict conflict_poly)

set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encRows
private abbrev O := encOracle
private abbrev S := LocalBinary.encState
private abbrev U := encPair S O
private abbrev A := encPair L L
private abbrev As := encList A

theorem startCached_poly :
    ComputableInPolyTime (fun p : Clause Nat × LocalBinary.State => startCached p.1 p.2) (encPair R S) U := by
  let s := snd R S
  let q := fst R S
  let rows := seed_poly.comp (q.prod s.fst')
  exact s.prod ((conflict_poly.comp (s.fst'.prod rows)).prod rows)

attribute [local irreducible] tryCached extend conflict in
theorem insertCached_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Cached) × Clause Nat => insertCached p.1.1 p.1.2 p.2)
      (encPair (encPair R U) R) U := by
  let X := encPair (encPair R U) R
  let state := (fst (encPair R U) R).snd'
  let row := snd (encPair R U) R
  have select := tryCached_poly.comp (state.snd'.prod row)
  have stay := (state.fst'.fst'.prod (cons' row state.fst'.snd')).prod state.snd'
  let Z := encPair X R
  let prev := (fst X R).fst'.snd'
  let short := snd X R
  let dom := (fst X R).fst'.fst'
  let wide := prev.fst'.snd'
  let base := cons' short prev.fst'.fst'
  let rows := extend_poly.comp ((dom.prod prev.snd'.snd').prod (links_poly.comp short))
  let out := (base.prod wide).prod ((conflict_poly.comp (base.prod rows)).prod rows)
  exact (optionElimWithInput (body := fun p short =>
    let base := short :: p.1.2.1.1
    let rows := extend p.1.1 p.1.2.2.2 (links short)
    ((base,p.1.2.1.2),(conflict base rows,rows))) select stay out).of_enc_eq
      (fun p => by cases h : tryCached p.1.2.2 p.2 <;> simp only [Function.comp_apply,insertCached,h,Option.elim_none,Option.elim_some] <;> rfl)

private def payloadBits (s : LocalBinary.State) : Nat := (C s.1).length + (C s.2).length

private theorem rowConsBits (r : Clause Nat) (g : CNF Nat) :
    (C (r::g)).length = (C g).length + (2*(R r).length+1) := by
  change (encList R (r::g)).length = (encList R g).length + _
  simp [length_encList,Nat.add_comm]

private theorem cacheBits (s : Cached) :
    (U s).length = 4*(C s.1.1).length + 2*(C s.1.2).length + (D s.2.2).length + 6 := by
  change (encPair (encPair C C) (encPair B D) s).length = _
  simp only [length_encPair,encBool_apply,List.length_singleton]
  omega

private theorem insertCached_growth (dom : Clause Nat) (s : Cached) (r : Clause Nat) :
    (U (insertCached dom s r)).length ≤ (U s).length + (tableBits dom + 8*(R r).length+7) := by
  rw [cacheBits,cacheBits]
  unfold insertCached
  cases pick : tryCached s.2 r with
  | none =>
    change 4*(C s.1.1).length + 2*(C (r::s.1.2)).length + (D s.2.2).length + 6 ≤ _
    rw [rowConsBits]
    omega
  | some short =>
    have smaller : (R short).length ≤ (R r).length := length_encList_sublist L (cached_short_sublist pick)
    have rows : (D (extend dom s.2.2 (links short))).length ≤ tableBits dom := by
      have len := cached_short_length pick
      rcases short with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
      · simp at len
      · simp at len
      · exact shape_bits (update_shape dom _ (b.negate,a))
      · simp at len
    change 4*(C (short::s.1.1)).length + 2*(C s.1.2).length +
      (D (extend dom s.2.2 (links short))).length + 6 ≤ _
    rw [rowConsBits]
    omega

theorem sweepCached_poly :
    ComputableInPolyTime (fun p : Clause Nat × Cached => sweepCached p.1 p.2) (encPair R U) U := by
  let X := encPair R U
  let domain := fst R U
  let s := snd R U
  have init := (s.fst'.fst'.prod (const (encOut := C) [])).prod s.snd'
  have list : ComputableInPolyTime (fun p : Clause Nat × Cached => p.2.1.2) X (encList R) := s.fst'.snd'
  have bound : PolyBounded (fun p : Clause Nat × Cached => (X p).length)
      (fun p => tableBits p.1 + 8*(C p.2.1.2).length+7) :=
    ((tableBits_poly.comp domain.polyBounded_length).add
      ((PolyBounded.const 8).mul list.polyBounded_length)).add (.const 7)
  have fold := foldlWith_of_bounded_growth (step := insertCached) domain list init insertCached_poly bound
    (fun p st r hr => by
      have size : (R r).length ≤ (C p.2.1.2).length := length_le_encList_of_mem R hr
      have step := insertCached_growth p.1 st r
      apply step.trans
      change (U st).length + (tableBits p.1 + 8 * (R r).length + 7) ≤
        (U st).length + (tableBits p.1 + 8 * (C p.2.1.2).length + 7)
      omega)
  have finish : ComputableInPolyTime (fun s : Cached => ((s.1.1,s.1.2.reverse),s.2)) U U :=
    ((fst S O).fst'.prod ((listReverse R).comp (fst S O).snd')).prod (snd S O)
  exact finish.comp fold

theorem initial_poly : ComputableInPolyTime initial C U :=
  startCached_poly.comp (vertices_poly.prod LocalBinary.start_poly)

private theorem initial_bounds (f : CNF Nat) :
    Good (vertices f) (initial f) ∧ Shape (vertices f) (initial f).2.2 ∧
      payloadBits (initial f).1 ≤ 2*(C f).length := by
  refine ⟨initial_good f,seed_shape _ _,?_⟩
  change (encList R (f.filter LocalBinary.isBinary)).length +
    (encList R (f.filter (fun r => !LocalBinary.isBinary r))).length ≤ _
  have left := length_encList_sublist R (List.filter_sublist (l := f) (p := LocalBinary.isBinary))
  have right := length_encList_sublist R (List.filter_sublist (l := f) (p := fun r => !LocalBinary.isBinary r))
  change (encList R (f.filter LocalBinary.isBinary)).length ≤ (C f).length at left
  change (encList R (f.filter (fun r => !LocalBinary.isBinary r))).length ≤ (C f).length at right
  omega

private theorem sweepCached_bounds {dom : Clause Nat} {s : Cached} (good : Good dom s) :
    payloadBits (sweepCached dom s).1 ≤ payloadBits s.1 := by
  rw [(sweepCached_good_val good).2]
  exact LocalBinary.sweep_bits s.1

private theorem tapeBound {dom : Clause Nat} {s : Cached} (cap : Nat)
    (bounded : payloadBits s.1 ≤ 2*cap) (shape : Shape dom s.2.2) :
    (U s).length ≤ 8*cap + tableBits dom + 6 := by
  have rows : (D s.2.2).length ≤ tableBits dom := shape_bits shape
  rw [cacheBits]
  unfold payloadBits at bounded
  omega

theorem cache_poly : ComputableInPolyTime cache C U := by
  let inv (f : CNF Nat) (_ : Nat) (s : Cached) :=
    Good (vertices f) s ∧ Shape (vertices f) s.2.2 ∧ payloadBits s.1 ≤ 2*(C f).length
  have count : ComputableInPolyTime (fun f : CNF Nat => f.length+1) C encUnary :=
    unary_add' (length_list R) (const 1)
  have budget : PolyBounded (fun f : CNF Nat => (C f).length)
      (fun f => 8*(C f).length + tableBits (vertices f) + 6) :=
    (((PolyBounded.const 8).mul .self).add (tableBits_poly.comp vertices_poly.polyBounded_length)).add (.const 6)
  exact (iterateWith_spec (step := sweepCached) vertices_poly count initial_poly sweepCached_poly inv initial_bounds
    (fun _ _ _ _ prior =>
      ⟨(sweepCached_good_val prior.1).1,sweepCached_shape prior.2.1,
        (sweepCached_bounds prior.1).trans prior.2.2⟩)
    budget (fun f _ _ _ prior => tapeBound (C f).length prior.2.2 prior.2.1)).1

theorem rejects_poly : ComputableInPolyTime rejects C B := (snd S O).fst'.comp cache_poly

#print axioms sweepCached_poly
#print axioms cache_poly
#print axioms rejects_poly

end CanonicalResidual.LocalBinary.Incremental
