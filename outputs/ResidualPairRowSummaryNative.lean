import ResidualPairRowSummaryBatch
import ResidualPairPrefixRefuteNative
import ResidualUniqueAutarky

namespace CanonicalResidual.PairRowSummary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 800000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev P := encPair N N
private abbrev X := PairProjection.encInput
private abbrev Ps := PairPrefixRefute.encPicks
private abbrev Q := encPair X R
private abbrev F := encPair C R

theorem impliesRow_poly (d : Nat) :
    ComputableInPolyTime (fun q : PairProjection.Input × Clause Nat => impliesRow d q.1 q.2) Q B := by
  have test := (PairPrefixRefute.closes_poly d).comp ((snd Q C).prod (fst Q C).snd')
  exact allWithInput (test := fun (q : PairProjection.Input × Clause Nat) g =>
    PairPrefixRefute.closes d g q.2) (JointPivot.pool_poly.comp (fst X R)) test

private theorem unit_poly : ComputableInPolyTime (fun l : Literal Nat => ([[l]] : CNF Nat)) L C :=
  cons' (cons' id' (const (encOut := R) [])) (const (encOut := C) [])

private theorem routesBank_poly : ComputableInPolyTime
    (fun q : Literal Nat × CNF Nat => q.2.all (CoveredPivot.coveredPair [[q.1]])) (encPair L C) B := by
  let env := encPair L C
  have test := CoveredPivot.coveredPair_poly.comp ((unit_poly.comp (fst env R).fst').prod (snd env R))
  exact allWithInput (test := fun (q : Literal Nat × CNF Nat) r => CoveredPivot.coveredPair [[q.1]] r)
    (snd L C) test

theorem routes_poly :
    ComputableInPolyTime (fun q : PairProjection.Input × Literal Nat => routes q.1 q.2) (encPair X L) B := by
  let env := encPair X L
  have test := routesBank_poly.comp ((fst env C).snd'.prod (snd env C))
  exact anyWithInput (test := fun (q : PairProjection.Input × Literal Nat) g =>
    g.all (CoveredPivot.coveredPair [[q.2]])) (JointPivot.pool_poly.comp (fst X L)) test

private theorem touches_poly : ComputableInPolyTime
    (fun q : PairProjection.Input × Clause Nat => PairProjection.touches q.1.2 q.2) Q B := by
  let pair := (fst Q L).fst'.snd'
  let name := (snd Q L).fst'
  exact anyWithInput (test := fun (q : PairProjection.Input × Clause Nat) (l : Literal Nat) =>
    l.1 == q.1.2.1 || l.1 == q.1.2.2) (snd X R) (bool_or' (beq name pair.fst') (beq name pair.snd'))

theorem certifies_poly (d : Nat) : ComputableInPolyTime
    (fun q : PairProjection.Input × Clause Nat => certifies d q.1 q.2) Q B := by
  have routed := allWithInput (test := fun (q : PairProjection.Input × Clause Nat) l => routes q.1 l)
    (snd X R) (routes_poly.comp ((fst Q L).fst'.prod (snd Q L)))
  exact bool_and' (bool_not.comp touches_poly) (bool_and' (impliesRow_poly d) routed)

private theorem narrow_poly : ComputableInPolyTime
    (fun r : Clause Nat => decide (r.length ≤ 3)) R B := by
  fun_prop

theorem seeds_poly : ComputableInPolyTime seeds X C := by
  exact (filter narrow_poly).comp ((ComputableInPolyTime.flatten R).comp JointPivot.pool_poly)

theorem candidates_poly : ComputableInPolyTime candidates C C := by
  have scanPairs := flatMapWithInput (f := fun (f : CNF Nat) (p : Nat × Nat) => seeds (f,p))
    PairUniversalErase.pairs_poly seeds_poly
  exact (AutarkyProfile.dedup_poly R).comp scanPairs

theorem family_poly (d : Nat) :
    ComputableInPolyTime (fun q : CNF Nat × Clause Nat => family d q.1 q.2) F Ps := by
  let root := fst F P
  have test := (certifies_poly d).comp ((root.fst'.prod (snd F P)).prod root.snd')
  exact filterWithInput (test := fun (q : CNF Nat × Clause Nat) p => certifies d (q.1,p) q.2)
    (PairUniversalErase.pairs_poly.comp (fst C R)) test

theorem preserveRow_poly : ComputableInPolyTime
    (fun q : CNF Nat × Clause Nat => preserveRow q.1 q.2) F C := by
  let f := fst C R
  let r := snd C R
  exact (contains f r).ite f (listAppend' f (cons' r (const (encOut := C) [])))

attribute [local irreducible] family preserveRow in
theorem proposal_poly (d : Nat) :
    ComputableInPolyTime (fun q : CNF Nat × Clause Nat => proposal d q.1 q.2) F C := by
  have data := PairPrefixRefute.retained_poly.comp ((fst C R).prod (family_poly d))
  exact preserveRow_poly.comp (data.prod (snd C R))

attribute [local irreducible] family proposal in
theorem useful_poly (d : Nat) :
    ComputableInPolyTime (fun q : CNF Nat × Clause Nat => useful d q.1 q.2) F B := by
  have empty : ComputableInPolyTime (List.isEmpty (α := Nat × Nat)) Ps B := by
    apply (decide_eq' (length_list P) (const (encOut := U) 0)).of_enc_eq
    intro ps
    cases ps <;> rfl
  have shrinks : ComputableInPolyTime (fun q : CNF Nat × Clause Nat =>
      decide ((proposal d q.1 q.2).length < q.1.length)) F B := by
    exact unary_lt' ((length_list R).comp (proposal_poly d)) ((length_list R).comp (fst C R))
  exact bool_and' (bool_not.comp (empty.comp (family_poly d))) shrinks

theorem pick_poly (d : Nat) : ComputableInPolyTime (pick d) C (encOption R) :=
  findWithInput (test := fun (f : CNF Nat) r => useful d f r) candidates_poly (useful_poly d)

attribute [local irreducible] pick proposal in
theorem step_poly (d : Nat) : ComputableInPolyTime (step d) C C :=
  optionElimWithInput (body := fun f r => proposal d f r) (pick_poly d) id' (proposal_poly d)

end CanonicalResidual.PairRowSummary
