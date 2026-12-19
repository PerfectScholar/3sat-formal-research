import ResidualProbeSharedSeedPairCoverEliminateClauses

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Clauses

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev F := encList T

set_option maxRecDepth 21000
set_option maxHeartbeats 3700000
attribute [local irreducible] ComputableInPolyTime CoverEliminate.read

theorem rowEval_poly :
    ComputableInPolyTime (fun p : Clause Nat × List Nat => p.1.eval p.2.contains) (encPair R Ns) B := by
  let d := encPair R Ns
  let lit := snd d L
  let key := (fst d L).snd'
  exact anyWithInput (test := fun (p : Clause Nat × List Nat) (l : Literal Nat) =>
      Literal.eval p.2.contains l)
    (fst R Ns) (beq (contains key lit.fst') lit.snd')

private theorem permitted_poly : ComputableInPolyTime permitted T Ss := by
  let keys := (Pendant.alternatives_poly 3).comp (fst Ns (encList (encPair Ns N)))
  let rd := read_poly.comp ((snd T Ns).prod (fst T Ns))
  unfold permitted
  exact filterWithInput (test := fun (t : Table) k => read k t == 0) keys (beq rd (const 0))

private theorem deny_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => deny p.1 p.2) (encPair Ns Ns) R := by
  let d := encPair Ns Ns
  let v := snd d N
  let k := (fst d N).snd'
  exact mapWithInput (f := fun (p : List Nat × List Nat) v => (v,!p.2.contains v))
    (fst Ns Ns) (v.prod (bool_not.comp (contains k v)))

private theorem denials_poly :
    ComputableInPolyTime (fun p : List (List Nat) × List Nat => denials p.1 p.2) (encPair Ss Ns) C := by
  let d := encPair Ss Ns
  let p := fst d Ns
  let keys := (Pendant.alternatives_poly 3).comp (snd Ss Ns)
  let clauses := mapWithInput (f := fun (p : List (List Nat) × List Nat) k => deny p.2 k)
    keys (deny_poly.comp (p.snd'.prod (snd d Ns)))
  let work := encPair d R
  let fixed := fst work Ns
  have test : ComputableInPolyTime
      (fun p : ((List (List Nat) × List Nat) × Clause Nat) × List Nat => p.1.2.eval (fun v => p.2.contains v))
      (encPair work Ns) B := rowEval_poly.comp (fixed.snd'.prod (snd work Ns))
  let valid := allWithInput (test := fun (q : (List (List Nat) × List Nat) × Clause Nat) k =>
    q.2.eval (fun v : Nat => k.contains v)) (fst d R).fst' test
  exact filterWithInput (test := fun (p : List (List Nat) × List Nat) r =>
    p.1.all fun k => r.eval k.contains) clauses valid

private theorem candidate_poly : ComputableInPolyTime candidate T C := by
  let d := encPair Ss Ns
  let bounds := (Pendant.alternatives_poly 3).comp (snd Ss Ns)
  let hand := (fst d Ns).fst'.prod (snd d Ns)
  let flat := flatMapWithInput (f := fun (p : List (List Nat) × List Nat) s => denials p.1 s)
    bounds (denials_poly.comp hand)
  exact flat.comp (permitted_poly.prod (fst Ns (encList (encPair Ns N))))

private theorem subclause_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => CNF.Sparsification.subclause p.1 p.2)
      (encPair R R) B := by
  let d := encPair R R
  let inputs := encPair d L
  let test : (Clause Nat × Clause Nat) → Literal Nat → Bool := fun p l => p.2.any (· == l)
  let goal := (fst d L).snd'
  let lit := (fst inputs L).snd'
  let occurs := anyWithInput
    (test := fun (p : (Clause Nat × Clause Nat) × Literal Nat) x => x == p.2)
    goal (beq (snd inputs L) lit)
  exact allWithInput (test := test) (fst R R) occurs


private theorem sparsify_poly : ComputableInPolyTime (CNF.Sparsification.reduce (V := Nat)) C C := by
  let d := encPair C R
  let r := (fst d R).snd'
  let q := snd d R
  let sub := subclause_poly.comp (q.prod r)
  let reverse := subclause_poly.comp (r.prod q)
  let good := bool_not.comp (bool_and' sub (bool_not.comp reverse))
  let check := allWithInput
    (test := fun (p : CNF Nat × Clause Nat) q =>
      !(CNF.Sparsification.subclause q p.2 && !CNF.Sparsification.subclause p.2 q))
    (fst C R) good
  exact filterWithInput (test := fun (f : CNF Nat) r => f.all fun q =>
    !(CNF.Sparsification.subclause q r && !CNF.Sparsification.subclause r q)) id' check

theorem emit_poly : ComputableInPolyTime emit T C := sparsify_poly.comp candidate_poly

theorem decode_poly : ComputableInPolyTime decode F C :=
  flatMapWithInput (f := fun (_ : Network) t => emit t) id' (emit_poly.comp (snd F T))

#print axioms emit_poly
#print axioms decode_poly

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Clauses
