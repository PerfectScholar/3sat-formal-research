import ResidualScopeGuardStarPooledUnits

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (Edge encEdge encEdges)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev O := GuardImplicationTable.encOracle
private abbrev B := encBool
private abbrev Q := encPair O R
private abbrev Candidate := (GuardImplicationTable.Oracle × Clause Nat) × Literal Nat

private theorem targets_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × Clause Nat => targets p.1 p.2) Q R := by
  let p := fst Q L
  let l := snd Q L
  let current := fst (encPair Q L) L
  let k := snd (encPair Q L) L
  have test : ComputableInPolyTime
      (fun p : Candidate × Literal Nat => GuardImplicationTable.precedes p.1.1.1 p.2 p.1.2)
      (encPair (encPair Q L) L) B := GuardImplicationTable.precedes_poly.comp
    ((p.fst'.comp current).prod (k.prod (l.comp current)))
  have all := allWithInput
    (test := fun (q : Candidate) (k : Literal Nat) => GuardImplicationTable.precedes q.1.1 k q.2)
    p.snd' test
  exact filterWithInput (test := fun q l => q.2.all fun k => GuardImplicationTable.precedes q.1 k l)
    (snd O R) all

private theorem compressRow_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × Clause Nat => compressRow p.1 p.2) Q C := by
  have short : ComputableInPolyTime LocalBinary.isBinary R B := by unfold LocalBinary.isBinary; fun_prop
  have unit := cons' (id' (encIn := L)) (const [])
  exact (short.comp (snd O R)).ite (cons' (snd O R) (const [])) ((map unit).comp targets_poly)

set_option maxHeartbeats 1200000 in
attribute [local irreducible] compressRow GuardImplicationTable.build in
theorem compress_poly : ComputableInPolyTime compress C C := by
  have table : ComputableInPolyTime (fun f => GuardImplicationTable.build (base f)) C O :=
    GuardImplicationTable.build_poly.comp LocalBinary.start_poly.fst'
  let prepared := encPair O C
  let input := fst prepared R
  have rows := flatMapWithInput (f := fun (p : GuardImplicationTable.Oracle × CNF Nat) r => compressRow p.1 r)
    (snd O C) (compressRow_poly.comp (input.fst'.prod (snd prepared R)))
  exact rows.comp (table.prod id')

theorem refute_poly : ComputableInPolyTime refute C B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp
    (compress_poly.comp (listAppend' id' compress_poly)))

theorem detects_poly : ComputableInPolyTime
    (fun p : CNF Nat × Edge => detects p.1 p.2) (encPair C encEdge) B :=
  bool_and' (refute_poly.comp (HornPair.badPhase_poly false)) (refute_poly.comp (HornPair.badPhase_poly true))

theorem edges_poly : ComputableInPolyTime edges C encEdges :=
  filterWithInput (HornPair.pairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat)) detects_poly

theorem contract_poly : ComputableInPolyTime contract C C := HornPair.runWith_poly edges_poly

theorem contract_exhausted (f : CNF Nat) : edges (contract f) = [] :=
  HornPair.runWith_exhausted edges_live f

theorem contract_width {f : CNF Nat} (w : Nat) (width : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ contract f, r.length ≤ w := HornPair.runWith_width edges f w width

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  have use := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    StarConsequences.solve_poly (StarConsequences.solve_poly.comp contract_poly)
    ((optionSome B).comp (snd C B))
  apply (refute_poly.ite (const (some false)) use).of_enc_eq
  intro f
  cases h : refute f <;> cases before : StarConsequences.solve f <;> simp [solve,h,before]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits
