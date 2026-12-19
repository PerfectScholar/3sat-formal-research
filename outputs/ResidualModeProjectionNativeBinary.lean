import ResidualModeProjectionNativeTapeNative
import ResidualModeProjectionNativeCompile

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev M := encFinEnum Mode
private abbrev Ns := encList N
private abbrev NN := encPair N N
private abbrev MM := encPair M M
private abbrev C := encPair NN MM
private abbrev Cs := encList C
private abbrev T := encPair B (encPair Ns Cs)
private abbrev Ch := encPair B B
private abbrev CC := encPair Ch Ch
private abbrev R := encList CC
private abbrev Entry := encPair NN R
private abbrev I := encPair Ns (encList Entry)
private abbrev W := encList (encPair N M)

private theorem legal_poly :
    ComputableInPolyTime (fun p : (SquareInput × (Nat × Nat)) × (Choice × Choice) =>
      legalPair p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) (encPair (encPair I NN) CC) B := by
  let src := encPair (encPair I NN) CC
  let p := fst src Entry
  let e := snd src Entry
  let active := beq e.fst' p.fst'.snd'
  let seen := contains e.snd' p.snd'
  exact allWithInput (test := fun (p : (SquareInput × (Nat × Nat)) × (Choice × Choice)) e =>
    if e.1 == p.1.2 then e.2.contains p.2 else true) (fst (encPair I NN) CC).fst'.snd' (active.ite seen (const true))

attribute [local irreducible] legalPair in
theorem relation_poly :
    ComputableInPolyTime (fun p : SquareInput × (Nat × Nat) => relation p.1 p.2.1 p.2.2) (encPair I NN) R :=
  filterWithInput (test := fun (p : SquareInput × (Nat × Nat)) (c : Choice × Choice) => legalPair p.1 p.2.1 p.2.2 c.1 c.2)
    (const (encOut := R) choicePairs) legal_poly

private def merge (p : (Mode × Mode) × ((Choice × Choice) × ((Choice × Choice) × (Choice × Choice)))) :
    Choice × Choice :=
  (median p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1,median p.1.2 p.2.1.2 p.2.2.1.2 p.2.2.2.2)

private theorem merge_poly :
    ComputableInPolyTime merge (encPair MM (encPair CC (encPair CC CC))) CC := .of_finite _

private theorem checks_poly :
    ComputableInPolyTime (fun p : Relation × (Mode × Mode) => checks p.1 p.2.1 p.2.2) (encPair R MM) B := by
  let arg := encPair R MM
  let u := encPair arg CC
  let v := encPair u CC
  let base := fst v CC
  let rs := base.fst'.fst'.fst'
  let m := base.fst'.fst'.snd'
  let x := base.fst'.snd'
  let y := base.snd'
  let z := snd v CC
  let atom := contains rs (merge_poly.comp (m.prod (x.prod (y.prod z))))
  let overZ := allWithInput (test := fun (p : ((Relation × (Mode × Mode)) × (Choice × Choice)) × (Choice × Choice)) z =>
    p.1.1.1.contains (merge (p.1.1.2,(p.1.2,(p.2,z))))) (fst u CC).fst'.fst' atom
  let overY := allWithInput (test := fun (p : (Relation × (Mode × Mode)) × (Choice × Choice)) y =>
    p.1.1.all fun z => p.1.1.contains (merge (p.1.2,(p.2,(y,z))))) (fst arg CC).fst' overZ
  exact allWithInput (test := fun (p : Relation × (Mode × Mode)) x => p.1.all fun y =>
    p.1.all fun z => p.1.contains (merge (p.2,(x,(y,z))))) (fst R MM) overY

attribute [local irreducible] relation checks in
private theorem one_pair_poly :
    ComputableInPolyTime (fun p : SquareInput × (Nat × Nat) => onePair p.1 p.2.1 p.2.2) (encPair I NN) Cs := by
  let stage := encPair NN R
  let trial := checks_poly.comp ((fst stage MM).snd'.prod (snd stage MM))
  let modes := filterWithInput (test := fun (p : (Nat × Nat) × Relation) (m : Mode × Mode) => checks p.2 m.1 m.2)
    (const (encOut := encList MM) modePairs) trial
  let cells := mapWithInput (f := fun (p : (Nat × Nat) × Relation) m => (p.1,m)) modes
    ((fst stage MM).fst'.prod (snd stage MM))
  exact cells.comp ((snd I NN).prod relation_poly)

attribute [local irreducible] onePair in
theorem materialize_poly : ComputableInPolyTime materialize I T := by
  let source := encPair I Ns
  let s := encPair source N
  let p := fst s N
  let raw := one_pair_poly.comp (p.fst'.fst'.prod (p.snd'.prod (snd s N)))
  let row := flatMapWithInput (f := fun (p : (SquareInput × List Nat) × Nat) j => onePair p.1.1 p.2 j)
    (fst source N).snd' raw
  let all := flatMapWithInput (f := fun (p : SquareInput × List Nat) i => p.2.flatMap (onePair p.1 i))
    (snd I Ns) row
  let emit := (const (encOut := B) true).prod ((snd I Ns).prod all)
  exact emit.comp ((id' (encIn := I)).prod ((AutarkyProfile.dedup_poly N).comp (fst Ns (encList Entry))))

theorem recognize_poly : ComputableInPolyTime recognize I (encOption W) := solve_table_poly.comp materialize_poly

#print axioms materialize_poly
#print axioms recognize_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed
