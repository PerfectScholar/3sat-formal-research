import ResidualScopeGuardWitnessPropagationPairDenialsCatalogNative
import ResidualPureSweepNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1250000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Row := encPair R R
private abbrev T := encBoard
private abbrev D := encPair Row encCell
private abbrev RR := encPair Row encTrial
private abbrev CR := encPair encCatalog Row
private abbrev TC := encPair T encCatalog
private abbrev O := encOption C
private abbrev Results := encList O

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem head_poly : ComputableInPolyTime Envelope.head Row B :=
  anyWithInput (test := fun (_ : Propagation.Record) (l : Literal Nat) => l.2) (snd R R) (snd Row L).snd'

private theorem denials_poly : ComputableInPolyTime Signals.denials T T := filter (bool_not.comp head_poly)

private theorem exteriorTrue_poly : ComputableInPolyTime (fun p : Propagation.Record × Cell => exteriorTrue p.1 p.2) D B := by
  let q := fst D L
  exact anyWithInput (test := fun (p : Propagation.Record × Cell) l => p.2.1.contains l)
    (fst Row encCell).fst' (contains q.snd'.fst' (snd D L))

private theorem exteriorFalse_poly : ComputableInPolyTime (fun p : Propagation.Record × Cell => exteriorFalse p.1 p.2) D B := by
  let q := fst D L
  exact allWithInput (test := fun (p : Propagation.Record × Cell) (l : Literal Nat) => p.2.1.contains l.negate)
    (fst Row encCell).fst' (contains q.snd'.fst' (negate_poly.comp (snd D L)))

theorem classify_poly : ComputableInPolyTime (fun p : Propagation.Record × Cell => classify p.1 p.2) D (encOption B) := by
  let inner := (fst Row encCell).snd'
  let states := (snd Row encCell).snd'
  have low : ComputableInPolyTime (fun p : Propagation.Record × Cell => Clause.eval p.2.2.1.contains p.1.2) D B :=
    Clause.computableInPolyTime_eval inner (contains (fst D N).snd'.snd'.fst' (snd D N))
  have high : ComputableInPolyTime (fun p : Propagation.Record × Cell => Clause.eval p.2.2.2.contains p.1.2) D B :=
    Clause.computableInPolyTime_eval inner (contains (fst D N).snd'.snd'.snd' (snd D N))
  exact (bool_or' exteriorTrue_poly high).ite (const (some true))
    ((bool_and' exteriorFalse_poly (bool_not.comp low)).ite (const (some false)) (const none))

private theorem complete_poly : ComputableInPolyTime (fun p : Propagation.Record × Trial => complete p.1 p.2) RR B := by
  have q := (fst RR encCell).fst'.prod (snd RR encCell)
  exact allWithInput (test := fun (p : Propagation.Record × Trial) c => (classify p.1 c).isSome)
    (snd Row encTrial) (optionIsSome (classify_poly.comp q))

theorem blockers_poly : ComputableInPolyTime (fun p : Propagation.Record × Trial => blockers p.1 p.2) RR C := by
  have q := (fst RR encCell).fst'.prod (snd RR encCell)
  have keep := filterWithInput (test := fun (p : Propagation.Record × Trial) c => classify p.1 c == some false)
    (snd Row encTrial) (beq (classify_poly.comp q) (const (some false)))
  have row := (map negate_poly).comp (fst R Signals.encTrace)
  exact (map row).comp keep

private theorem findTrial_poly : ComputableInPolyTime findTrial CR (encOption encTrial) := by
  let t := snd CR encTrial
  let r := (fst CR encTrial).snd'
  exact findWithInput (test := fun (p : Catalog × Propagation.Record) t => complete p.2 t)
    (fst encCatalog Row) (complete_poly.comp (r.prod t))

theorem summarize_poly : ComputableInPolyTime summarize CR O := by
  let t := snd CR encTrial
  let r := (fst CR encTrial).snd'
  exact optionMapWithInput (f := fun (p : Catalog × Propagation.Record) t => blockers p.2 t)
    findTrial_poly (blockers_poly.comp (r.prod t))

private theorem summaries_poly : ComputableInPolyTime summaries TC Results := by
  have selected := denials_poly.comp (fst T encCatalog)
  let args := (fst TC Row).snd'.prod (snd TC Row)
  exact mapWithInput (f := fun (p : Board × Catalog) r => summarize (p.2,r)) selected (summarize_poly.comp args)

private theorem finish_poly : ComputableInPolyTime finish Results O := by
  have all : ComputableInPolyTime (fun xs : List (Option (CNF Nat)) => xs.all Option.isSome) Results B :=
    allWithInput (test := fun (_ : List (Option (CNF Nat))) g => g.isSome) id' (optionIsSome (snd Results O))
  have out := optionGetDWithInput (snd Results O) (const (encOut := C) [])
  have run := flatMapWithInput (f := fun (_ : List (Option (CNF Nat))) g => g.getD []) id' out
  exact all.ite ((optionSome C).comp run) (const none)

def projectWith (p : Board × Catalog) : Option (CNF Nat) := finish (summaries p)

theorem projectWith_poly : ComputableInPolyTime projectWith TC O := finish_poly.comp summaries_poly

theorem project_poly : ComputableInPolyTime project T O := projectWith_poly.comp (id'.prod catalog_poly)

private theorem allBlockers_poly : ComputableInPolyTime (fun p : Catalog × Propagation.Record => p.1.flatMap (blockers p.2)) CR C := by
  let t := snd CR encTrial
  let r := (fst CR encTrial).snd'
  exact flatMapWithInput (f := fun (p : Catalog × Propagation.Record) t => blockers p.2 t)
    (fst encCatalog Row) (blockers_poly.comp (r.prod t))

theorem consequences_poly : ComputableInPolyTime consequences TC C := by
  have select := denials_poly.comp (fst T encCatalog)
  let args := (fst TC Row).snd'.prod (snd TC Row)
  exact flatMapWithInput (f := fun (p : Board × Catalog) r => p.2.flatMap (blockers r)) select (allBlockers_poly.comp args)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials
