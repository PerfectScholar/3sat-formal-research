import ResidualBinaryOmissionGraph

namespace CanonicalResidual.SeedAutarky.OmissionGraph

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build_poly encOracle)
open GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups (pinOK pinOK_poly)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev ES := encList E
private abbrev G := encPair C encOracle
abbrev encReport := encPair B ES

set_option maxHeartbeats 950000

private theorem hasName_poly : ComputableInPolyTime (fun p : Nat × Clause Nat => hasName p.1 p.2)
    (encPair N R) B :=
  anyWithInput (test := fun (p : Nat × Clause Nat) (l : Lit) => l.1 == p.1)
    (snd N R) (beq (snd (encPair N R) L).fst' (fst (encPair N R) L).fst')

theorem adjacent_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => adjacent p.1 p.2)
    (encPair C N) R := by
  let A := encPair C N
  have rows := filterWithInput (test := fun (p : CNF Nat × Nat) r => hasName p.2 r)
    (fst C N) (hasName_poly.comp ((fst A R).snd'.prod (snd A R)))
  have suffix := filterWithInput (test := fun (p : (CNF Nat × Nat) × Clause Nat) l => l.1 != p.1.2)
    (snd A R) (bool_not.comp (beq (snd (encPair A R) L).fst' (fst (encPair A R) L).fst'.snd'))
  exact flatMapWithInput (f := fun (p : CNF Nat × Nat) r => r.filter (fun l => l.1 != p.2)) rows suffix

private theorem requests_poly : ComputableInPolyTime (fun p : CNF Nat × Names => requests p.1 p.2)
    (encPair C V) R :=
  flatMapWithInput (f := fun (p : CNF Nat × Names) v => adjacent p.1 v) (snd C V)
    (adjacent_poly.comp ((fst (encPair C V) N).fst'.prod (snd (encPair C V) N)))

private theorem uncovered_poly : ComputableInPolyTime (fun p : CNF Nat × Names => uncovered p.1 p.2)
    (encPair C V) B := by
  let A := encPair C V
  let Q := encPair A R
  have gone := allWithInput (test := fun (p : (CNF Nat × Names) × Clause Nat) l =>
    p.1.2.contains l.1) (snd A R)
    (contains (fst Q L).fst'.snd' (snd Q L).fst')
  exact anyWithInput (test := fun (p : CNF Nat × Names) r => r.all (fun l => p.2.contains l.1))
    (fst C V) gone

theorem probe_poly : ComputableInPolyTime (fun p : (CNF Nat × Oracle) × Names => probe p.1 p.2)
    (encPair G V) B := by
  let pick := (fst G V).fst'.prod (snd G V)
  let room := bool_not.comp (uncovered_poly.comp pick)
  let ok := pinOK_poly.comp ((fst G V).snd'.prod (requests_poly.comp pick))
  exact bool_and' room ok

private theorem links_poly : ComputableInPolyTime links G ES := by
  let T := encPair G N
  let args := fst T N
  let w := snd T N
  let pair := cons' args.snd' (cons' w (const ([] : Names)))
  let rejects := bool_not.comp (probe_poly.comp (args.fst'.prod pair))
  have names : ComputableInPolyTime CNF.distinctVars C V := CNF.computableInPolyTime_distinctVars N
  have neighbors := filterWithInput (test := fun (p : (CNF Nat × Oracle) × Nat) w =>
    !probe p.1 [p.2,w]) (names.comp (fst G N).fst') rejects
  have branch := mapWithInput (f := fun (p : (CNF Nat × Oracle) × Nat) w => (p.2,w)) neighbors
    ((fst T N).snd'.prod (snd T N))
  exact flatMapWithInput
    (f := fun (g : CNF Nat × Oracle) v =>
      (g.1.distinctVars.filter (fun w => !probe g [v,w])).map (fun w => (v,w)))
    (names.comp (fst C encOracle)) branch

theorem summarize_poly : ComputableInPolyTime summarize C encReport :=
  (((snd C encOracle).fst').prod links_poly).comp (id'.prod build_poly)

theorem allows_poly : ComputableInPolyTime (fun p : Report × Names => allows p.1 p.2)
    (encPair encReport V) B := by
  let A := encPair encReport V
  let pool := (fst A E).snd'
  let e := snd A E
  have edge := anyWithInput (test := fun (p : Report × Names) e => p.2.contains e.1 && p.2.contains e.2)
    (fst encReport V).snd' (bool_and' (contains pool e.fst') (contains pool e.snd'))
  exact bool_and' (bool_not.comp (fst encReport V).fst') (bool_not.comp edge)

end CanonicalResidual.SeedAutarky.OmissionGraph
