import ResidualMonotoneSelectorReduction
import ResidualTwoPinChoiceSelectorNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.AutarkyProfile (dedup_poly)
open SelectorModes (pairOn shortBits_poly decideTasks_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 3200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := encPair N N
private abbrev KS := encList P
private abbrev PS := encList KS
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev V := encList N
private abbrev T := encList V
private abbrev C := encCNF
private abbrev CS := encList C
private abbrev LL := encPair L (encPair L L)
private abbrev K := encPair P LL
private abbrev G := encPair P K
private abbrev GS := encList G
private abbrev E := encPair T GS
private abbrev Q := encPair E R

private theorem names_poly : ComputableInPolyTime names T V := ComputableInPolyTime.flatten N

private theorem base_poly : ComputableInPolyTime (fun q : Terms × Pins => base q.1 q.2)
    (encPair T R) V := by
  let I := encPair T R
  let key := (snd I N).prod (const (encOut := B) true)
  exact filterWithInput (test := fun (q : Terms × Pins) (n : Nat) => q.2.contains (n,true))
    (names_poly.comp (fst T R)) (contains (fst I N).snd' key)

private theorem obeys_poly : ComputableInPolyTime (fun q : (Terms × Pins) × List Nat =>
    obeys q.1.1 q.1.2 q.2) (encPair (encPair T R) V) B := by
  let I := encPair (encPair T R) V
  let unit := snd I L
  let env := fst I L
  let selectors := names_poly.comp env.fst'.fst'
  let on := contains env.snd' unit.fst'
  let no := bool_not.comp (contains selectors unit.fst')
  exact allWithInput (test := fun (q : (Terms × Pins) × List Nat) (l : Literal Nat) =>
    !(names q.1.1).contains l.1 || (q.2.contains l.1 == l.2)) (fst (encPair T R) V).snd'
    (bool_or' no (beq on unit.snd'))

theorem candidates_poly : ComputableInPolyTime (fun q : Terms × Pins => candidates q.1 q.2)
    (encPair T R) T := by
  let I := encPair T R
  let merge := listAppend' (base_poly.comp (fst I V)) (snd I V)
  let raw := mapWithInput (f := fun (q : Terms × Pins) term => base q.1 q.2 ++ term) (fst T R) merge
  exact filterWithInput (test := fun (q : Terms × Pins) (live : List Nat) => obeys q.1 q.2 live)
    raw obeys_poly

private theorem pairOn_poly : ComputableInPolyTime (fun p : List Nat × Pair => pairOn p.1 p.2)
    (encPair V P) B := by
  let vars := fst V P
  let pair := snd V P
  exact bool_and' (contains vars pair.fst') (contains vars pair.snd')

private theorem sensitive_poly : ComputableInPolyTime (fun q : Pins × Gated => sensitive q.1 q.2)
    (encPair R G) B := by
  let pins := fst R G
  let tags := (snd R G).snd'.fst'
  let h := lookup_poly.comp (pins.prod tags.fst')
  let t := lookup_poly.comp (pins.prod tags.snd')
  let ha := bool_not.comp (beq h (const (some true)))
  let hb := beq h (const (some false))
  let tb := bool_not.comp (beq t (const (some true)))
  exact bool_and' ha (bool_or' hb tb)

private theorem keys_poly : ComputableInPolyTime (fun q : List Gated × Pins => keys q.1 q.2)
    (encPair GS R) KS := by
  let I := encPair GS R
  let gate := snd I G
  let environment := (fst I G).snd'
  let active := sensitive_poly.comp (environment.prod gate)
  let keep := filterWithInput (test := fun (q : List Gated × Pins) (g : Gated) => sensitive q.2 g)
    (fst GS R) active
  exact (dedup_poly P).comp ((map (fst P K)).comp keep)

private theorem signature_poly : ComputableInPolyTime (fun q : Keys × List Nat => signature q.1 q.2)
    (encPair KS V) KS := by
  let I := encPair KS V
  let study := pairOn_poly.comp ((fst I P).snd'.prod (snd I P))
  exact filterWithInput (test := fun (q : Keys × List Nat) (p : Pair) => pairOn q.2 p)
    (fst KS V) study

theorem observed_poly : ComputableInPolyTime (fun q : Query => observed q.1.1 q.1.2 q.2) Q PS := by
  let data := fst E R
  let pins := snd E R
  let keep := keys_poly.comp (data.snd'.prod pins)
  let modes := candidates_poly.comp (data.fst'.prod pins)
  let setup := encPair KS T
  let each := signature_poly.comp ((fst setup V).fst'.prod (snd setup V))
  let shapes := mapWithInput (f := fun (q : Keys × List (List Nat)) live => signature q.1 live)
    (snd KS T) each
  exact (dedup_poly KS).comp (shapes.comp (keep.prod modes))

private theorem inside_poly : ComputableInPolyTime (fun q : Keys × Keys => inside q.1 q.2)
    (encPair KS KS) B := by
  let I := encPair KS KS
  let test := contains (fst I P).snd' (snd I P)
  exact allWithInput (test := fun (q : Keys × Keys) (p : Pair) => q.2.contains p)
    (fst KS KS) test

private theorem strict_poly : ComputableInPolyTime (fun q : Keys × Keys => strict q.1 q.2)
    (encPair KS KS) B := by
  let swapped := (snd KS KS).prod (fst KS KS)
  exact bool_and' inside_poly (bool_not.comp (inside_poly.comp swapped))

theorem minimal_poly : ComputableInPolyTime minimal PS PS := by
  let I := encPair PS KS
  let compares := strict_poly.comp ((snd I KS).prod (fst I KS).snd')
  let lower := anyWithInput (test := fun (q : List Keys × Keys) (other : Keys) => strict other q.2)
    (fst PS KS) compares
  exact filterWithInput (test := fun (profiles : List Keys) (k : Keys) =>
    !(profiles.any fun other => strict other k)) (id' (encIn := PS)) (bool_not.comp lower)

theorem basis_poly : ComputableInPolyTime (fun q : Query => basis q.1.1 q.1.2 q.2) Q PS :=
  minimal_poly.comp observed_poly

theorem materialize_poly : ComputableInPolyTime (fun q : Query × Keys => materialize q.1 q.2)
    (encPair Q KS) C := by
  let I := encPair Q KS
  let env := fst I G
  let gate := snd I G
  let k := gate.snd'
  let tags := k.fst'
  let on := contains env.snd' gate.fst'
  let h := lookup_poly.comp (env.fst'.snd'.prod tags.fst')
  let t := lookup_poly.comp (env.fst'.snd'.prod tags.snd')
  let rows := shortBits_poly.comp ((on.prod k).prod (h.prod t))
  let output := flatMapWithInput (f := fun (q : Query × Keys) (g : Gated) =>
    residual q.1.2 q.2 g) (fst Q KS).fst'.snd' rows
  let visible := names_poly.comp (fst I L).fst'.fst'.fst'
  let keep := bool_not.comp (contains visible (snd I L).fst')
  let pins := filterWithInput (test := fun (q : Query × Keys) (l : Literal Nat) =>
    !(names q.1.1.1).contains l.1) (fst Q KS).snd' keep
  exact listAppend' (unitRows_poly.comp pins) output

theorem jobs_poly : ComputableInPolyTime jobs Q CS :=
  (dedup_poly C).comp (mapWithInput (f := fun (q : Query) (k : Keys) => materialize q k)
    basis_poly materialize_poly)

theorem valid_poly : ComputableInPolyTime valid E B := by
  let vars := names_poly.comp (fst T GS)
  let gs := snd T GS
  let yes := const (encIn := N) (encOut := B) true
  let frame := unitRows_poly.comp ((map ((id' (encIn := N)).prod yes)).comp vars)
  let checked := clean_poly.comp (frame.prod gs)
  let row := (snd P K).snd'
  have sourceNames : ComputableInPolyTime SelectorModes.sources GS C :=
    map (cons' row.fst' (cons' row.snd'.fst' (cons' row.snd'.snd' (const []))))
  let sourceVars := (CNF.computableInPolyTime_vars N).comp (sourceNames.comp gs)
  let contained := pairOn_poly.comp ((vars.comp (fst E G)).prod (snd E G).fst')
  let cover := allWithInput (test := fun (q : Instance) (g : Gated) => pairOn (names q.1) g.1)
    gs contained
  let I := encPair V V
  let touching := anyWithInput (test := fun (q : List Nat × List Nat) n => q.2.contains n)
    (fst V V) (contains (fst I N).snd' (snd I N))
  let separate := (bool_not.comp touching).comp (vars.prod sourceVars)
  exact bool_and' checked (bool_and' cover separate)

theorem run_poly : ComputableInPolyTime run Q O :=
  (valid_poly.comp (fst E R)).ite (decideTasks_poly.comp jobs_poly) (const none)

theorem sensitiveOn_poly : ComputableInPolyTime (fun q : Pins × Gated => sensitive q.1 q.2)
    (encPair R G) B := sensitive_poly

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone
