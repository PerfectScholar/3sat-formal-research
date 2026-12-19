import ResidualScopeGuardImplicationChains
import ResidualScopeGuardImplicationTableNative
import ResidualScopeGuardResolutionChainsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationChains

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (Lit)
open GuardAnchorSelector (Pair Table)
open GuardMatchingQuotient (Aliases expand)
open GuardMatchingTwoChains (Sides)
open GuardImplicationTable (Oracle)

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev A := encList (encPair N L)
private abbrev O := GuardImplicationTable.encOracle
private abbrev H := encOption B
private abbrev I := encPair O V
private abbrev P := encPair I A
private abbrev S := encPair R R
private abbrev PN := encPair N N
private abbrev LL := encPair L L
private abbrev E := encPair PN H
private abbrev T := encList E
private abbrev K := encPair O R

set_option maxHeartbeats 850000

private theorem comparable_poly : ComputableInPolyTime (fun p : Oracle × (Lit × Lit) => comparable p.1 p.2.1 p.2.2)
    (encPair O LL) B := by
  let p := snd O LL
  have swap := (fst O LL).prod (p.snd'.prod p.fst')
  exact bool_or' GuardImplicationTable.precedes_poly (GuardImplicationTable.precedes_poly.comp swap)

private theorem fixed_poly : ComputableInPolyTime (fun p : Oracle × Nat => fixed p.1 p.2) (encPair O N) B := by
  let v := snd O N
  exact comparable_poly.comp ((fst O N).prod ((v.prod (const true)).prod (v.prod (const false))))

private theorem tag_poly : ComputableInPolyTime (fun p : Oracle × Pair => tag p.1 p.2.1 p.2.2) (encPair O PN) H := by
  let uv := snd O PN
  have ask (s : Bool) := comparable_poly.comp ((fst O PN).prod ((uv.fst'.prod (const true)).prod (uv.snd'.prod (const s))))
  exact (ask true).ite (const (some true)) ((ask false).ite (const (some false)) (const none))

private theorem table_poly : ComputableInPolyTime table I T := by
  let P := encPair I N
  let outer := fst P N
  let uv := outer.snd'.prod (snd P N)
  have label := tag_poly.comp (outer.fst'.fst'.prod uv)
  have row := mapWithInput (f := fun (p : Input × Nat) v => ((p.2,v),tag p.1.1 p.2 v)) (fst I N).snd' (uv.prod label)
  exact flatMapWithInput (f := fun (p : Input) u => p.2.map fun v => ((u,v),tag p.1 u v)) (snd O V) row

theorem prepare_poly : ComputableInPolyTime prepare I (encPair V T) := by
  let test := (fst I N).fst'.prod (snd I N)
  have freePoly := filterWithInput (test := fun (p : Input) v => !fixed p.1 v) (snd O V)
    (bool_not.comp (fixed_poly.comp test))
  exact ((snd O V).prod table_poly).comp ((fst O V).prod freePoly)

private theorem pools_poly : ComputableInPolyTime pools I P :=
  id'.prod (GuardMatchingQuotient.aliases_poly.comp (GuardMatchingQuotient.forbidden_poly.comp prepare_poly.snd'))

private theorem reference_poly : ComputableInPolyTime reference I (encOption N) := by
  let test := (fst I N).fst'.prod (snd I N)
  exact findWithInput (test := fun (p : Input) v => !fixed p.1 v) (snd O V) (bool_not.comp (fixed_poly.comp test))

private theorem sign_poly : ComputableInPolyTime (fun p : (Oracle × Option Nat) × Nat => sign p.1.1 p.1.2 p.2)
    (encPair (encPair O (encOption N)) N) B := by
  let J := encPair O (encOption N)
  let M := encPair J N
  let src := fst M N
  let v := src.snd'.prod (const (encOut := B) true)
  let u := (snd M N).prod (const (encOut := B) true)
  exact optionElimWithInput (body := fun (p : (Oracle × Option Nat) × Nat) u => comparable p.1.1 (u,true) (p.2,true))
    (fst J N).snd' (const true) (comparable_poly.comp (src.fst'.fst'.prod (u.prod v)))

private theorem orient_poly : ComputableInPolyTime orient I R := by
  have read := (snd (encPair O (encOption N)) N).prod sign_poly
  exact mapWith (f := fun (p : (Oracle × Option Nat) × Nat) => (p.2,sign p.1.1 p.1.2 p.2))
    read ((fst O V).prod reference_poly) (snd O V)

private theorem order_poly : ComputableInPolyTime order K R := by
  let X := encPair K L
  let x := fst X L
  have test := GuardImplicationTable.precedes_poly.comp (x.fst'.fst'.prod (x.snd'.prod (snd X L)))
  have eligible := filterWithInput (test := fun (q : (Oracle × Clause Nat) × Lit) r => GuardImplicationTable.precedes q.1.1 q.2 r)
    (fst K L).snd' test
  have ranks := (length_list L).comp eligible
  have rankedPoly := mapWithInput (f := fun (p : Oracle × Clause Nat) l => (l,rank p.1 p.2 l))
    (snd O R) ((snd K L).prod ranks)
  let E := encPair L U
  have cmp := unary_le' (snd (encPair K E) E).snd' (fst (encPair K E) E).snd'.snd'
  exact (map (fst L U)).comp (insertionSortWithInput (r := fun (_ : Oracle × Clause Nat) (l r : Lit × Nat) => r.2 ≤ l.2)
    rankedPoly cmp)

private theorem expand_poly (b : Bool) : ComputableInPolyTime (fun p : Aliases × Nat => expand p.1 (fun _ => b) p.2)
    (encPair A N) B := by
  let X := encPair A N
  have out := optionElimWithInput (body := fun (_ : Aliases × Nat) (l : Lit) => l.eval (fun _ => b))
    GuardMatchingQuotient.lookup_poly (const true) (beq (const b) (snd X L).snd')
  exact out.of_enc_eq (fun p => by cases h : GuardMatchingQuotient.lookup p.1 p.2 <;> simp [expand,h])

private theorem side_poly (b : Bool) : ComputableInPolyTime (side b) P R := by
  let params := fst I A
  have keep := (expand_poly b).comp ((fst P N).snd'.prod (snd P N))
  have names := filterWithInput (test := fun (p : Pool) v => expand p.2 (fun _ => b) v) params.snd' keep
  exact order_poly.comp (params.fst'.prod (orient_poly.comp (params.fst'.prod names)))

theorem sides_poly : ComputableInPolyTime sides I S := ((side_poly false).prod (side_poly true)).comp pools_poly

private theorem checkChain_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => checkChain p.1 p.2) K B := by
  let chain := snd O R
  have pairs := (zip L L).comp (chain.prod ((listTail L).comp chain))
  have lookup := GuardImplicationTable.precedes_poly.comp ((fst K LL).fst'.prod (snd K LL))
  exact allWithInput (test := fun (p : Oracle × Clause Nat) (l : Lit × Lit) => GuardImplicationTable.precedes p.1 l.1 l.2) pairs lookup

theorem solve_poly : ComputableInPolyTime solve C H := by
  let X := encPair C (encPair O S)
  let data := snd C (encPair O S)
  let src := data.fst'
  let chains := data.snd'
  have validate := bool_and' (checkChain_poly.comp (src.prod chains.fst')) (checkChain_poly.comp (src.prod chains.snd'))
  have scan := GuardMatchingTwoChains.scan_poly.comp ((fst C (encPair O S)).prod chains)
  have finishPoly : ComputableInPolyTime finish X H := validate.ite ((optionSome B).comp scan) (const none)
  have frame : ComputableInPolyTime GuardFactor.frame C C := filter (unary_le' (length_list L) (const 2))
  let ctx := encPair C I
  let oracle := snd C I
  have collect := (fst C I).prod (oracle.fst'.prod (sides_poly.comp oracle))
  have make : ComputableInPolyTime (fun f : CNF Nat => (f,(GuardImplicationTable.build (GuardFactor.frame f), f.distinctVars)))
      C ctx := id'.prod ((GuardImplicationTable.build_poly.comp frame).prod (CNF.computableInPolyTime_distinctVars N))
  exact finishPoly.comp (collect.comp make)

theorem solveLearning_poly : ComputableInPolyTime solveLearning C H := solve_poly.comp GuardResolutionChains.strengthen_poly

end CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationChains
