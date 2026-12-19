import ResidualChoiceBundleOrdinalCapacity
import ResidualChoiceBundlePairClosureNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Ordinal

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Interface (Cell)

private abbrev G := encPair encUnary (encOption encUnary)
private abbrev C := encSum encNat encVertex
private abbrev B := encList C
private abbrev M := encList B
private abbrev A := encPair G M
private abbrev F := encFamily
private abbrev O := encPair G B
private abbrev K := encUnary
private abbrev N := encPair O K
private abbrev NS := encList N
private abbrev L := encPair O O
private abbrev LS := encList L
private abbrev R := encPair L A
private abbrev RS := encList R
private abbrev FK := encPair F K
private abbrev LB := encPair LS encBool
private abbrev Args := encPair (encPair FK LS) encBool
private abbrev Boards := encList encBoard

theorem widthCells_poly : ComputableInPolyTime (fun p : Family × Nat => widthCells p.1 p.2) FK F := by
  let ctx := fst FK A
  have size : ComputableInPolyTime (fun p : (Family × Nat) × Cell => p.2.2.length)
      (encPair FK A) K := by fun_prop
  exact filterWithInput (test := fun (p : Family × Nat) a => a.2.length == p.2) (fst F K)
    (beq size ctx.snd')

theorem numberCell_poly : ComputableInPolyTime numberCell A NS := by
  let item := encPair B K
  let a := fst A item
  let p := snd A item
  have tagged := (zipIdx B).comp (snd G M)
  exact mapWithInput (f := fun (a : Cell) (p : Bundle × Nat) => ((a.1,p.1),p.2))
    tagged ((a.fst'.prod p.fst').prod p.snd')

theorem numbered_poly : ComputableInPolyTime numbered F NS :=
  flatMapWithInput (f := fun (_ : Family) a => numberCell a) id'
    (numberCell_poly.comp (snd F A))

private theorem checkPair_poly : ComputableInPolyTime
    (fun p : ((Links × Bool) × Numbered) × Numbered => checkPair p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair LB N) N) encBool := by
  let p := fst (encPair LB N) N
  let b := snd (encPair LB N) N
  have distinctIndex := bool_not.comp (beq p.snd'.snd' b.snd')
  have sameGroup := beq p.snd'.fst'.fst' b.fst'.fst'
  have includes := contains p.fst'.fst' (p.snd'.fst'.prod b.fst')
  have flag := beq includes p.fst'.snd'
  exact bool_or' (bool_or' distinctIndex sameGroup) flag

theorem restrict_poly :
    ComputableInPolyTime (fun p : ((Family × Nat) × Links) × Bool =>
      restrict p.1.1.1 p.1.1.2 p.1.2 p.2) Args encBool := by
  let ctx := fst (encPair FK LS) encBool
  let active := widthCells_poly.comp ctx.fst'
  have keys := (ComputableInPolyTime.map (fst G M)).comp active
  have dedup := (AutarkyProfile.dedup_poly G).comp keys
  have size : ComputableInPolyTime (fun l : List Group => l.length) (encList G) K := by fun_prop
  have over := unary_lt' ctx.fst'.snd' (size.comp dedup)
  have entries := numbered_poly.comp active
  let env := encPair Args N
  let p := fst env N
  let b := snd env N
  let ctxAt := p.fst'
  have check := checkPair_poly.comp (((ctxAt.fst'.snd'.prod ctxAt.snd').prod p.snd').prod b)
  have everyB := allWith
    (test := fun p : ((((Family × Nat) × Links) × Bool) × Numbered) × Numbered =>
      checkPair p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    check id' (entries.comp (fst Args N))
  have everyA := allWith
    (test := fun p : (((Family × Nat) × Links) × Bool) × Numbered =>
      (numbered (widthCells p.1.1.1.1 p.1.1.1.2)).all (checkPair p.1.1.2 p.1.2 p.2))
    everyB id' entries
  exact bool_and' over everyA

theorem reject_poly : ComputableInPolyTime (fun p : Board × Nat => reject p.2 p.1)
    (encPair encBoard K) encBool := by
  let p := fst encBoard K
  let k := snd encBoard K
  exact restrict_poly.comp (((p.fst'.prod k).prod p.snd').prod (const false))

theorem rejectAny_poly : ComputableInPolyTime rejectAny encBoard encBool := by
  have widths : ComputableInPolyTime (fun a : Cell => a.2.length) A K := by fun_prop
  have scan := (ComputableInPolyTime.map widths).comp (fst F LS)
  exact anyWithInput (test := fun (board : Board) k => reject k board) scan reject_poly

private theorem unavailable_poly :
    ComputableInPolyTime (fun p : Links × Link => directlyUnavailable p.1 p.2)
      (encPair LS L) encBool := by
  let e := snd LS L
  have same := beq e.fst'.fst' e.snd'.fst'
  have compat := Support.compatible_poly.comp (e.fst'.snd'.prod e.snd'.snd')
  have seen := contains (fst LS L) e
  exact bool_or' (bool_or' same (bool_not.comp compat)) seen

private theorem rule_poly :
    ComputableInPolyTime (fun p : (Family × Links) × Rule => validRule p.1.1 p.1.2 p.2)
      (encPair (encPair F LS) R) encBool := by
  let input := encPair (encPair F LS) R
  let base := fst (encPair F LS) R
  let r := snd (encPair F LS) R
  have find := contains base.fst' r.snd'
  have differentA := bool_not.comp (beq r.snd'.fst' r.fst'.fst'.fst')
  have differentB := bool_not.comp (beq r.snd'.fst' r.fst'.snd'.fst')
  let ctx := fst input O
  let b := snd input O
  have left := unavailable_poly.comp (ctx.fst'.snd'.prod (ctx.snd'.fst'.fst'.prod b))
  have right := unavailable_poly.comp (ctx.fst'.snd'.prod (ctx.snd'.fst'.snd'.prod b))
  have all := allWith
    (test := fun p : ((Family × Links) × Rule) × Offer =>
      directlyUnavailable p.1.1.2 (p.1.2.1.1,p.2) || directlyUnavailable p.1.1.2 (p.1.2.1.2,p.2))
    (bool_or' left right) id' (offers_poly.comp r.snd')
  exact bool_and' (bool_and' (bool_and' find differentA) differentB) all

theorem checkTrace_poly : ComputableInPolyTime (fun p : Family × List Rule => checkTrace p.1 p.2)
    (encPair F RS) encBool := by
  let input := encPair F RS
  let RK := encPair R K
  let args := fst input RK
  let item := snd input RK
  have earlier := (takeUnary R).comp (args.snd'.prod item.snd')
  have seen := (ComputableInPolyTime.map (fst L A)).comp earlier
  have check := rule_poly.comp ((args.fst'.prod seen).prod item.fst')
  exact allWith (test := fun p : (Family × List Rule) × (Rule × Nat) =>
      validRule p.1.1 ((p.1.2.take p.2.2).map Prod.fst) p.2.1)
    check id' ((zipIdx R).comp (snd F RS))

def rejectThreeSAT (f : CNF Nat) : Bool :=
  (prepare (family (HallProbe.Induced.fromThreeSAT f))).any rejectAny

theorem rejectThreeSAT_sound {f : CNF Nat} (rejects : rejectThreeSAT f = true) : f ∉ ThreeSAT := by
  obtain ⟨board,listed,reason⟩ := List.any_eq_true.mp rejects
  intro sat
  exact rejectAny_sound reason ((fromThreeSAT_prepare_exact f).mp sat board listed)

set_option maxHeartbeats 1200000 in
theorem rejectThreeSAT_poly : ComputableInPolyTime rejectThreeSAT encCNF encBool := by
  have test : ComputableInPolyTime (fun boards : List Board => boards.any rejectAny) Boards encBool :=
    anyWithInput (test := fun (_ : List Board) board => rejectAny board) id'
      (rejectAny_poly.comp (snd Boards encBoard))
  exact ComputableInPolyTime.comp' (f := fun boards => boards.any rejectAny)
    (g := fun f : CNF Nat => prepare (family (HallProbe.Induced.fromThreeSAT f)))
    test fromThreeSAT_prepare_poly

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Ordinal
