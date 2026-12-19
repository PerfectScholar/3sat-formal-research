import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCoverSolver
import ResidualChoiceFrontierMajorityValueSplitTerminalCutNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options

open SignedSharing (Form Triple encForm encTriple)
open Merge (Edges)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev P := encPair E E
private abbrev L := encList P
private abbrev G := encList E
private abbrev F := encForm
private abbrev T := encTriple
private abbrev Q := encPair F E
private abbrev X := encPair E T
private abbrev M := encPair G L
private abbrev D := encPair E M
private abbrev O := encOption G
private abbrev Y := encOption B
private abbrev W := encList B
private abbrev I := encPair D G
private abbrev J := encPair I W

private theorem alreadyTrue_poly :
    ComputableInPolyTime (fun p : Ports.Ends × Triple => alreadyTrue p.1 p.2) X B := by
  let ps := fst E T
  let r := snd E T
  have taut := bool_or' (beq r.fst' r.snd'.fst') (beq r.fst' r.snd'.snd')
  have side := edge_poly.comp r.snd'
  have pins := edge_poly.comp ps
  exact bool_or' taut (beq side pins)

private theorem options_poly :
    ComputableInPolyTime (fun p : Ports.Ends × Triple => options p.1 p.2) X P := by
  let r := snd E T
  have pins := edge_poly.comp (fst E T)
  have a := edge_poly.comp (r.fst'.prod r.snd'.fst')
  have b := edge_poly.comp (r.fst'.prod r.snd'.snd')
  exact (beq a pins).ite (b.prod b) ((beq b pins).ite (a.prod a) (a.prod b))

private theorem obligations_poly : ComputableInPolyTime obligations Q L := by
  let q := fst Q T
  let r := snd Q T
  have absent := bool_not.comp (alreadyTrue_poly.comp (q.snd'.prod r))
  have rows := filterWithInput (test := fun (q : Query) r => !alreadyTrue q.2 r) (fst F E) absent
  have build := options_poly.comp (q.snd'.prod r)
  exact mapWithInput (f := fun (q : Query) r => options q.2 r) rows build

private theorem mandatory_poly : ComputableInPolyTime mandatory L G := by
  let a := fst E E
  have unit := filter (beq a (snd E E))
  exact (AutarkyProfile.dedup_poly E).comp ((map a).comp unit)

private theorem residual_poly :
    ComputableInPolyTime (fun v : Clauses × Edges => residual v.1 v.2) (encPair L G) L := by
  let fixed := (fst (encPair L G) P).snd'
  let c := snd (encPair L G) P
  have openRow := bool_not.comp (bool_or' (contains fixed c.fst') (contains fixed c.snd'))
  have certified : ComputableInPolyTime (fun p : (Clauses × Edges) × Clause =>
      !(p.1.2.contains p.2.1 || p.1.2.contains p.2.2)) (encPair (encPair L G) P) B :=
    openRow.of_enc_eq (fun _ => rfl)
  exact filterWithInput (test := fun (v : Clauses × Edges) c => !(v.2.contains c.1 || v.2.contains c.2))
    (fst L G) certified

theorem prepare_poly : ComputableInPolyTime prepare Q M := by
  have finish := (snd L G).prod residual_poly
  exact (finish.comp ((id'.prod mandatory_poly).comp obligations_poly)).of_enc_eq (fun _ => rfl)

private theorem without_poly :
    ComputableInPolyTime (fun p : Clauses × Link => without p.2 p.1) (encPair L E) L := by
  let key := (fst (encPair L E) P).snd'
  let c := snd (encPair L E) P
  have check := bool_and' (bne c.fst' key) (bne c.snd' key)
  exact filterWithInput (test := fun (v : Clauses × Link) c => c.1 != v.2 && c.2 != v.2)
    (fst L E) check

private theorem prependOption_poly :
    ComputableInPolyTime (fun p : Link × Option Edges => p.2.map (p.1 :: ·)) (encPair E O) O := by
  let key := (fst (encPair E O) G).fst'
  let rest := snd (encPair E O) G
  have present := (optionSome G).comp (cons' key rest)
  have run := optionElimWithInput (body := fun (p : Link × Option Edges) xs => some (p.1 :: xs))
    (snd E O) (const none) present
  exact run.of_enc_eq (fun p => by cases p.2 <;> rfl)

theorem findCover_poly (cap : Nat) : ComputableInPolyTime (findCover cap) L O := by
  have empty : ComputableInPolyTime (List.isEmpty : Clauses → Bool) L B := by fun_prop
  induction cap with
  | zero => exact empty.ite (const (some [])) (const none)
  | succ cap ih =>
    let ctx := encPair L E
    have pickOne : ComputableInPolyTime
        (fun p : Clauses × Link => (findCover cap (without p.2 p.1)).map (p.2 :: ·)) ctx O :=
      prependOption_poly.comp ((snd L E).prod (ih.comp without_poly))
    have first := (headD (encA := P) (encL := L) fallback)
    have left := pickOne.comp (id'.prod first.fst')
    have right := pickOne.comp (id'.prod first.snd')
    have branch := optionElimWithInput (body := fun (_ : Clauses) xs => some xs)
      left right ((optionSome G).comp (snd L G))
    refine (empty.ite (const (some [])) branch).of_enc_eq ?_
    intro cs
    cases cs with
    | nil => rfl
    | cons c tail =>
      cases h : findCover cap (without c.1 (c::tail)) <;>
        simp [findCover,Function.comp_apply,h,Option.or]

private theorem masks_poly (cap : Nat) : ComputableInPolyTime (masks cap) G (encList W) :=
  listGetDWithInput (const (wordTable cap)) (length_list E) []

private theorem active_poly :
    ComputableInPolyTime (fun p : Edges × List Bool => active p.1 p.2) (encPair G W) G := by
  let V := encPair E B
  have on : ComputableInPolyTime Prod.snd V B := snd E B
  exact (map (fst E B)).comp ((filter on).comp (zip E B))

private theorem pick_poly :
    ComputableInPolyTime (fun p : (Edges × Edges) × Clause => pick p.1.1 p.1.2 p.2)
      (encPair (encPair G G) P) E := by
  let sets := fst (encPair G G) P
  let c := snd (encPair G G) P
  let a := c.fst'
  let b := c.snd'
  exact (contains sets.snd' a).ite a
    ((contains sets.snd' b).ite b ((contains sets.fst' a).ite b a))

private theorem emitted_poly :
    ComputableInPolyTime (fun v : (Data × Edges) × List Bool => emitted v.1.1 v.1.2 v.2) J G := by
  let hdr := fst I W
  let word := snd I W
  have selected := active_poly.comp (hdr.snd'.prod word)
  have packed := hdr.prod selected
  let ctx := encPair I G
  let state := fst ctx P
  let clause := snd ctx P
  have choose := pick_poly.comp ((state.fst'.snd'.prod state.snd').prod clause)
  have rows := mapWithInput (f := fun (v : (Data × Edges) × Edges) c => pick v.1.2 v.2 c)
    (fst I G).fst'.snd'.snd' choose
  let initial := (fst I G).fst'.snd'.fst'
  have after := listAppend' (snd I G) rows
  exact (listAppend' initial after).comp packed

section
attribute [local irreducible] emitted Merge.connected

private theorem test_poly :
    ComputableInPolyTime (fun p : (Data × Edges) × List Bool => test p.1.1 p.1.2 p.2) J B := by
  let pins := (fst I W).fst'.fst'
  have data : ComputableInPolyTime (fun p : (Data × Edges) × List Bool =>
      (emitted p.1.1 p.1.2 p.2,p.1.1.1)) J (encPair G E) := emitted_poly.prod pins
  exact (bool_not.comp (Merge.connected_poly.comp data)).of_enc_eq (fun _ => rfl)

end

theorem useCover_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Data × Edges => useCover cap p.1 p.2) I B := by
  exact anyWithInput (test := fun (p : Data × Edges) w => test p.1 p.2 w)
    ((masks_poly cap).comp (snd D G)) test_poly

theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) D Y := by
  let body := snd E M
  have conflict := Merge.connected_poly.comp (body.fst'.prod (fst E M))
  have cover := (findCover_poly cap).comp body.snd'
  have evaluate := (optionSome B).comp (useCover_poly cap)
  have lookup := optionElimWithInput (body := fun (d : Data) c => some (useCover cap d c))
    cover (const none) evaluate
  refine (conflict.ite (const (some false)) lookup).of_enc_eq ?_
  intro d
  by_cases hit : Merge.connected d.2.1 d.1.1 d.1.2 = true
  · simp [attempt,hit]
  · cases coverCase : findCover cap d.2.2 <;> simp [attempt,hit,Function.comp_apply,coverCase]

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q Y :=
  (attempt_poly cap).comp ((snd F E).prod prepare_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options
