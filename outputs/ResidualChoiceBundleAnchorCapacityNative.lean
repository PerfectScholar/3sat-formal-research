import ResidualChoiceBundleAnchorCapacity
import ResidualChoiceBundleOrdinalCapacityNative
import ResidualSemanticSupportChoiceMatchingNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Interface (Cell)
open SemanticSupport.ChoiceMatching (Lists Choice decideMatch decideMatch_poly)

private abbrev G := encPair encUnary (encOption encUnary)
private abbrev C := encSum encNat encVertex
private abbrev B := encList C
private abbrev M := encList B
private abbrev A := encPair G M
private abbrev O := encPair G B
private abbrev LS := encList (encPair O O)
private abbrev F := encFamily
private abbrev X := encPair B B
private abbrev XS := encList X
private abbrev R := encPair G XS
private abbrev RS := encList R
private abbrev E := encPair O B
private abbrev ES := encList E
private abbrev LA := encPair LS A
private abbrev LAA := encPair LA A
private abbrev LAF := encPair LA F
private abbrev Token := encPair encUnary (encPair encNat encBool)
private abbrev MatchingRows := encList (encList Token)
private abbrev Boards := encList encBoard

private theorem sole_poly : ComputableInPolyTime sole? M (encOption B) := by
  have same := beq (length_list B) (const (encOut := encUnary) 1)
  exact same.ite (ComputableInPolyTime.head? B) (const none)

theorem label_poly :
    ComputableInPolyTime (fun p : (Links × Cell) × Offer => label p.1.1 p.1.2 p.2)
      (encPair LA O) (encOption B) := by
  let input := encPair LA O
  let p := fst LA O
  let a := snd LA O
  have same := beq a.fst' p.snd'.fst'
  have direct := (contains p.snd'.snd' a.snd').ite ((optionSome B).comp a.snd') (const none)
  let env := fst input B
  let rep := snd input B
  have test := bool_not.comp (contains env.fst'.fst' (env.snd'.prod (env.fst'.snd'.fst'.prod rep)))
  have shortlist := filterWithInput (test := fun (e : (Links × Cell) × Offer) b =>
    !e.1.1.contains (e.2,(e.1.2.1,b))) p.snd'.snd' test
  exact same.ite direct (sole_poly.comp shortlist)

theorem labeledMenu_poly :
    ComputableInPolyTime (fun p : (Links × Cell) × Cell => labeledMenu p.1.1 p.1.2 p.2) LAA XS := by
  let pr := fst LAA B
  let b := snd LAA B
  have get := label_poly.comp (pr.fst'.prod (pr.snd'.fst'.prod b))
  let callback := encPair LAA B
  have recorded := cons' ((fst callback B).snd'.prod (snd callback B)) (const (encOut := XS) [])
  have one := get.optionElimWithInput
    (body := fun (p : ((Links × Cell) × Cell) × Bundle) c => [(p.2,c)])
    (const (encOut := XS) []) recorded
  have one' : ComputableInPolyTime (fun a : ((Links × Cell) × Cell) × Bundle =>
      ((label a.1.1.1 a.1.1.2 (a.1.2.1,a.2)).map (a.2,·)).toList) (encPair LAA B) XS :=
    one.of_enc_eq (fun a => by
      simp only [Function.comp_apply]
      cases label a.1.1.1 a.1.1.2 (a.1.2.1,a.2) <;> rfl)
  have out := flatMapWithInput
    (f := fun (p : (Links × Cell) × Cell) b => ((label p.1.1 p.1.2 (p.2.1,b)).map (b,·)).toList)
    (snd LA A).snd' one'
  exact out.of_enc_eq (fun _ => by simp [labeledMenu,List.filterMap_eq_flatMap_toList])

theorem projectRow_poly :
    ComputableInPolyTime (fun p : (Links × Cell) × Cell => projectRow p.1.1 p.1.2 p.2)
      LAA (encOption R) := by
  let cell := snd LA A
  have all := beq ((length_list X).comp labeledMenu_poly) ((length_list B).comp cell.snd')
  exact all.ite ((optionSome R).comp (cell.fst'.prod labeledMenu_poly)) (const none)

theorem project_poly :
    ComputableInPolyTime (fun p : (Links × Cell) × Family => project p.1.1 p.1.2 p.2) LAF RS := by
  let input := encPair LAF A
  let p := fst LAF A
  let a := snd LAF A
  have mapped := projectRow_poly.comp (p.fst'.prod a)
  have one := mapped.optionElimWithInput (body := fun (_ : ((Links × Cell) × Family) × Cell) r => [r])
    (const (encOut := RS) []) (cons' (snd input R) (const (encOut := RS) []))
  have one' : ComputableInPolyTime (fun a : ((Links × Cell) × Family) × Cell =>
      (projectRow a.1.1.1 a.1.1.2 a.2).toList) input RS :=
    one.of_enc_eq (fun a => by
      simp only [Function.comp_apply]
      cases projectRow a.1.1.1 a.1.1.2 a.2 <;> rfl)
  have out := flatMapWithInput (f := fun (p : (Links × Cell) × Family) a => (projectRow p.1.1 p.1.2 a).toList)
    (snd LA F) one'
  exact out.of_enc_eq (fun _ => by simp [project,List.filterMap_eq_flatMap_toList])

private theorem entries_poly : ComputableInPolyTime entries RS ES := by
  let input := encPair RS R
  let p := fst input X
  let x := snd input X
  have localEntries := mapWithInput (f := fun (p : List Row × Row) x => ((p.2.1,x.1),x.2))
    (snd RS R).snd' ((p.snd'.fst'.prod x.fst').prod x.snd')
  exact flatMapWithInput
    (f := fun (_ : List Row) a => a.2.map (fun p => ((a.1,p.1),p.2))) id' localEntries

theorem safe_poly : ComputableInPolyTime (fun p : Links × List Row => safe p.1 p.2) (encPair LS RS) encBool := by
  let input := encPair LS RS
  have entries := entries_poly.comp (snd LS RS)
  let env := encPair input E
  let p := fst env E
  let b := snd env E
  have same := beq p.snd'.fst'.fst' b.fst'.fst'
  have unequal := bool_not.comp (beq p.snd'.snd' b.snd')
  have unavailable := bool_not.comp (contains p.fst'.fst' (p.snd'.fst'.prod b.fst'))
  have each := allWith
    (test := fun p : ((Links × List Row) × Entry) × Entry => safePair p.1.1.1 p.1.2 p.2)
    (bool_or' (bool_or' same unequal) unavailable) id' (entries.comp (fst input E))
  exact allWith (test := fun p : (Links × List Row) × Entry =>
      (Anchor.entries p.1.2).all (safePair p.1.1 p.2)) each id' entries

theorem matching_poly :
    ComputableInPolyTime (fun p : List Bundle × List Row => matching p.1 p.2)
      (encPair M RS) MatchingRows := by
  let ctx := encPair M RS
  let env := encPair ctx R
  let p := fst env X
  let b := snd env X
  have value := unary_to_binary.comp (idxOfWithInput p.fst'.fst' b.snd')
  have token : ComputableInPolyTime
      (fun x : ((List Bundle × List Row) × Row) × Labeled => code x.1.1.1 x.2.2)
      (encPair env X) Token := by
    have built := (const (encOut := encUnary) 0).prod (value.prod (const (encOut := encBool) false))
    exact built.of_enc_eq (fun x => by
      simp only [code,Function.comp_apply]
      apply congrArg (fun n : Nat => Token (0,n,false))
      simp only [List.idxOf]
      apply congrArg (fun p : Bundle → Bool => x.1.1.1.findIdx p)
      funext b
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]))
  have row := mapWithInput (f := fun (p : (List Bundle × List Row) × Row) (x : Labeled) => code p.1.1 x.2)
    (snd ctx R).snd' token
  have out := mapWithInput
    (f := fun (p : List Bundle × List Row) a => a.2.map (fun x => code p.1 x.2)) (snd M RS) row
  exact out.of_enc_eq (fun p => by simp [matching,labels,Function.comp_def])

theorem attempt_poly :
    ComputableInPolyTime (fun p : (Links × Cell) × Family => attempt p.1.1 p.1.2 p.2) LAF encBool := by
  let base := fst LA F
  have keys := (ComputableInPolyTime.map (fst G XS)).comp project_poly
  have lengthKeys := (length_list G).comp keys
  have dedup := ((length_list G).comp (AutarkyProfile.dedup_poly G)).comp keys
  have distinct := beq dedup lengthKeys
  have valid := safe_poly.comp (base.fst'.prod project_poly)
  have board := matching_poly.comp (base.snd'.snd'.prod project_poly)
  exact bool_and' (bool_and' distinct valid) (bool_not.comp (decideMatch_poly.comp board))

set_option maxHeartbeats 1400000 in
theorem probe_poly : ComputableInPolyTime (fun p : Board × Cell => probe p.1 p.2)
    (encPair encBoard A) encBool := by
  let p := fst encBoard A
  let a := snd encBoard A
  have width := (length_list B).comp a.snd'
  have scope := Ordinal.widthCells_poly.comp (p.fst'.prod width)
  have env := p.snd'.prod a
  exact bool_or' (attempt_poly.comp (env.prod scope)) (attempt_poly.comp (env.prod p.fst'))

theorem reject_poly : ComputableInPolyTime reject encBoard encBool :=
  anyWithInput (test := fun (p : Board) a => probe p a) (fst F LS) probe_poly

def rejectThreeSAT (f : CNF Nat) : Bool :=
  (prepare (family (HallProbe.Induced.fromThreeSAT f))).any reject

theorem rejectThreeSAT_sound {f : CNF Nat} (no : rejectThreeSAT f = true) : f ∉ ThreeSAT := by
  obtain ⟨board,listed,found⟩ := List.any_eq_true.mp no
  intro yes
  exact reject_sound found ((fromThreeSAT_prepare_exact f).mp yes board listed)

set_option maxHeartbeats 1400000 in
theorem rejectThreeSAT_poly : ComputableInPolyTime rejectThreeSAT encCNF encBool := by
  have test : ComputableInPolyTime (fun boards : List Board => boards.any reject) Boards encBool :=
    anyWithInput (test := fun (_ : List Board) b => reject b) id' (reject_poly.comp (snd Boards encBoard))
  exact ComputableInPolyTime.comp' (f := fun boards => boards.any reject)
    (g := fun f : CNF Nat => prepare (family (HallProbe.Induced.fromThreeSAT f))) test fromThreeSAT_prepare_poly

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor
