import ResidualSignedChoiceHallOptionalSeparatorScan

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OptionalSeparator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairSaturation (menu)

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev V := encList N
private abbrev M := encPair V V
private abbrev Ms := encList M
private abbrev P := encSignQuery
private abbrev Ps := encList P
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev L := BatchBinary.encLit
private abbrev Ls := encList L
private abbrev A := encPair P N
private abbrev J := encPair M U
private abbrev Js := encList J

private theorem pending_poly : ComputableInPolyTime (fun q : SignQuery => q.2.1) P V :=
  (snd V (encPair V Ms)).fst'

private theorem rows_poly : ComputableInPolyTime (fun q : SignQuery => q.2.2) P Ms :=
  (snd V (encPair V Ms)).snd'

theorem wipe_poly : ComputableInPolyTime (fun p : Nat × List Nat => wipe p.1 p.2) (encPair N V) V := by
  let args := encPair N V
  let k := (fst args N).fst'
  let x := snd args N
  exact filterWithInput (test := fun (p : Nat × List Nat) x => x != p.1)
    (snd N V) (bool_not.comp (beq x k))

theorem clear_poly : ComputableInPolyTime (fun p : SignQuery × Nat => clear p.1 p.2) A P := by
  let q := fst P N
  let slot := snd P N
  let k := (fst A M).snd'
  let row := snd A M
  have wiped := (wipe_poly.comp (k.prod row.fst')).prod (wipe_poly.comp (k.prod row.snd'))
  have localMenus := mapWithInput (f := fun (p : SignQuery × Nat) row => wipeMenus p.2 row)
    (rows_poly.comp q) wiped
  exact (wipe_poly.comp (slot.prod q.fst')).prod ((pending_poly.comp q).prod localMenus)

private theorem remaining_poly : ComputableInPolyTime (fun p : List Menus × Nat => remaining p.1 p.2)
    (encPair Ms N) Js := by
  let args := encPair Ms N
  have atIndex := unary_to_binary.comp (snd args J).snd'
  have deleted := (fst args J).snd'
  exact filterWithInput (test := fun (p : List Menus × Nat) cell => cell.2 != p.2)
    ((zipIdx M).comp (fst Ms N)) (bool_not.comp (beq atIndex deleted))

theorem withOwner_poly : ComputableInPolyTime (fun p : (SignQuery × SignQuery) × Literal Nat =>
    withOwner p.1.1 p.1.2 p.2) (encPair (encPair P P) L) P := by
  let args := encPair (encPair P P) L
  let original := (fst (encPair P P) L).fst'
  let erased := (fst (encPair P P) L).snd'
  let owner := snd (encPair P P) L
  have offered := PairSaturation.menu_poly.comp (original.prod owner)
  have reduced := filterWithInput (test := fun (p : (SignQuery × SignQuery) × Literal Nat) k =>
    !(menu p.1.1 p.2).contains k) (pending_poly.comp erased)
    (bool_not.comp (contains (offered.comp (fst args N)) (snd args N)))
  have kept := remaining_poly.comp ((rows_poly.comp erased).prod owner.fst')
  exact erased.fst'.prod (reduced.prod ((map (fst M U)).comp kept))

theorem ownerTrials_poly : ComputableInPolyTime (fun p : SignQuery × Nat => ownerTrials p.1 p.2) A Ls := by
  let input := encPair A L
  let q := (fst A L).fst'
  let slot := (fst A L).snd'
  have offered := PairSaturation.menu_poly.comp (q.prod (snd A L))
  exact filterWithInput (test := fun (p : SignQuery × Nat) l => (menu p.1 l).contains p.2)
    (PairSaturation.alphabet_poly.comp (fst P N)) (contains offered slot)

theorem trials_poly : ComputableInPolyTime (fun p : SignQuery × Nat => trials p.1 p.2) A Ps := by
  let input := encPair (encPair P P) Ls
  have plan := ((fst P N).prod clear_poly).prod ownerTrials_poly
  let args := (fst input L).fst'.prod (snd input L)
  have appendBranches := mapWithInput (f := fun (p : (SignQuery × SignQuery) × List (Literal Nat)) l =>
    withOwner p.1.1 p.1.2 l) (snd (encPair P P) Ls) (withOwner_poly.comp args)
  exact cons' clear_poly (appendBranches.comp plan)

theorem settleOr_poly : ComputableInPolyTime settleOr Os O := by
  have solved := contains (id' (encIn := Os)) (const (some true))
  have failed := allWithInput (test := fun (_ : List (Option Bool)) b => b == some false)
    (id' (encIn := Os)) (beq (snd Os O) (const (some false)))
  exact solved.ite (const (some true)) (failed.ite (const (some false)) (const none))

private theorem empty_poly : ComputableInPolyTime List.isEmpty V B :=
  (beq (id' (encIn := V)) (const [])).of_enc_eq (fun xs => by cases xs <;> rfl)

theorem rejectEmpty_poly : ComputableInPolyTime rejectEmpty P B := by
  let row := snd P M
  exact anyWithInput (test := fun (_ : SignQuery) p => p.1.isEmpty && p.2.isEmpty) rows_poly
    (bool_and' (empty_poly.comp row.fst') (empty_poly.comp row.snd'))

theorem decideBranch_poly : ComputableInPolyTime decideBranch P O :=
  rejectEmpty_poly.ite (const (some false)) DeficitComponents.run_poly

theorem solveAt_poly : ComputableInPolyTime (fun p : SignQuery × Nat => solveAt p.1 p.2) A O := by
  have reserved := contains (pending_poly.comp (fst P N)) (snd P N)
  exact reserved.ite (const none) (settleOr_poly.comp ((map decideBranch_poly).comp trials_poly))

theorem allSlots_poly : ComputableInPolyTime allSlots P V := by
  let row := snd P M
  exact flatMapWithInput (f := fun (_ : SignQuery) row => row.1 ++ row.2) rows_poly
    (listAppend' row.fst' row.snd')

theorem sharedCheck_poly : ComputableInPolyTime (fun p : SignQuery × Nat => sharedCheck p.1 p.2) A B := by
  let slot := (fst A M).snd'
  let row := snd A M
  have used := filterWithInput (test := fun (p : SignQuery × Nat) row => row.1.contains p.2 || row.2.contains p.2)
    (rows_poly.comp (fst P N)) (bool_or' (contains row.fst' slot) (contains row.snd' slot))
  exact unary_le' (const 2) ((length_list M).comp used)

theorem separators_poly : ComputableInPolyTime separators P V := by
  have distinct := (AutarkyProfile.dedup_poly N).comp allSlots_poly
  have optional := bool_not.comp (contains (pending_poly.comp (fst P N)) (snd P N))
  exact filterWithInput (test := fun (q : SignQuery) k => !(q.2.1.contains k) && sharedCheck q k)
    distinct (bool_and' optional sharedCheck_poly)

theorem settleSame_poly : ComputableInPolyTime settleSame Os O := by
  have first := findWithInput (test := fun (_ : List (Option Bool)) b => b.isSome) id'
    (optionIsSome (snd Os O))
  exact optionGetDWithInput first (const (encOut := O) none)

theorem run_poly : ComputableInPolyTime run P O := by
  have splitResults := mapWithInput (f := solveAt) separators_poly solveAt_poly
  exact (optionIsSome decideBranch_poly).ite decideBranch_poly (settleSame_poly.comp splitResults)

def separatorAccepts : SignQuery :=
  ([0,1,2,3,4],[0,1,2,3],[([0,4],[0,4]),([1,2],[1,3]),([2,3],[1,4])])

def separatorRejects : SignQuery :=
  ([0,1,2,3,4],[0,1,2,3],[([0,4],[0,4]),([1,2],[1,3]),([1],[1,4])])

theorem same_slot_opposite_answers :
    decideBranch separatorAccepts = none ∧ decideBranch separatorRejects = none ∧
    separators separatorAccepts = [4] ∧ separators separatorRejects = [4] ∧
    run separatorAccepts = some true ∧ run separatorRejects = some false := by
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OptionalSeparator
