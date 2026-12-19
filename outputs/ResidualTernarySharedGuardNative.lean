import ResidualTernarySharedGuardEntry

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encCNF
private abbrev V := encList encNat
private abbrev Q := encPair (encPair encState V) encNat
private abbrev E := encPair Q encBool
private abbrev OF := encOption F
private abbrev Checks := encList OF
private abbrev OB := encOption encBlock
private abbrev O := encOption encBool

private theorem names_poly : ComputableInPolyTime Boundary.names encBlock V :=
  (CNF.computableInPolyTime_distinctVars encNat).comp (listAppend' (fst F F) (snd F F))

theorem baseNames_poly : ComputableInPolyTime baseNames Q V := by
  let st := (fst (encPair encState V) encNat).fst'
  exact cons' (snd (encPair encState V) encNat) ((CNF.computableInPolyTime_distinctVars encNat).comp st.fst')

theorem fixedNames_poly : ComputableInPolyTime fixedNames Q V :=
  listAppend' baseNames_poly (fst (encPair encState V) encNat).snd'

theorem held_poly : ComputableInPolyTime (fun p : Query × Block => held p.1 p.2) (encPair Q encBlock) V := by
  let ctx := encPair Q encBlock
  let blocks := (fst Q encBlock).fst'.fst'.snd'
  let test := bne (snd ctx encBlock) (fst ctx encBlock).snd'
  let other := filterWithInput (test := fun (p : Query × Block) b => b != p.2) blocks test
  exact listAppend' (fixedNames_poly.comp (fst Q encBlock)) (Boundary.bankNames_poly.comp other)

theorem border_poly : ComputableInPolyTime (fun p : Query × Block => border p.1 p.2) (encPair Q encBlock) V := by
  let ctx := encPair Q encBlock
  let scope := listAppend' (names_poly.comp (snd Q encBlock)) (baseNames_poly.comp (fst Q encBlock))
  let test := contains (held_poly.comp (fst ctx encNat)) (snd ctx encNat)
  exact filterWithInput (test := fun (p : Query × Block) v => (held p.1 p.2).contains v)
    ((AutarkyProfile.dedup_poly encNat).comp scope) test

theorem seed_poly : ComputableInPolyTime (fun p : Query × Bool => seed p.1 p.2) E F := by
  let q := fst Q encBool
  let lit := q.snd'.prod (snd Q encBool)
  let row := cons' lit (const ([] : Clause Nat))
  exact cons' row q.fst'.fst'.fst'

theorem inspect_poly : ComputableInPolyTime (fun p : (Query × Bool) × Block => inspect p.1.1 p.1.2 p.2)
    (encPair E encBlock) OF := by
  let left := fst E encBlock
  let b := snd E encBlock
  exact Wide.inspect_poly.comp (((seed_poly.comp left).prod b).prod (border_poly.comp (left.fst'.prod b)))

theorem checks_poly : ComputableInPolyTime (fun p : Query × Bool => checks p.1 p.2) E Checks :=
  mapWithInput (f := fun (p : Query × Bool) b => inspect p.1 p.2 b) (fst Q encBool).fst'.fst'.snd' inspect_poly

private theorem getDefault_poly : ComputableInPolyTime (fun a : Option Form => a.getD []) OF F := by
  have code := optionElimWithInput (body := fun (_ : Option Form) a => a) (id' (encIn := OF)) (const ([] : Form)) (snd OF F)
  exact code.of_enc_eq fun a => by cases a <;> rfl

theorem arm_poly : ComputableInPolyTime (fun p : Query × Bool => arm p.1 p.2) E OF := by
  let list := snd E Checks
  let item := snd (encPair E Checks) OF
  let passes := allWithInput (test := fun (_ : (Query × Bool) × List (Option Form)) a => a.isSome)
    list (optionIsSome item)
  let forms := flatMapWithInput (f := fun (_ : (Query × Bool) × List (Option Form)) a => a.getD [])
    list (getDefault_poly.comp item)
  let g := listAppend' (seed_poly.comp (fst E Checks)) forms
  exact (passes.ite ((optionSome F).comp g) (const none)).comp (id'.prod checks_poly)

theorem merge_poly : ComputableInPolyTime merge Q OB := by
  let low := arm_poly.comp (id'.prod (const false))
  let high := arm_poly.comp ((fst Q F).prod (const true))
  let both := ((optionSome encBlock).comp ((fst (encPair Q F) F).snd'.prod (snd (encPair Q F) F)))
  let second := optionElimWithInput (body := fun (p : Query × Form) a => some (p.2,a)) high (const none) both
  have hi : ComputableInPolyTime (fun p : Query × Form => (arm p.1 true).map (p.2,·)) (encPair Q F) OB :=
    second.of_enc_eq fun p => by cases h : arm p.1 true <;> simp [h]
  have code := optionElimWithInput (body := fun (q : Query) a => (arm q true).map (a,·)) low (const none) hi
  exact code.of_enc_eq fun q => by cases h : arm q false <;> simp [merge,h]

theorem guards_poly : ComputableInPolyTime guards encState V :=
  (AutarkyProfile.dedup_poly encNat).comp (listAppend'
    ((CNF.computableInPolyTime_distinctVars encNat).comp (fst F encBank)) (Boundary.bankNames_poly.comp (snd F encBank)))

private theorem forGuard_poly : ComputableInPolyTime (fun p : State × Nat => forGuard p.1 p.2)
    (encPair encState encNat) OB :=
  merge_poly.comp (((fst encState encNat).prod (const ([] : Names))).prod (snd encState encNat))

theorem pick_poly : ComputableInPolyTime pick encState OB := by
  let first := findWithInput (test := fun (s : State) v => (forGuard s v).isSome) guards_poly (optionIsSome forGuard_poly)
  have code := optionElimWithInput (body := forGuard) first (const none) forGuard_poly
  exact code.of_enc_eq fun s => congrArg OB (Wide.find_bind (guards s) (forGuard s)).symm

theorem solveBlock_poly : ComputableInPolyTime solveBlock encBlock encBool :=
  bool_or' (TwoSAT.computableInPolyTime_solve.comp (fst F F)) (TwoSAT.computableInPolyTime_solve.comp (snd F F))

theorem attempt_poly : ComputableInPolyTime attempt F O := by
  have code := optionElimWithInput (body := fun (_ : State) b => some (solveBlock b)) pick_poly (const none)
    ((optionSome encBool).comp (solveBlock_poly.comp (snd encState encBlock)))
  have map' : ComputableInPolyTime (fun s : State => (pick s).map solveBlock) encState O :=
    code.of_enc_eq fun s => by cases pick s <;> rfl
  exact map'.comp prepare_poly

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) F O := by
  have code := optionElimWithInput (body := fun (_ : Form) b => some b) attempt_poly
    (Batch.decideCNF_poly k cap) ((optionSome encBool).comp (snd F encBool))
  exact code.of_enc_eq fun f => by cases h : attempt f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard
