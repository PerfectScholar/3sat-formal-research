import ResidualScopeGuardMatchingQuotientEntry

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (Lit)
open GuardAnchorSelector (Pair Table Triple Prepared)

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev W := encList V
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev PN := encPair N N
private abbrev TN := encPair N PN
private abbrev P := encList PN
private abbrev A := encPair N L
private abbrev AS := encList A
private abbrev OL := encOption L
private abbrev RR := encList OL
private abbrev RS := encList RR
private abbrev E := encPair PN (encOption B)
private abbrev T := encList E
private abbrev S := encPair V T
private abbrev K := encPair P W
private abbrev Q := encPair S W
private abbrev O := encOption B

private theorem aliasPair_poly : ComputableInPolyTime
    (fun p : Pair => [(p.1,(p.2,false)),(p.2,(p.2,true))]) PN AS := by
  let u := fst N N
  let v := snd N N
  exact cons' (u.prod (v.prod (const false))) (cons' (v.prod (v.prod (const true))) (const []))

theorem aliases_poly : ComputableInPolyTime aliases P AS :=
  flatMapWithInput (encA := PN) (encB := A) (encIn := P)
    (f := fun (_ : List Pair) e => [(e.1,(e.2,false)),(e.2,(e.2,true))]) id' (aliasPair_poly.comp (snd P PN))

theorem valid_poly : ComputableInPolyTime valid P B := by
  have keys := (map (fst N L)).comp aliases_poly
  have size := length_list N
  exact decide_eq' (size.comp ((AutarkyProfile.dedup_poly N).comp keys)) (size.comp keys)

theorem lookup_poly : ComputableInPolyTime (fun p : Aliases × Nat => lookup p.1 p.2) (encPair AS N) OL := by
  let I := encPair AS N
  have found := findWithInput (test := fun (p : Aliases × Nat) (r : Nat × Lit) => r.1 == p.2)
    (fst AS N) (beq (snd I A).fst' (fst I A).snd')
  exact optionMapWithInput found (snd I A).snd'

private theorem raw_poly : ComputableInPolyTime (fun p : Aliases × List Nat => p.2.map (lookup p.1))
    (encPair AS V) RR := by
  let I := encPair AS V
  exact mapWithInput (f := fun (p : Aliases × List Nat) v => lookup p.1 v) (snd AS V)
    (lookup_poly.comp ((fst I N).fst'.prod (snd I N)))

private theorem unpack_poly : ComputableInPolyTime unpack RR R :=
  map (optionGetDWithInput id' (const (0,false)))

private theorem keep_poly : ComputableInPolyTime keep RR B :=
  bool_and' (allWithInput (test := fun (_ : RawRow) (l : Option Lit) => l.isSome)
    id' (optionIsSome (snd RR OL))) (bool_not.comp (HornPair.tautology_poly.comp unpack_poly))

theorem simplify_poly : ComputableInPolyTime simplify RS C :=
  (map ((AutarkyProfile.dedup_poly L).comp unpack_poly)).comp (filter keep_poly)

theorem compile_poly : ComputableInPolyTime compile K C := by
  have prepared := aliases_poly.comp (fst P W)
  have input := mapWith (f := fun (p : Aliases × List Nat) => p.2.map (lookup p.1))
    raw_poly prepared (snd P W)
  exact simplify_poly.comp input

private theorem ordered_poly : ComputableInPolyTime ordered PN PN := by
  unfold ordered
  exact ite_decide (condition := fun p : Pair => p.1 ≤ p.2) (binary_le' (fst N N) (snd N N))
    id' ((snd N N).prod (fst N N))

theorem forbidden_poly : ComputableInPolyTime forbidden T P :=
  (AutarkyProfile.dedup_poly PN).comp
    ((map (ordered_poly.comp (fst PN (encOption B)))).comp (filter (bool_not.comp (optionIsSome (snd PN (encOption B))))))

set_option maxHeartbeats 650000 in
theorem onlyPairs_poly : ComputableInPolyTime onlyPairs S B := by
  have fields : ComputableInPolyTime (fun p : Prepared × Triple => (p.1.2,p.2))
      (encPair S TN) (encPair T TN) := (fst S TN).snd'.prod (snd S TN)
  have test : ComputableInPolyTime (fun p : Prepared × Triple => !(GuardAnchorSelector.triangleBad p.1.2 p.2))
      (encPair S TN) B := (bool_not.comp (GuardAnchorSelector.triangleBad_poly.comp fields)).of_enc_eq (fun _ => rfl)
  have candidates : ComputableInPolyTime (fun p : Prepared => GuardAnchorSelector.triples p.1) S (encList TN) :=
    GuardAnchorSelector.triples_poly.comp (fst V T)
  exact allWithInput (test := fun (p : Prepared) (t : Triple) => !(GuardAnchorSelector.triangleBad p.2 t)) candidates test

private theorem admitBoard_poly : ComputableInPolyTime
    (fun p : Bool × Board => if p.1 && valid p.2.1 then some p.2 else none) (encPair B K) (encOption K) := by
  let stored := snd B K
  have accepted := bool_and' (fst B K) (valid_poly.comp stored.fst')
  exact accepted.ite ((optionSome K).comp stored) (const none)

set_option maxHeartbeats 650000 in
theorem plan_poly : ComputableInPolyTime plan Q (encOption K) := by
  let basis := fst S W
  have guard := onlyPairs_poly.comp basis
  have pairs := forbidden_poly.comp basis.snd'
  have board := pairs.prod (snd S W)
  exact (admitBoard_poly.comp (guard.prod board)).of_enc_eq (fun _ => rfl)

theorem reduce_poly : ComputableInPolyTime reduce Q (encOption C) :=
  optionMapWithInput plan_poly (compile_poly.comp (snd Q K))

private theorem short_poly : ComputableInPolyTime GuardFactor.short R B := unary_le' (length_list L) (const 2)

theorem finishBinary_poly : ComputableInPolyTime finishBinary C O := by
  have width := allWithInput (test := fun (_ : CNF Nat) r => GuardFactor.short r) id' (short_poly.comp (snd C R))
  exact width.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)

theorem solve_poly : ComputableInPolyTime solve Q O := by
  have ans := optionElimWithInput (body := fun (_ : Query) f => finishBinary f) reduce_poly
    (const (encOut := O) none) (finishBinary_poly.comp (snd Q C))
  exact ans.of_enc_eq (fun q => by cases found : reduce q <;> simp [solve,found])

theorem solveFormula_poly : ComputableInPolyTime solveFormula C O := by
  have prep := GuardAnchorSelector.prepare_poly.comp ((filter short_poly).prod (CNF.computableInPolyTime_distinctVars N))
  have demands := (map (map (fst N B))).comp (filter (bool_not.comp short_poly))
  exact solve_poly.comp (prep.prod demands)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient
