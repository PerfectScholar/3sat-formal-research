import ResidualScopeGuardAnchorSelectorEntry

/-! Only table construction queries the binary frame. Subsequent queries use the stored data. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorPolarity (Input)

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encPair C V
private abbrev PN := encPair N N
private abbrev TN := encPair N PN
private abbrev M := encOption B
private abbrev E := encPair PN M
private abbrev T := encList E
private abbrev S := encPair V T
private abbrev W := encList V

private theorem polarityCost (s : Bool) : ComputableInPolyTime (fun v : Nat => (v,s)) N L := id'.prod (const s)

theorem tag_poly : ComputableInPolyTime (fun p : CNF Nat × Pair => tag p.1 p.2.1 p.2.2) (encPair C PN) M := by
  let uv := snd C PN
  let left := (polarityCost true).comp uv.fst'
  have test (s : Bool) := GuardAnchorPolarity.comparable_poly.comp
    ((fst C PN).prod (left.prod ((polarityCost s).comp uv.snd')))
  exact (test true).ite (const (some true)) ((test false).ite (const (some false)) (const none))

theorem free_poly : ComputableInPolyTime free I V := by
  have inputs := (fst I N).fst'.prod (snd I N)
  exact filterWithInput (test := fun (p : Input) v => !(GuardAnchorPolarity.fixed p.1 v))
    (snd C V) (bool_not.comp (GuardAnchorPolarity.fixed_poly.comp inputs))

private abbrev RowInput := encPair I N

private theorem tableRow_poly : ComputableInPolyTime
    (fun p : Input × Nat => p.1.2.map fun v => ((p.2,v),tag p.1.1 p.2 v)) RowInput T := by
  let input := fst RowInput N
  let key := input.snd'.prod (snd RowInput N)
  have label := tag_poly.comp (input.fst'.fst'.prod key)
  exact mapWithInput (f := fun (p : Input × Nat) v => ((p.2,v),tag p.1.1 p.2 v))
    (fst I N).snd' (key.prod label)

theorem table_poly : ComputableInPolyTime table I T := by
  unfold table
  exact flatMapWithInput (encA := N) (encB := E) (encIn := I)
    (f := fun (p : Input) u => p.2.map (fun v => ((u,v),tag p.1 u v))) (snd C V) tableRow_poly

theorem prepare_poly : ComputableInPolyTime prepare I S :=
  ((snd C V).prod table_poly).comp ((fst C V).prod free_poly)

private theorem findEntry_poly : ComputableInPolyTime
    (fun p : Table × Pair => p.1.find? (fun e => e.1 == p.2)) (encPair T PN) (encOption E) := by
  let Q := encPair T PN
  exact findWithInput (test := fun (p : Table × Pair) (e : Pair × Option Bool) => e.1 == p.2)
    (fst T PN) (beq (snd Q E).fst' (fst Q E).snd')

theorem read_poly : ComputableInPolyTime (fun p : Table × Pair => read p.1 p.2.1 p.2.2) (encPair T PN) M := by
  have h := optionElimWithInput (body := fun (_ : Table × Pair) (e : Pair × Option Bool) => e.2)
    findEntry_poly (const (encOut := M) none) (snd (encPair T PN) E).snd'
  exact h.of_enc_eq (fun p => by cases h : p.1.find? (fun e => e.1 == p.2) <;> simp [read,h])

private abbrev TripleFrame := encPair V N
private abbrev TripleLine := encPair TripleFrame N

private theorem tripleLine_poly : ComputableInPolyTime
    (fun p : (List Nat × Nat) × Nat => p.1.1.map fun w => (p.1.2,p.2,w)) TripleLine (encList TN) := by
  let read := fst TripleLine N
  have row := read.fst'.snd'.prod (read.snd'.prod (snd TripleLine N))
  exact mapWithInput (f := fun (p : (List Nat × Nat) × Nat) w => (p.1.2,p.2,w)) (fst TripleFrame N).fst' row

private theorem tripleFrame_poly : ComputableInPolyTime
    (fun p : List Nat × Nat => p.1.flatMap fun v => p.1.map fun w => (p.2,v,w)) TripleFrame (encList TN) :=
  flatMapWithInput (encA := N) (encB := TN) (encIn := TripleFrame)
    (f := fun (p : List Nat × Nat) v => p.1.map fun w => (p.2,v,w)) (fst V N) tripleLine_poly

theorem triples_poly : ComputableInPolyTime triples V (encList TN) := by
  unfold triples
  exact flatMapWithInput (encA := N) (encB := TN) (encIn := V)
    (f := fun (ns : List Nat) u => ns.flatMap fun v => ns.map fun w => (u,v,w)) id' tripleFrame_poly

theorem triangleBad_poly : ComputableInPolyTime (fun p : Table × Triple => triangleBad p.1 p.2) (encPair T TN) B := by
  let ts := snd T TN
  let u := ts.fst'
  let v := ts.snd'.fst'
  let w := ts.snd'.snd'
  let a := read_poly.comp ((fst T TN).prod (u.prod v))
  let b := read_poly.comp ((fst T TN).prod (u.prod w))
  let c := read_poly.comp ((fst T TN).prod (v.prod w))
  let tag₁ := fst M (encPair M M)
  let tag₂ := (snd M (encPair M M)).fst'
  let tag₃ := (snd M (encPair M M)).snd'
  have defined := bool_and' (bool_and' (optionIsSome tag₁) (optionIsSome tag₂)) (optionIsSome tag₃)
  let bit₁ := optionGetDWithInput tag₁ (const true)
  let bit₂ := optionGetDWithInput tag₂ (const true)
  let bit₃ := optionGetDWithInput tag₃ (const true)
  have odd := bool_not.comp (beq (beq bit₁ bit₂) bit₃)
  exact (bool_and' defined odd).comp (a.prod (b.prod c))

private theorem pairClause_poly : ComputableInPolyTime pairClause E R := by
  let uv := fst PN M
  let a := (polarityCost false).comp uv.fst'
  let b := (polarityCost false).comp uv.snd'
  exact cons' a (cons' b (const []))

private theorem tripleClause_poly : ComputableInPolyTime tripleClause TN R := by
  let u := fst N PN
  let vw := snd N PN
  let a := (polarityCost false).comp u
  let b := (polarityCost false).comp vw.fst'
  let c := (polarityCost false).comp vw.snd'
  exact cons' a (cons' b (cons' c (const [])))

private theorem pairBans_poly : ComputableInPolyTime
    (fun p : Prepared => (p.2.filter (fun e => !e.2.isSome)).map pairClause) S (encList R) := by
  have blockedPairs := filter (bool_not.comp (optionIsSome (snd PN M)))
  exact (map pairClause_poly).comp (blockedPairs.comp (snd V T))

set_option maxHeartbeats 650000 in
private theorem storedTriangle_poly : ComputableInPolyTime (fun p : Prepared × Triple => triangleBad p.1.2 p.2)
    (encPair S TN) B := by
  have fields : ComputableInPolyTime (fun p : Prepared × Triple => (p.1.2,p.2))
      (encPair S TN) (encPair T TN) := (fst S TN).snd'.prod (snd S TN)
  exact (triangleBad_poly.comp fields).of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 750000 in
private theorem triangleList_poly : ComputableInPolyTime
    (fun p : Prepared => (triples p.1).filter (triangleBad p.2)) S (encList TN) := by
  have candidates : ComputableInPolyTime (fun p : Prepared => triples p.1) S (encList TN) :=
    triples_poly.comp (fst V T)
  exact filterWithInput (encA := TN) (encIn := S) (test := fun (p : Prepared) (t : Triple) => triangleBad p.2 t)
    candidates storedTriangle_poly

theorem bans_poly : ComputableInPolyTime bans S C := by
  change ComputableInPolyTime _ S (encList R)
  exact listAppend' pairBans_poly ((map tripleClause_poly).comp triangleList_poly)

theorem query_poly : ComputableInPolyTime (fun p : CNF Nat × List (List Nat) => query p.1 p.2) (encPair C W) C :=
  listAppend' (fst C W) ((map (map (polarityCost true))).comp (snd C W))

theorem compile_poly : ComputableInPolyTime compile C C := by
  have short : ComputableInPolyTime GuardFactor.short R B := unary_le' (length_list L) (const 2)
  let basis := (filter short).prod (CNF.computableInPolyTime_distinctVars N)
  have covers := (map (map (fst N B))).comp (filter (bool_not.comp short))
  exact query_poly.comp ((bans_poly.comp (prepare_poly.comp basis)).prod covers)

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector
