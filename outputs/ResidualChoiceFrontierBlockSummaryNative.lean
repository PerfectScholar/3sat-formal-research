import ResidualChoiceFrontierBlockSummary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.BlockSummary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T
private abbrev Q := encPair F N
private abbrev Z := encPair N W
private abbrev B := encList N
private abbrev D := encPair N (encPair N F)

private theorem skeleton_poly : ComputableInPolyTime skeleton F encCNF := by
  let lit : ComputableInPolyTime (fun v : Nat => (v,true)) encNat BatchBinary.encLit :=
    id'.prod (const true)
  exact map ((map lit).comp (fst N (encList W)))

private theorem hidden_poly : ComputableInPolyTime hidden Q N := by
  let q := fst Q encNat
  exact filterWithInput (test := fun (q : Query) v => !q.2.contains v)
    (names_poly.comp (fst F N)) (bool_not.comp (contains q.snd' (snd Q encNat)))

private theorem shape_poly : ComputableInPolyTime shape Q Trim.encQuery :=
  (skeleton_poly.comp (fst F N)).prod hidden_poly

private theorem hits_poly : ComputableInPolyTime (fun p : List Nat × Table => hits p.1 p.2)
    (encPair N T) encBool :=
  anyWithInput (test := fun (p : List Nat × Table) v => p.1.contains v) (snd N T).fst'
    (contains (fst (encPair N T) encNat).fst' (snd (encPair N T) encNat))

private theorem header_poly : ComputableInPolyTime header Q F :=
  filterWithInput (test := fun (q : Query) t => !hits (hidden q) t)
    (fst F N) (bool_not.comp (hits_poly.comp ((hidden_poly.comp (fst Q T)).prod (snd Q T))))

private theorem localRows_poly : ComputableInPolyTime (fun p : Query × List Nat => localRows p.1 p.2)
    (encPair Q N) F :=
  filterWithInput (test := fun (p : Query × List Nat) t => hits p.2 t) (fst Q N).fst'
    (hits_poly.comp ((fst (encPair Q N) T).snd'.prod (snd (encPair Q N) T)))

theorem ready_poly (cap : Nat) : ComputableInPolyTime (ready cap) Q encBool :=
  (Blocks.ready_poly cap).comp shape_poly

theorem blocks_poly (cap : Nat) : ComputableInPolyTime (blocks cap) Q B :=
  (Blocks.blocks_poly cap).comp shape_poly

private theorem draw_poly :
    ComputableInPolyTime (fun p : (List Nat × Word) × List Nat => p.2.map (read p.1.1 p.1.2))
      (encPair Z N) W :=
  mapWithInput (f := fun (p : (List Nat × Word) × List Nat) v => read p.1.1 p.1.2 v)
    (snd Z N) (read_poly.comp ((fst (encPair Z N) encNat).fst'.prod (snd (encPair Z N) encNat)))

theorem check_poly : ComputableInPolyTime (fun p : Network × (List Nat × Word) => check p.1 p.2.1 p.2.2)
    (encPair F Z) encBool := by
  let f := fst (encPair F Z) T
  let t := snd (encPair F Z) T
  exact allWithInput (test := fun (p : Network × (List Nat × Word)) r =>
    eval r (read p.2.1 p.2.2)) (fst F Z) (contains t.snd' (draw_poly.comp (f.snd'.prod t.fst')))

private theorem samples_poly (cap : Nat) : ComputableInPolyTime (samples cap) N (encList W) := by
  have offered := (ConsequenceClosure.shortWords_poly V cap).comp (const (encIn := N) palette)
  have same := beq ((length_list V).comp (snd N W)) ((length_list encNat).comp (fst N W))
  exact filterWithInput (test := fun (ns : List Nat) w => w.length == ns.length) offered same

theorem profile_poly (cap : Nat) :
    ComputableInPolyTime (fun p : List Nat × List Nat × Network => profile cap p.1 p.2.1 p.2.2) D T := by
  let outer := fst N (encPair N F)
  let rest := snd N (encPair N F)
  let x := fst D W
  let w := snd D W
  have ns := (AutarkyProfile.dedup_poly encNat).comp (listAppend' outer rest.fst')
  have enc := (ns.comp x).prod w
  have pass := check_poly.comp (x.snd'.snd'.prod enc)
  have accepted := filterWithInput (test := fun (p : List Nat × List Nat × Network) w =>
    check p.2.2 ((p.1++p.2.1).dedup) w)
    ((samples_poly cap).comp ns) pass
  have rows := mapWithInput (f := fun (p : List Nat × List Nat × Network) w =>
    p.1.map (read ((p.1++p.2.1).dedup) w))
    accepted (draw_poly.comp (enc.prod x.fst'))
  exact outer.prod ((AutarkyProfile.dedup_poly W).comp rows)

theorem summary_poly (sharedCap localCap : Nat) :
    ComputableInPolyTime (summary sharedCap localCap) Q T := by
  let query := fst Q N
  let block := snd Q N
  let q := fst Q W
  let w := snd Q W
  have prepare := query.snd'.prod (block.prod localRows_poly)
  have profiles := mapWithInput (f := fun (q : Query) b => profile (sharedCap+localCap) q.2 b (localRows q b))
    (blocks_poly localCap) ((profile_poly (sharedCap+localCap)).comp prepare)
  have combined := listAppend' header_poly profiles
  have valid := check_poly.comp ((combined.comp q).prod (q.snd'.prod w))
  have rows := filterWithInput (test := fun q w => check (constraints sharedCap localCap q) q.2 w)
    ((samples_poly sharedCap).comp (snd F N)) valid
  exact (snd F N).prod rows

private theorem guarded_poly (sharedCap localCap : Nat) :
    ComputableInPolyTime (guarded sharedCap localCap) Q encBool :=
  bool_and' (unary_le' ((length_list encNat).comp (snd F N)) (const sharedCap)) (ready_poly localCap)

theorem compile_poly (sharedCap localCap : Nat) :
    ComputableInPolyTime (compile sharedCap localCap) Q (encOption T) :=
  (guarded_poly sharedCap localCap).ite ((optionSome T).comp (summary_poly sharedCap localCap)) (const none)

theorem findSummary_poly (sharedCap localCap : Nat) :
    ComputableInPolyTime (findSummary sharedCap localCap) F (encOption T) := by
  have offers := (ConsequenceClosure.shortWords_poly encNat sharedCap).comp names_poly
  have found := findWithInput (test := fun (ts : Network) b => guarded sharedCap localCap (ts,b))
    offers (guarded_poly sharedCap localCap)
  exact (found.optionElimWithInput (body := fun ts b => compile sharedCap localCap (ts,b))
    (const none) (compile_poly sharedCap localCap)).of_enc_eq (fun ts => by
      unfold findSummary choices
      simp only [Function.comp_def]
      cases (ConsequenceClosure.shortWords (names ts) sharedCap).find? (fun b => guarded sharedCap localCap (ts,b)) <;> rfl)

theorem decideBlocks_poly (sharedCap localCap : Nat) :
    ComputableInPolyTime (decideBlocks sharedCap localCap) F (encOption encBool) := by
  have nonempty := unary_lt' (const 0) ((length_list W).comp (snd F T).snd')
  have agree : ComputableInPolyTime (fun p : Network × Table => !p.2.2.isEmpty) (encPair F T) encBool :=
    nonempty.of_enc_eq (by rintro ⟨_,_,rows⟩; cases rows <;> rfl)
  exact optionMapWithInput (f := fun (_ : Network) t => !t.2.isEmpty) (findSummary_poly sharedCap localCap) agree

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.BlockSummary
