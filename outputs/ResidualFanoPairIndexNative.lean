import ResidualFanoPairIndexRun

namespace CanonicalResidual.NAE.FanoIndex

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 1050000

private abbrev N := encNat
private abbrev C := encCNF
private abbrev B := encBool
private abbrev NN := encList N
private abbrev RR := encList NN
private abbrev P := encPair N N
private abbrev E := encPair P N
private abbrev I := encList E
private abbrev T := encPair N P
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev A := encPair I SS
private abbrev Q := encPair I P
private abbrev D := encPair I T
private abbrev G := encPair I NN

private theorem emitThree_poly :
    ComputableInPolyTime (fun t : Triple => emit [t.1,t.2.1,t.2.2]) T I := by
  let a := fst N P
  let b := (snd N P).fst'
  let c := (snd N P).snd'
  exact cons' ((a.prod b).prod c) (cons' ((b.prod a).prod c)
    (cons' ((a.prod c).prod b) (cons' ((c.prod a).prod b)
      (cons' ((b.prod c).prod a) (cons' ((c.prod b).prod a) (const []))))))

private theorem emit_poly : ComputableInPolyTime emit NN I := by
  have get (i : Nat) : ComputableInPolyTime (fun r : List Nat => r.getD i 0) NN N :=
    (listGetD (encA := N) 0).comp (id'.prod (const (encOut := encUnary) i))
  let code := emitThree_poly.comp ((get 0).prod ((get 1).prod (get 2)))
  let width := beq (length_list N) (const (encOut := encUnary) 3)
  apply (width.ite code (const [])).of_enc_eq
  rintro (_ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩) <;> rfl

theorem index_poly : ComputableInPolyTime index RR I := NAE.listFlatMap_poly emit_poly

theorem read_poly : ComputableInPolyTime read Q N := by
  let key := beq (snd Q E).fst' (fst Q E).snd'
  have choose : ComputableInPolyTime (fun p : Index × Pair => p.1.find? (fun e => e.1 == p.2))
      Q (encOption E) :=
    findWithInput (test := fun (p : Index × Pair) e => e.1 == p.2) (fst I P) key
  have result := optionElimWithInput (body := fun (_ : Index × Pair) e => e.2)
    choose (const 0) (snd Q E).snd'
  exact result.of_enc_eq (fun p => by cases h : p.1.find? (fun e => e.1 == p.2) <;> simp [read,h])

attribute [local irreducible] read ComputableInPolyTime in
theorem fill_poly : ComputableInPolyTime fill D S := by
  let orig := fst I T
  let seed := snd I T
  let a := seed.fst'
  let b := seed.snd'.fst'
  let c := seed.snd'.snd'
  let u := read_poly.comp (orig.prod (a.prod b))
  let v := read_poly.comp (orig.prod (a.prod c))
  let w := read_poly.comp (orig.prod (b.prod c))
  have lastName : ComputableInPolyTime
      (fun p : (Index × Triple) × Triple => read (p.1.1,(p.2.1,p.1.2.2.2))) (encPair D T) N :=
    read_poly.comp ((fst D T).fst'.prod ((snd D T).fst'.prod (fst D T).snd'.snd'.snd'))
  have joined : ComputableInPolyTime
      (fun p : (Index × Triple) × Triple => (p.1.2,read (p.1.1,(p.2.1,p.1.2.2.2)),p.2)) (encPair D T) S :=
    (fst D T).snd'.prod (lastName.prod (snd D T))
  exact joined.comp ((id' (encIn := D)).prod (u.prod (v.prod w)))

theorem requirements_poly : ComputableInPolyTime requirements S I := by
  let left := fst T (encPair N T)
  let right := snd T (encPair N T)
  let a := left.fst'
  let b := left.snd'.fst'
  let c := left.snd'.snd'
  let d := right.fst'
  let u := right.snd'.fst'
  let v := right.snd'.snd'.fst'
  let w := right.snd'.snd'.snd'
  exact cons' ((a.prod b).prod u) (cons' ((u.prod c).prod d)
    (cons' ((a.prod c).prod v) (cons' ((b.prod d).prod v)
      (cons' ((a.prod d).prod w) (cons' ((b.prod c).prod w) (const []))))))

theorem valid_poly : ComputableInPolyTime valid (encPair I S) B := by
  let test := contains (fst (encPair I S) E).fst' (snd (encPair I S) E)
  exact allWithInput (test := fun (p : Index × Site) e => p.1.contains e)
    (requirements_poly.comp (snd I S)) test

theorem seeds_poly : ComputableInPolyTime seeds NN (encList T) := by
  let U := encPair NN N
  let V := encPair U N
  let q := fst V N
  have point : ComputableInPolyTime (fun p : ((List Nat × Nat) × Nat) × Nat => (p.1.1.2,p.1.2,p.2))
      (encPair V N) T := q.fst'.snd'.prod (q.snd'.prod (snd V N))
  have tail : ComputableInPolyTime
      (fun p : (List Nat × Nat) × Nat => p.1.1.map fun z => (p.1.2,p.2,z)) V (encList T) :=
    mapWithInput (f := fun (p : (List Nat × Nat) × Nat) z => (p.1.2,p.2,z)) (fst U N).fst' point
  have pairs : ComputableInPolyTime (fun p : List Nat × Nat => p.1.flatMap fun y =>
      p.1.map fun z => (p.2,y,z)) U (encList T) :=
    flatMapWithInput (encB := T) (f := fun (p : List Nat × Nat) y => p.1.map fun z => (p.2,y,z))
      (fst NN N) tail
  exact flatMapWithInput (encB := T) id' pairs

theorem sites_poly : ComputableInPolyTime sites G SS := by
  have build : ComputableInPolyTime (fun p : (Index × List Nat) × Triple => fill (p.1.1,p.2))
      (encPair G T) S := fill_poly.comp ((fst G T).fst'.prod (snd G T))
  have all : ComputableInPolyTime (fun p : Index × List Nat => (seeds p.2).map fun t => fill (p.1,t)) G SS :=
    mapWithInput (f := fun (p : Index × List Nat) t => fill (p.1,t)) (seeds_poly.comp (snd I NN)) build
  exact filterWithInput (test := fun (p : Index × List Nat) s => valid (p.1,s)) all
    (valid_poly.comp ((fst G S).fst'.prod (snd G S)))

theorem analyze_poly : ComputableInPolyTime analyze C A := by
  have collect : ComputableInPolyTime (fun p : Index × List Nat => (p.1,sites p)) G A :=
    (fst I NN).prod sites_poly
  exact collect.comp ((index_poly.prod GlobalCut.vertexNames_poly).comp GlobalCut.recover_poly)

private theorem instructions_poly : ComputableInPolyTime instructions S ParityReach.encEdges := by
  let values := (snd T (encPair N T)).snd'
  let u := values.fst'
  let v := values.snd'.fst'
  let w := values.snd'.snd'
  exact cons' (u.prod (v.prod (const false))) (cons' (u.prod (w.prod (const false))) (const []))

theorem aliases_poly : ComputableInPolyTime aliases SS ParityReach.encEdges :=
  (AutarkyProfile.dedup_poly ParityReach.encEdge).comp (NAE.listFlatMap_poly instructions_poly)

theorem closed_poly : ComputableInPolyTime closed A B := by
  let ports := (snd A S).snd'.snd'
  let tag := (ports.fst'.prod ports.snd'.fst').prod ports.snd'.snd'
  have test : ComputableInPolyTime (fun p : Analysis × Site =>
      p.1.1.contains ((p.2.2.2.1,p.2.2.2.2.1),p.2.2.2.2.2)) (encPair A S) B :=
    contains (fst A S).fst' tag
  exact anyWithInput (test := fun (p : Analysis) s =>
    p.1.contains ((s.2.2.1,s.2.2.2.1),s.2.2.2.2)) (snd I SS) test

attribute [local irreducible] BinaryQuotient.contract analyze aliases ComputableInPolyTime in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have links : ComputableInPolyTime (fun f : CNF Nat => aliases (analyze f).2) C ParityReach.encEdges :=
    aliases_poly.comp ((snd I SS).comp analyze_poly)
  exact BinaryQuotient.contract_poly.comp ((id' (encIn := C)).prod links)

attribute [local irreducible] BinaryCoverProfile.solve BinaryQuotient.contract ComputableInPolyTime in
theorem classify_poly : ComputableInPolyTime classify (encPair C A) (encOption B) := by
  let analysisPart := snd C A
  let test := closed_poly.comp analysisPart
  let links := aliases_poly.comp analysisPart.snd'
  let rebuilt := BinaryQuotient.contract_poly.comp ((fst C A).prod links)
  exact test.ite (const (some false)) (BinaryCoverProfile.solve_poly.comp rebuilt)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := classify_poly.comp (id'.prod analyze_poly)

end CanonicalResidual.NAE.FanoIndex
