import ResidualNonGrowingPivotThreeTableGlue
import ResidualNonGrowingPivotModeInterfaceNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreeTable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityElimination (encParityLiteral encParityRow encParityCNF)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles

set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev E := encPair P P
private abbrev G := encList E
private abbrev NS := encList N
private abbrev J := encPair G NS
private abbrev JS := encList J
private abbrev X := XORSAT.encoding
private abbrev Z := encAffineEquation N
private abbrev O := encOption B
private abbrev K := encPair N N
private abbrev S := encPair N K
private abbrev D := encPair B B
private abbrev M := encPair D D
private abbrev IL := encPair D B
private abbrev IR := encList IL
private abbrev IC := encList IR
private abbrev PB := encParityCNF
private abbrev FB := encPair (encPair X X) S

private theorem branchProbe_poly : ComputableInPolyTime
    (fun p : ((XORSAT.System × XORSAT.System) × Scope) × Face =>
      branchProbe p.1.1 p.1.2 p.2) (encPair FB D) B := by
  let fs := (fst FB D).fst'
  let names := (fst FB D).snd'
  let bits := snd FB D
  let x := difference_poly.comp ((names.fst'.prod names.snd'.fst').prod bits.fst')
  let y := difference_poly.comp ((names.fst'.prod names.snd'.snd').prod bits.snd')
  exact bool_or' (XORSAT.computableInPolyTime_solve.comp (cons' x (cons' y fs.fst')))
    (XORSAT.computableInPolyTime_solve.comp (cons' x (cons' y fs.snd')))

attribute [local irreducible] fiber branchProbe in
theorem table_poly : ComputableInPolyTime (fun p : Bank × Scope => table p.1 p.2) (encPair G S) M := by
  let run (bits : Face) := branchProbe_poly.comp ((id' (encIn := FB)).prod (const (encOut := D) bits))
  let read := ((run (false,false)).prod (run (false,true))).prod
    ((run (true,false)).prod (run (true,true)))
  let g := fst G S
  let cache := (((fiber_poly true).prod (fiber_poly false)).comp g).prod (snd G S)
  unfold table
  exact read.comp cache

private def catalog : List (Profile × Code) :=
  (faces.flatMap fun x => faces.map (x,·)).map fun m => (m,writeCode m)

private def lookup (m : Profile) : Code :=
  (catalog.findSome? fun p => if p.1 == m then some p.2 else none).getD []

private theorem lookup_exact (m : Profile) : lookup m = writeCode m := by
  have checked : ∀ m : Profile,lookup m = writeCode m := by decide +kernel
  exact checked m

theorem writeCode_poly : ComputableInPolyTime writeCode M IC := by
  let Item := encPair M IC
  let m := fst M Item
  let p := snd M Item
  let has := beq p.fst' m
  let found := has.ite ((optionSome IC).comp p.snd') (const (encOut := encOption IC) none)
  have scan := CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    (offer := fun (m : Profile) p => if p.1 == m then some p.2 else none)
    (const (encIn := M) (encOut := encList Item) catalog) found
  have get : ComputableInPolyTime lookup M IC :=
    optionGetDWithInput scan (const (encOut := IC) [])
  exact get.of_enc_eq (fun m => congrArg IC (lookup_exact m).symm)

private theorem namesFor_poly : ComputableInPolyTime (fun p : Scope × Face => namesFor p.1 p.2)
    (encPair S D) NS := by
  let t := fst S D
  let bits := snd S D
  let x := t.fst'
  let y := t.snd'.fst'
  let z := t.snd'.snd'
  exact bits.fst'.ite
    (bits.snd'.ite (cons' y (cons' z (const []))) (cons' x (cons' y (const []))))
    (bits.snd'.ite (cons' x (cons' z (const []))) (const []))

private theorem lower_poly : ComputableInPolyTime (fun p : Scope × Code => lower p.1 p.2)
    (encPair S IC) PB := by
  let p := (fst (encPair S IR) IL).fst'
  let l := snd (encPair S IR) IL
  have lit : ComputableInPolyTime (fun q : (Scope × List (Face × Bool)) × (Face × Bool) =>
      lowerLit q.1.1 q.2) (encPair (encPair S IR) IL) encParityLiteral :=
    (namesFor_poly.comp (p.prod l.fst')).prod l.snd'
  have row := mapWithInput (f := fun (p : Scope × List (Face × Bool)) l => lowerLit p.1 l)
    (snd S IR) lit
  let outer := fst (encPair S IC) IR
  exact mapWithInput (f := fun (p : Scope × Code) r => r.map (lowerLit p.1)) (snd S IC)
    (row.comp (outer.fst'.prod (snd (encPair S IC) IR)))

private theorem threeSummary_poly : ComputableInPolyTime (fun p : Bank × Scope =>
    threeSummary p.1 p.2) (encPair G S) PB :=
  lower_poly.comp ((snd G S).prod (writeCode_poly.comp table_poly))

private theorem boundaryScope_poly : ComputableInPolyTime boundaryScope NS S := by
  let first := headD (encA := N) (encL := NS) 0
  let next := tail (encA := N) (encL := NS)
  exact first.prod ((first.comp next).prod (first.comp (next.comp next)))

private theorem affineRows_poly : ComputableInPolyTime affineRows X PB := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := Z))
  let rhs := encAffineEquation_rhs_polyTime N (id' (encIn := Z))
  exact map (cons' (vars.prod rhs) (const []))

theorem localSummary_poly : ComputableInPolyTime localSummary J PB := by
  let ns := snd G NS
  have three := decide_eq' ((length_list N).comp ns) (const (encOut := U) 3)
  exact three.ite (threeSummary_poly.comp ((fst G NS).prod (boundaryScope_poly.comp ns)))
    (affineRows_poly.comp summarize_poly)

private theorem fit3_poly : ComputableInPolyTime fit3 JS B := by
  unfold fit3
  exact allWithInput (test := fun (_ : List Ported) (p : Ported) => decide (p.2.length ≤ 3))
    (id' (encIn := JS)) (unary_le' ((length_list N).comp (snd JS J).snd') (const (encOut := U) 3))

theorem joined_poly : ComputableInPolyTime joined JS PB :=
  flatMapWithInput (f := fun (_ : List Ported) p => localSummary p) id'
    (localSummary_poly.comp (snd JS J))

private theorem solvePieces_poly : ComputableInPolyTime (fun p : Bank × List Ported =>
    solvePieces p.1 p.2) (encPair G JS) O := by
  let pieces := snd G JS
  let fast := (Contraction.run_poly 1).comp (joined_poly.comp pieces)
  let fallback := Interfaces.solve_poly.comp (fst G JS)
  have combined := CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly fast fallback
  exact (fit3_poly.comp pieces).ite combined fallback

attribute [local irreducible] solvePieces interfaces in
theorem solve_poly : ComputableInPolyTime solve G O := by
  unfold solve
  exact solvePieces_poly.comp ((id' (encIn := G)).prod interfaces_poly)

private theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × Bank => finish p.1 p.2)
    (encPair C G) O := by
  let W := encPair C G
  let data := fst W B
  let win := snd W B
  let covers := covered_poly.comp ((encode_poly.comp data.snd').prod data.fst')
  let yes := covers.ite (const (encOut := O) (some true)) (const none)
  let body := win.ite yes (const (some false))
  exact optionElimWithInput (body := fun (p : CNF Nat × Bank) v =>
    if v then if covered (encode p.2) p.1 then some true else none else some false)
    (solve_poly.comp (snd C G)) (const none) body

attribute [local irreducible] finish extract in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF C O := by
  unfold attemptCNF
  exact finish_poly.comp ((id' (encIn := C)).prod extract_poly)

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreeTable
