import ResidualNAEGuardClosureRun

namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open NAEMotif (Lit)

set_option maxHeartbeats 1500000
set_option maxRecDepth 5800

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Names := encList N
private abbrev Literals := encList L
private abbrev Ends := encPair L L
private abbrev A := encPair N Ends
private abbrev AB := encList A
private abbrev T := GuardImplicationTable.encRows
private abbrev U := encPair N T
private abbrev US := encList U
private abbrev S := encPair F (encPair Names AB)
private abbrev W := encPair B AB

private theorem emit_poly : ComputableInPolyTime emit A F := by
  let g := (fst N Ends).prod (const (encOut := B) true)
  let u := (snd N Ends).fst'
  let v := (snd N Ends).snd'
  let negV := NAEMotif.neg_poly.comp v
  let row {h₁ h₂ h₃ : Arc → Lit} (one : ComputableInPolyTime h₁ A L)
      (two : ComputableInPolyTime h₂ A L) (three : ComputableInPolyTime h₃ A L) :=
    cons' one (cons' two (cons' three (const (encOut := R) [])))
  exact cons' (row g u negV) (cons'
    (row (NAEMotif.neg_poly.comp g) (NAEMotif.neg_poly.comp u) (NAEMotif.neg_poly.comp negV)) (const []))

theorem materialize_poly : ComputableInPolyTime materialize AB F :=
  flatMapWithInput (f := fun (_ : Bank) e => emit e) id' (emit_poly.comp (snd AB A))

theorem catalog_poly : ComputableInPolyTime catalog F AB := by
  let base := encPair Names Literals
  let withGuard := encPair base N
  let withLeft := encPair withGuard L
  let parent := fst withLeft L
  let read := (parent.fst'.snd').prod (parent.snd'.prod (snd withLeft L))
  let row := mapWithInput (f := fun (p : ((List Nat × List Lit) × Nat) × Lit) v => (p.1.2,p.2,v))
    (fst withGuard L).fst'.snd' read
  let pairs := flatMapWithInput (f := fun (p : (List Nat × List Lit) × Nat) u =>
      p.1.2.map fun v => (p.2,u,v)) (fst base N).snd' row
  let triples := flatMapWithInput (f := fun (p : List Nat × List Lit) g =>
      p.2.flatMap fun u => p.2.map fun v => (g,u,v)) (fst Names Literals) pairs
  exact triples.comp ((CNF.computableInPolyTime_distinctVars N).prod alternatives_poly)

theorem setup_poly : ComputableInPolyTime setup F S :=
  id'.prod ((CNF.computableInPolyTime_distinctVars N).prod catalog_poly)

private theorem table_poly : ComputableInPolyTime table (encPair F N) T :=
  GuardImplicationTable.collect_poly.comp (GuardImplicationTable.graph_poly.comp board_poly)

attribute [local irreducible] table materialize in
theorem reports_poly :
    ComputableInPolyTime (fun p : Setup × Bank => reports p.1 p.2) (encPair S AB) US := by
  let frame := encPair F Names
  let original := fst S AB
  let live := listAppend' original.fst' (materialize_poly.comp (snd S AB))
  let v := snd frame N
  let loadTable := table_poly.comp ((fst frame N).fst'.prod v)
  let scan := mapWithInput (f := fun (p : CNF Nat × List Nat) g => (g,table (p.1,g)))
    (snd F Names) (v.prod loadTable)
  exact (scan.comp (live.prod original.snd'.fst')).of_enc_eq (fun _ => rfl)

private theorem fires_poly :
    ComputableInPolyTime (fun p : (Nat × GuardImplicationTable.Rows) × Arc => fires p.1 p.2) (encPair U A) B := by
  let r := fst U A
  let e := snd U A
  exact bool_and' (beq r.fst' e.fst')
    (GuardImplicationTable.path_poly.comp (r.snd'.prod e.snd'))

private abbrev View := Reports × Bank × Bank
private abbrev V := encPair US (encPair AB AB)

private theorem filter_poly :
    ComputableInPolyTime (fun p : View => p.2.2.filter (keep p.1 p.2.1)) V AB := by
  let p := fst V A
  let e := snd V A
  let keepOld := contains p.snd'.fst' e
  let test := fires_poly.comp ((snd (encPair V A) U).prod (fst (encPair V A) U).snd')
  let any := anyWithInput (test := fun (p : View × Arc) r => fires r p.2) p.fst' test
  exact filterWithInput (test := fun (p : View) e => keep p.1 p.2.1 e)
    (snd US (encPair AB AB)).snd' (bool_or' keepOld any)

theorem grow_poly : ComputableInPolyTime (fun p : Setup × Bank => grow p.1 p.2) (encPair S AB) AB :=
  filter_poly.comp (reports_poly.prod ((snd S AB).prod (fst S AB).snd'.snd'))

theorem tick_poly : ComputableInPolyTime (fun p : Setup × Progress => tick p.1 p.2) (encPair S W) W := by
  let start := encPair S W
  let old := snd S W
  let next := grow_poly.comp ((fst S W).prod old.snd')
  let cached := encPair W AB
  let before := fst W AB
  let after := snd W AB
  let fresh := (beq after before.snd').prod after
  exact old.fst'.ite old (fresh.comp (old.prod next))

attribute [local irreducible] tick setup in
theorem fastClosure_poly : ComputableInPolyTime fastClosure F AB := by
  let count := (length_list A).comp catalog_poly
  have limit : PolyBounded (fun f : CNF Nat => (F f).length)
      (fun f => (AB (catalog f)).length + 3) :=
    catalog_poly.polyBounded_length.add (.const 3)
  have machine := iterateWith (par := setup) (step := tick) setup_poly count (const (false,[]))
    tick_poly limit (fun f k _ => by
      have small := length_encList_sublist A (rounds_sublist (setup f) k)
      change (W (fastRun (setup f) k)).length ≤ _
      rw [length_encPair,(fastRun_spec (setup f) k).1]
      simp only [encBool_apply,List.length_singleton]
      have sameCatalog : (setup f).2.2 = catalog f := by simp only [setup]
      rw [sameCatalog] at small
      have sized : (AB (rounds (setup f) k)).length ≤ (AB (catalog f)).length := small
      omega)
  exact machine.snd'

attribute [local irreducible] fastClosure materialize in
theorem prepare_poly : ComputableInPolyTime prepare F F := by
  unfold prepare
  exact listAppend' id' (materialize_poly.comp fastClosure_poly)

attribute [local irreducible] NAEGuardQuotient.solve prepare in
theorem solve_poly : ComputableInPolyTime solve F (encOption B) := by
  unfold solve
  exact NAEGuardQuotient.solve_poly.comp prepare_poly

end CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure
