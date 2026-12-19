import ResidualPhaseRelativeBorderPortChainAffineFrame

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.AffineFrame

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableRows computableInPolyTime_tableArity
  computableInPolyTime_tableSem)

private abbrev V := encNat
private abbrev B := encBool
private abbrev W := encList B
private abbrev O := encOption B
private abbrev S := encPair W B
private abbrev C := encConstraint encTable V
private abbrev E := encodeTables
private abbrev Q := XORSAT.encoding
private abbrev A := encAffineEquation V
private abbrev P := ProjectedPins.encPins

set_option maxHeartbeats 1500000

private theorem parity_poly : ComputableInPolyTime wordParity W B := by
  unfold wordParity
  simp only [List.foldr_eq_foldl]
  apply foldl_of_bounded_growth (encA := B) (encL := W) (encB := B)
    (id' (encIn := W)) (const false)
    (show ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2) (encPair B B) B
      from by fun_prop)
    (growth := 0)
  intro state word
  cases state <;> cases word <;> decide

theorem bitTest_poly : ComputableInPolyTime (fun p : Stamp × List Bool => bitTest p.1 p.2)
    (encPair S W) B := by
  let s := fst S W
  have selected := (Support.retain_poly B).comp (s.fst'.prod (snd S W))
  exact beq (parity_poly.comp selected) s.snd'

private theorem words_poly : ComputableInPolyTime (fun c : Constraint Table Nat => choices c.scope.length)
    C (encList W) :=
  choices_poly.comp ((length_list V).comp (encConstraint_scope_polyTime id'))

theorem candidates_poly : ComputableInPolyTime candidates C (encList S) := by
  let m := snd C W
  have pair := cons' (m.prod (const (encOut := B) false))
    (cons' (m.prod (const (encOut := B) true)) (const []))
  exact flatMapWithInput (f := fun (_ : Constraint Table Nat) (m : Support.Mask) =>
    [(m,false),(m,true)]) words_poly pair

attribute [local irreducible] bitTest

theorem laws_poly : ComputableInPolyTime laws C (encList S) := by
  let input := encPair C S
  let rows := computableInPolyTime_tableRows.comp (encConstraint_rel_polyTime (fst C S))
  have predicate : ComputableInPolyTime
      (fun p : (Constraint Table Nat × Stamp) × List Bool => bitTest p.1.2 p.2)
      (encPair input W) B := bitTest_poly.comp ((fst input W).snd'.prod (snd input W))
  have accepts := allWithInput (test := fun (p : Constraint Table Nat × Stamp) (w : List Bool) =>
    bitTest p.2 w) rows predicate
  exact filterWithInput (test := fun (c : Constraint Table Nat) (s : Stamp) =>
    c.rel.rows.all (bitTest s)) candidates_poly accepts

private theorem equation_poly : ComputableInPolyTime (fun p : Constraint Table Nat × Stamp => equation p.1 p.2)
    (encPair C S) A := by
  let s := snd C S
  have names := encConstraint_scope_polyTime (fst C S)
  have subset := (Support.retain_poly V).comp (s.fst'.prod names)
  exact encAffineEquation_mk_polyTime V subset s.snd'

theorem block_poly : ComputableInPolyTime block C Q :=
  mapWithInput (f := equation) laws_poly equation_poly

theorem board_poly : ComputableInPolyTime board E Q := by
  refine ((flatten A).comp (map block_poly)).of_enc_eq ?_
  intro f
  simp [board,XORSAT.encoding,List.flatten_eq_flatMap,List.flatMap_map]

attribute [local irreducible] laws

theorem recognizes_poly : ComputableInPolyTime recognizes C B := by
  let input := encPair C W
  let info := fst input S
  let current := snd input S
  have pass : ComputableInPolyTime (fun p : (Constraint Table Nat × List Bool) × Stamp => bitTest p.2 p.1.2)
      (encPair input S) B := bitTest_poly.comp (current.prod info.snd')
  have testing := allWithInput (test := fun (p : Constraint Table Nat × List Bool) (s : Stamp) =>
    bitTest s p.2) (laws_poly.comp (fst C W)) pass
  have sem := computableInPolyTime_tableSem.comp
    ((encConstraint_rel_polyTime (fst C W)).prod (snd C W))
  exact allWithInput (test := fun (c : Constraint Table Nat) (w : List Bool) =>
    !((laws c).all (fun s => bitTest s w)) || c.rel.sem w) words_poly
    (bool_or' (bool_not.comp testing) sem)

theorem ready_poly : ComputableInPolyTime ready E B :=
  allWithInput (test := fun (_ : Tables) c => recognizes c) id' (recognizes_poly.comp (snd E C))

theorem viable_poly : ComputableInPolyTime (fun p : XORSAT.System × Pins => viable p.1 p.2)
    (encPair Q P) B := by
  have compiled := (map PhaseJoin.AffineClauseLearning.pin_poly).comp (snd Q P)
  exact XORSAT.computableInPolyTime_solve.comp (listAppend' compiled (fst Q P))

attribute [local irreducible] viable

private theorem keep_poly : ComputableInPolyTime
    (fun p : XORSAT.System × Constraint Table Nat × List Bool => keep p.1 p.2.1 p.2.2)
    (encPair Q (encPair C W)) B := by
  let input := encPair Q (encPair C W)
  let data := id' (encIn := input)
  have names := encConstraint_scope_polyTime data.snd'.fst'
  have pins : ComputableInPolyTime
      (fun p : XORSAT.System × Constraint Table Nat × List Bool => p.2.1.scope.zip p.2.2)
      input P := (ComputableInPolyTime.zip V B).comp (names.prod data.snd'.snd')
  have query : ComputableInPolyTime
      (fun p : XORSAT.System × Constraint Table Nat × List Bool => (p.1,p.2.1.scope.zip p.2.2))
      input (encPair Q P) := data.fst'.prod pins
  exact (viable_poly.comp query).of_enc_eq (fun _ => rfl)

attribute [local irreducible] keep

private theorem trimTable_poly : ComputableInPolyTime (fun p : XORSAT.System × Constraint Table Nat => trimTable p.1 p.2)
    (encPair Q C) C := by
  let input := encPair Q C
  let source := snd Q C
  let rel := encConstraint_rel_polyTime source
  let data := fst input W
  have check := keep_poly.comp (data.fst'.prod (data.snd'.prod (snd input W)))
  have old := computableInPolyTime_tableRows.comp rel
  have kept := filterWithInput (test := fun (p : XORSAT.System × Constraint Table Nat) w => keep p.1 p.2 w) old check
  have fields := (computableInPolyTime_tableArity.comp rel).prod kept
  have table : ComputableInPolyTime (fun p : XORSAT.System × Constraint Table Nat => (trimTable p.1 p.2).rel)
      input encTable := fields.of_enc_eq (fun _ => rfl)
  exact encConstraint_mk_polyTime table (encConstraint_scope_polyTime source)

theorem trim_poly : ComputableInPolyTime (fun p : XORSAT.System × Tables => trim p.1 p.2)
    (encPair Q E) E :=
  mapWith trimTable_poly (fst Q E) (snd Q E)

attribute [local irreducible] board trim

theorem screen_poly : ComputableInPolyTime screen E O :=
  (XORSAT.computableInPolyTime_solve.comp board_poly).ite
    (ready_poly.ite (const (some true)) (const none)) (const (some false))

attribute [local irreducible] screen XORSAT.solve

theorem direct_poly : ComputableInPolyTime direct E O := by
  have keepResult := screen_poly.comp trim_poly
  have quick := (ready_poly.comp (snd Q E)).ite (const (some true)) keepResult
  have branch := (XORSAT.computableInPolyTime_solve.comp (fst Q E)).ite quick (const (some false))
  exact (branch.comp (board_poly.prod id')).of_enc_eq (fun _ => rfl)

attribute [local irreducible] direct RowPair.solve

theorem solve_poly : ComputableInPolyTime solve encodeNet O := by
  have found := (optionSome B).comp (snd encodeNet B)
  have first := direct_poly.comp BinaryExact.unlifted_poly
  have routed := first.optionElimWithInput (body := fun _ b => some b) RowPair.solve_poly found
  have branch : ComputableInPolyTime (fun net : Network =>
      match direct (BinaryExact.unlifted net) with
      | some b => some b
      | none => RowPair.solve net) encodeNet O := routed.of_enc_eq (fun net => by
        cases hit : direct (BinaryExact.unlifted net) <;> simp [hit])
  exact narrow_poly.ite branch (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.AffineFrame
