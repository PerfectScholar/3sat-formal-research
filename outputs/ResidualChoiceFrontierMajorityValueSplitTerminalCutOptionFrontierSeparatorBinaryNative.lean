import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorBinary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Binary

open SignedSharing (Form)
open LocalScope (pieces)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev W := encList B
private abbrev J := encPair N B
private abbrev C := encList J
private abbrev F := SignedSharing.encForm
private abbrev E := encPair N N
private abbrev Q := encPair F E
private abbrev D := encPair E (encPair K (encPair F (encList F)))
private abbrev O := encOption B
private abbrev G := encOption encCNF
private abbrev R := encPair W O
private abbrev ReadingInput := Nat × (Ports.Ends × (List Nat × Form))
private abbrev I := encPair U (encPair E (encPair K F))
private abbrev X := encPair U (encPair Q K)

section
attribute [local irreducible] LocalScope.scope ban conditioned readingsAt casesAt summarize compilePieceAt compilePiece
  pieces pieceReports assemble compile Shared.layout boundaryNames Dominance.solve

theorem scope_poly : ComputableInPolyTime (fun p : List Nat × Form => LocalScope.scope p.1 p.2) (encPair K F) K := by
  let context := fst (encPair K F) N
  let x := snd (encPair K F) N
  have keep := contains (Pivot.names_poly.comp context.snd') x
  exact (filterWithInput (test := fun (p : List Nat × Form) x =>
    (Pivot.names p.2).contains x) (fst K F) keep).of_enc_eq (fun _ => by unfold LocalScope.scope; rfl)

theorem ban_poly : ComputableInPolyTime (fun p : List Nat × List Bool => ban p.1 p.2) (encPair K W) C := by
  have flip := (fst N B).prod (bool_not.comp (snd N B))
  exact ((map flip).comp (zip N B)).of_enc_eq (fun _ => by unfold ban; rfl)

theorem readingsAt_poly (width : Nat) : ComputableInPolyTime
    (fun p : ReadingInput => readingsAt width p.1 p.2.1 p.2.2.2 p.2.2.1) I (encList R) := by
  let context := fst I W
  let fields := context.snd'
  let word := snd I W
  have args := ((fields.snd'.snd'.prod fields.fst').prod fields.snd'.fst').prod word
  have answer := Dominance.solve_poly.comp (context.fst'.prod (conditioned_poly.comp args))
  let words := (casesAt_poly width).comp (snd U (encPair E (encPair K F))).snd'.fst'
  exact (mapWithInput (f := fun (p : ReadingInput) w =>
    (w,Dominance.solve p.1 (conditioned (p.2.2.2,p.2.1) p.2.2.1 w)))
    words (word.prod answer)).of_enc_eq (fun _ => by unfold readingsAt; rfl)

theorem readings_poly : ComputableInPolyTime
    (fun p : ReadingInput => readings p.1 p.2.1 p.2.2.2 p.2.2.1) I (encList R) :=
  readingsAt_poly 2

theorem summarize_poly : ComputableInPolyTime (fun p : List Nat × List Reading => summarize p.1 p.2)
    (encPair K (encList R)) G := by
  let z := encPair K (encList R)
  let rows := snd K (encList R)
  let item := snd z R
  have ready := allWithInput (test := fun (_ : List Nat × List Reading) r => r.2.isSome) rows
    (optionIsSome item.snd')
  have reject := beq item.snd' (const (encOut := O) (some false))
  have rejected := filterWithInput (test := fun (_ : List Nat × List Reading) r => r.2 == some false)
    rows reject
  have banned := ban_poly.comp ((fst z R).fst'.prod item.fst')
  have output := mapWithInput (f := fun (p : List Nat × List Reading) (r : Reading) => ban p.1 r.1)
    rejected banned
  exact (ready.ite ((optionSome encCNF).comp output) (const none)).of_enc_eq
    (fun _ => by unfold summarize; rfl)

theorem compilePieceAt_poly (width : Nat) : ComputableInPolyTime
    (fun p : ReadingInput => compilePieceAt width p.1 p.2.1 p.2.2.1 p.2.2.2) I G := by
  let v := snd U (encPair E (encPair K F))
  let ns := scope_poly.comp v.snd'
  have fits := unary_le' ((length_list N).comp ns) (const width)
  have reduced := ((fst U (encPair E (encPair K F))).prod (v.fst'.prod (ns.prod v.snd'.snd')))
  have table := summarize_poly.comp (ns.prod ((readingsAt_poly width).comp reduced))
  exact (fits.ite table (const none)).of_enc_eq
    (fun _ => by simp only [compilePieceAt,Function.comp_apply,decide_eq_true_eq])

theorem compilePiece_poly : ComputableInPolyTime
    (fun p : ReadingInput => compilePiece p.1 p.2.1 p.2.2.1 p.2.2.2) I G := by
  exact (compilePieceAt_poly 2).of_enc_eq (fun _ => by unfold compilePiece; rfl)

theorem pieces_poly : ComputableInPolyTime pieces D (encList F) := by
  let bodies := (snd E (encPair K (encPair F (encList F)))).snd'
  exact (cons' bodies.fst' bodies.snd').of_enc_eq (fun _ => by unfold pieces; rfl)

theorem pieceReports_poly : ComputableInPolyTime (fun p : Nat × Shared.Layout => pieceReports p.1 p.2)
    (encPair U D) (encList G) := by
  let data := snd U D
  let input := fst (encPair U D) F
  let f := snd (encPair U D) F
  let args := input.fst'.prod (input.snd'.fst'.prod (input.snd'.snd'.fst'.prod f))
  exact (mapWithInput (f := fun (p : Nat × Shared.Layout) f => compilePiece p.1 p.2.1 p.2.2.1 f)
    (pieces_poly.comp data) (compilePiece_poly.comp args)).of_enc_eq (fun _ => by unfold pieceReports; rfl)

theorem assemble_poly : ComputableInPolyTime (fun p : Ports.Ends × List (Option (CNF Nat)) => assemble p.1 p.2)
    (encPair E (encList G)) G := by
  let z := encPair E (encList G)
  let rows := snd E (encList G)
  let item := snd z G
  have ready := allWithInput (test := fun (_ : Ports.Ends × List (Option (CNF Nat))) r => r.isSome)
    rows (optionIsSome item)
  have get := (optionGetD encCNF).comp (item.prod (const []))
  have result := flatMapWithInput (f := fun (_ : Ports.Ends × List (Option (CNF Nat))) r => r.getD []) rows get
  let pins := fst E (encList G)
  have hi := cons' (pins.fst'.prod (const (encOut := B) true)) (const (encOut := C) [])
  have lo := cons' (pins.snd'.prod (const (encOut := B) false)) (const (encOut := C) [])
  have full := cons' hi (cons' lo result)
  exact (ready.ite ((optionSome encCNF).comp full) (const none)).of_enc_eq
    (fun _ => by unfold assemble; rfl)

theorem compile_poly : ComputableInPolyTime (fun p : Nat × (Query × List Nat) => compile p.1 p.2.1 p.2.2)
    X G := by
  let orig := snd U (encPair Q K)
  have config := Shared.layout_poly.comp (orig.fst'.prod (boundaryNames_poly.comp orig))
  have reports := pieceReports_poly.comp ((fst U (encPair Q K)).prod config)
  exact (assemble_poly.comp (orig.fst'.snd'.prod reports)).of_enc_eq (fun _ => by unfold compile; rfl)

theorem solve_poly : ComputableInPolyTime (fun p : Nat × (Query × List Nat) => solve p.1 p.2.1 p.2.2) X O := by
  exact optionMapWithInput (f := fun (_ : Nat × (Query × List Nat)) g => TwoSAT.solve g)
    compile_poly (TwoSAT.computableInPolyTime_solve.comp (snd X encCNF))

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Binary
