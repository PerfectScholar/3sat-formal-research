import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathUnorderedRecover

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4450

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev FF := encPair F F
private abbrev PreparedCode := encPair V F
private abbrev Request := encPair PreparedCode E
private abbrev Banks := encList encBank

theorem matchesRow_poly : ComputableInPolyTime matchesRow (encPair R R) B := by
  let p := fst (encPair R R) L
  let x := snd (encPair R R) L
  let one := allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l)
    (fst R R) (contains p.snd' x)
  let two := allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.1.contains l)
    (snd R R) (contains p.fst' x)
  exact bool_and' one two

private theorem covered_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => covered p.1 p.2) FF B := by
  let front := fst (encPair FF R) R
  let probe := snd (encPair FF R) R
  let clauseMatch := matchesRow_poly.comp (front.snd'.prod probe)
  let someRow := anyWithInput
    (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) d => matchesRow (p.2,d))
    (fst FF R).snd' clauseMatch
  exact allWithInput (test := fun (p : CNF Nat × CNF Nat) c => p.2.any (fun d => matchesRow (c,d)))
    (fst F F) someRow

theorem matches_poly : ComputableInPolyTime sameSupport FF B :=
  bool_and' covered_poly (covered_poly.comp ((snd F F).prod (fst F F)))

theorem vertices_poly : ComputableInPolyTime vertices F V := by
  let name := binary_div' (fst N B) (const 3)
  exact (AutarkyProfile.dedup_poly N).comp ((map name).comp (flatten L))

private theorem binary_poly : ComputableInPolyTime OneMiddle.binaryPart F F := by
  have narrow : ComputableInPolyTime OneMiddle.narrow R B :=
    (unary_le' (length_list L) (const (encOut := U) 2)).of_enc_eq (fun _ => by simp [OneMiddle.narrow])
  exact filter narrow

private theorem prepare_poly : ComputableInPolyTime prepare F PreparedCode :=
  vertices_poly.prod binary_poly

private theorem zeroLit_poly : ComputableInPolyTime zeroLit N L :=
  (binary_mul' (const 3) id').prod (const false)

theorem readsAdjacent_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat × Nat => readsAdjacent p.1 p.2.1 p.2.2) (encPair F E) B := by
  let load := snd F E
  let distinct := bool_not.comp (beq load.fst' load.snd')
  let p := fst (encPair F E) R
  let r := snd (encPair F E) R
  let u := zeroLit_poly.comp p.snd'.fst'
  let v := zeroLit_poly.comp p.snd'.snd'
  let shared := bool_and' (contains r u) (contains r v)
  let one := anyWithInput (test := fun (p : CNF Nat × Nat × Nat) r =>
    r.contains (zeroLit p.2.1) && r.contains (zeroLit p.2.2)) (fst F E) shared
  exact bool_and' distinct one

private theorem oldAt_poly : ComputableInPolyTime (fun p : Prepared × Nat × Nat => oldAt p.1 p.2.1 p.2.2)
    Request N := by
  let p := fst Request N
  let v := snd Request N
  let within := binary_lt' v p.snd'.fst'
  let t := readsAdjacent_poly.comp (p.fst'.snd'.prod (p.snd'.snd'.prod v))
  let candidate := findWithInput
    (test := fun (p : Prepared × Nat × Nat) v => sees p.1.2 p.2.1 p.2.2 v)
    (fst PreparedCode E).fst' (bool_and' within t)
  exact optionGetDWithInput candidate (const 0)

private theorem probe_poly (left : Bool) : ComputableInPolyTime (fun p : Nat × Nat => probe p.1 p.2 left) E N :=
  binary_add' (binary_add' (fst N N) (binary_mul' (const 21) (snd N N))) (const (innerSlot left-1))

private theorem readEdge_poly : ComputableInPolyTime (fun p : Prepared × Nat × Nat => readEdge p.1 p.2.1 p.2.2)
    Request E := by
  let one (left : Bool) := oldAt_poly.comp ((fst PreparedCode E).prod
    ((snd PreparedCode E).fst'.prod ((probe_poly left).comp (snd PreparedCode E))))
  exact (one true).prod (one false)

theorem edgesAt_poly : ComputableInPolyTime (fun p : Prepared × Nat => edgesAt p.1 p.2)
    (encPair PreparedCode N) Es := by
  let I := encPair PreparedCode N
  let b := fst I U
  let i := unary_to_binary.comp (snd I U)
  let count := (length_list R).comp (fst PreparedCode N).snd'
  let slots := unary_range' (unary_div' count (const stride))
  let call := readEdge_poly.comp (b.fst'.prod (b.snd'.prod i))
  exact (mapWithInput (f := fun (p : Prepared × Nat) i => readEdge p.1 p.2 i) slots call).of_enc_eq
    (fun _ => by simp [edgesAt])

private abbrev Context := encPair F PreparedCode
private abbrev Trial := encPair Context N

attribute [local irreducible] ComputableInPolyTime encPair encList decodeBank edgesAt rawBank sameSupport in
private theorem tryLimit_poly : ComputableInPolyTime (fun p : (CNF Nat × Prepared) × Nat => tryLimit p.1.1 p.1.2 p.2)
    Trial Banks := by
  let context := fst Context N
  let limit := binary_add' (snd Context N) (const 1)
  have read : ComputableInPolyTime (fun p : (CNF Nat × Prepared) × Nat => bankAt p.1.2 (p.2+1)) Trial encBank :=
    decodeBank_poly.comp (edgesAt_poly.comp (context.snd'.prod limit))
  let represented := rawBank_poly.comp (snd F encBank)
  let accept := matches_poly.comp ((fst F encBank).prod represented)
  let keep := cons' (snd F encBank) (const (encOut := Banks) [])
  have step : ComputableInPolyTime (fun p : CNF Nat × Bank =>
      if sameSupport (p.1,rawBank p.2) then [p.2] else []) (encPair F encBank) Banks :=
    accept.ite keep (const (encOut := Banks) [])
  have args : ComputableInPolyTime (fun p : (CNF Nat × Prepared) × Nat =>
      (p.1.1,bankAt p.1.2 (p.2+1))) Trial (encPair F encBank) := context.fst'.prod read
  exact (step.comp args).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList tryLimit prepare in
theorem candidates_poly : ComputableInPolyTime candidates F Banks := by
  have scan : ComputableInPolyTime (fun p : CNF Nat × Prepared =>
      p.2.1.flatMap (tryLimit p.1 p.2)) Context Banks :=
    flatMapWithInput (f := fun (p : CNF Nat × Prepared) v => tryLimit p.1 p.2 v)
      (snd F PreparedCode).fst' tryLimit_poly
  have args : ComputableInPolyTime (fun f : CNF Nat => (f,prepare f)) F Context :=
    (id' (encIn := F)).prod prepare_poly
  exact (scan.comp args).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList candidates Symbolic.attempt in
theorem attempt_poly : ComputableInPolyTime attempt F (encOption encBool) := by
  let payload := (const (encOut := encSystem) []).prod (snd F encBank)
  have offer : ComputableInPolyTime (fun p : CNF Nat × Bank => Symbolic.attempt ([],p.2))
    (encPair F encBank) (encOption encBool) := Symbolic.attempt_poly.comp payload
  exact (findSome_poly candidates_poly offer).of_enc_eq (fun _ => rfl)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered
