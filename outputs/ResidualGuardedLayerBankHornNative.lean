import ResidualGuardedLayerBankHorn

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encodeBank
private abbrev Q := encodeQuery
private abbrev V := encList N
private abbrev Bits := List Nat

private theorem candidates_poly : ComputableInPolyTime candidates C C :=
  (filter (bool_not.comp HornPair.tautology_poly)).comp (map (AutarkyProfile.dedup_poly L))

private theorem contained_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => contained p.1 p.2)
    (encPair R R) B := by
  let arg := encPair R R
  exact allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l) (fst R R)
    (contains (fst arg L).snd' (snd arg L))

private theorem dominates_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => dominates p.1 p.2)
    (encPair R R) B := by
  let len := length_list L
  exact bool_and' (unary_lt' (len.comp (fst R R)) (len.comp (snd R R))) contained_poly

private theorem filterPrune_poly : ComputableInPolyTime (fun p : Plan => p.filter fun r => !(p.any fun s => dominates s r)) C C := by
  let arg := encPair C R
  have compare : ComputableInPolyTime (fun p : (Plan × Clause Nat) × Clause Nat => dominates p.2 p.1.2)
      (encPair arg R) B := dominates_poly.comp ((snd arg R).prod (fst arg R).snd')
  have possible := anyWithInput (test := fun (p : Plan × Clause Nat) s => dominates s p.2) (fst C R) compare
  exact filterWithInput (test := fun (p : Plan) r => !(p.any fun s => dominates s r)) id' (bool_not.comp possible)

theorem prune_poly : ComputableInPolyTime prune C C := filterPrune_poly.comp candidates_poly

theorem normalize_poly : ComputableInPolyTime normalize Q Q :=
  (fst C P).prod ((map prune_poly).comp (snd C P))

private theorem guardList_poly : ComputableInPolyTime guardList P R := by
  have flattening (ps : Plans) : ps.flatten.flatten = guardList ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa [guardList] using congrArg (p.flatten ++ ·) ih
  exact ((flatten L).comp (flatten R)).of_enc_eq (fun ps => congrArg R (flattening ps).symm)

private theorem unitRows_poly : ComputableInPolyTime unitRows R C :=
  map (cons' (id' (encIn := L)) (const ([] : Clause Nat) (encOut := R)))

theorem board_poly : ComputableInPolyTime board Q C :=
  listAppend' (PhaseJoin.Cofactor.HornBlock.Orientation.checks_poly.comp (fst C P))
    (unitRows_poly.comp (guardList_poly.comp (snd C P)))

private theorem litBits_poly : ComputableInPolyTime (fun p : Bits × Literal Nat => p.2.eval p.1.contains)
    (encPair V L) B := by
  let names := fst V L
  let l := snd V L
  exact beq (contains names l.fst') l.snd'

private theorem clauseBits_poly : ComputableInPolyTime (fun p : Bits × Clause Nat => p.2.eval p.1.contains)
    (encPair V R) B := by
  let H := encPair V R
  exact anyWithInput (test := fun (p : Bits × Clause Nat) (l : Literal Nat) => l.eval p.1.contains) (snd V R)
    (litBits_poly.comp ((fst H L).fst'.prod (snd H L)))

private theorem formulaBits_poly : ComputableInPolyTime (fun p : CNF Nat × Bits => p.1.eval p.2.contains)
    (encPair C V) B := by
  let H := encPair C V
  exact allWithInput (test := fun (p : CNF Nat × Bits) r => r.eval p.2.contains) (fst C V)
    (clauseBits_poly.comp ((fst H R).snd'.prod (snd H R)))

private abbrev Model := Bits × Bits
private abbrev M := encPair V V

private theorem originalBit_poly : ComputableInPolyTime
    (fun p : Model × Literal Nat => p.2.eval (PolarityChange.assignment p.1.1.contains p.1.2.contains))
    (encPair M L) B := by
  let names := fst M L
  let l := snd M L
  let mask := contains names.fst' l.fst'
  let value := contains names.snd' l.fst'
  exact beq (mask.ite (bool_not.comp value) value) l.snd'

private theorem term_poly : ComputableInPolyTime
    (fun p : Model × Clause Nat => p.2.all (Literal.eval (PolarityChange.assignment p.1.1.contains p.1.2.contains)))
    (encPair M R) B := by
  let H := encPair M R
  exact allWithInput (test := fun (p : Model × Clause Nat) (l : Literal Nat) => l.eval (PolarityChange.assignment p.1.1.contains p.1.2.contains))
    (snd M R) (originalBit_poly.comp ((fst H L).fst'.prod (snd H L)))

private theorem cut_poly : ComputableInPolyTime
    (fun p : Model × Plan => checkedCut p.2 (PolarityChange.assignment p.1.1.contains p.1.2.contains))
    (encPair M C) B := by
  let H := encPair M C
  exact anyWithInput (test := fun (p : Model × Plan) r => r.all (Literal.eval (PolarityChange.assignment p.1.1.contains p.1.2.contains)))
    (snd M C) (term_poly.comp ((fst H R).fst'.prod (snd H R)))

private theorem allCuts_poly : ComputableInPolyTime
    (fun p : Model × Plans => p.2.all fun r => checkedCut r (PolarityChange.assignment p.1.1.contains p.1.2.contains))
    (encPair M P) B := by
  let H := encPair M P
  exact allWithInput (test := fun (p : Model × Plans) r => checkedCut r (PolarityChange.assignment p.1.1.contains p.1.2.contains))
    (snd M P) (cut_poly.comp ((fst H C).fst'.prod (snd H C)))

private theorem paint_poly : ComputableInPolyTime
    (fun p : Query × Bits => PolarityChange.formula p.2.contains p.1.1) (encPair Q V) C := by
  have tag := (snd Q V).prod (fst Q V).fst'
  exact (PolarityChange.formula_poly (contains (fst V N) (snd V N))).comp tag

private abbrev Painted := CNF Nat × (Plans × Bits)
private abbrev G := encPair C (encPair P V)

private theorem decidePainted_poly : ComputableInPolyTime (fun p : Painted × Bits =>
    p.1.1.eval p.2.contains && p.1.2.1.all fun r => checkedCut r (PolarityChange.assignment p.1.2.2.contains p.2.contains))
    (encPair G V) B := by
  let p := fst G V
  let force := snd G V
  let filter := formulaBits_poly.comp (p.fst'.prod force)
  let bank := allCuts_poly.comp ((p.snd'.snd'.prod force).prod p.snd'.fst')
  exact bool_and' filter bank

theorem test_poly : ComputableInPolyTime (fun p : Query × Bits => test p.1 p.2) (encPair Q V) B := by
  have prepare := paint_poly.prod ((fst Q V).snd'.prod (snd Q V))
  have forced := HornSAT.computableInPolyTime_forced.comp (fst C (encPair P V))
  exact (decidePainted_poly.comp (id'.prod forced)).comp prepare

attribute [local irreducible] TwoSAT.assignment HornSAT.forced test board normalize BinaryFrameMonomials.center

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  let compiled := encPair Q C
  let q := fst compiled V
  let mask := snd compiled V
  let ready := formulaBits_poly.comp (q.snd'.prod mask)
  let decision := test_poly.comp (q.fst'.prod mask)
  let configured := (id' (encIn := compiled)).prod (BinaryFrameMonomials.center_poly.comp (snd Q C))
  have run := (ready.ite ((optionSome B).comp decision) (const none)).comp configured
  exact (run.comp ((id' (encIn := Q)).prod board_poly) |>.comp normalize_poly).of_enc_eq (fun _ => rfl)

theorem checked_poly : ComputableInPolyTime checked (encPair C Q) (encOption B) :=
  (beq (fst C Q) (source_poly.comp (snd C Q))).ite (solve_poly.comp (snd C Q)) (const none)

end CanonicalResidual.GuardedLayerCut.Bank.Horn
