import ResidualScopeGuardAnchorStar
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-! Charge the factorized fiber test and the row-budget check on binary encodings. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorStar

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev S := encPair L (encPair R R)
private abbrev V := encList N
private abbrev E := encPair S V
private abbrev K := encPair S N

private theorem negate_poly : ComputableInPolyTime NAEChain.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem emits_poly : ComputableInPolyTime (fun t : Lit × (Lit × Lit) => emits t.1 t.2.1 t.2.2)
    (encPair L (encPair L L)) C := by
  let head := fst L (encPair L L)
  let tail := snd L (encPair L L)
  have row := cons' head (cons' tail.fst' (cons' tail.snd' (const [])))
  exact cons' row (cons' ((map negate_poly).comp row) (const []))

private abbrev P := encPair S L

private theorem readTriple_poly : ComputableInPolyTime (fun p : (Boundary × Lit) × Lit => (p.1.1.1,p.1.2,p.2))
    (encPair P L) (encPair L (encPair L L)) := by
  let whole := fst P L
  exact whole.fst'.fst'.prod (whole.snd'.prod (snd P L))

private theorem summarizeRight_poly : ComputableInPolyTime
    (fun p : Boundary × Lit => p.1.2.2.flatMap (emits p.1.1 p.2)) P C := by
  let read := (fst S L).snd'.snd'
  let step := emits_poly.comp readTriple_poly
  exact flatMapWithInput (encA := L) (encB := R) (encIn := P)
    (f := fun (p : Boundary × Lit) (r : Lit) => emits p.1.1 p.2 r) read step

theorem summary_poly : ComputableInPolyTime (fun p : Boundary => summary p.1 p.2.1 p.2.2) S C := by
  unfold summary
  let read := (snd L (encPair R R)).fst'
  exact flatMapWithInput (encA := L) (encB := R) (encIn := S)
    (f := fun (p : Boundary) (l : Lit) => p.2.2.flatMap (emits p.1 l)) read summarizeRight_poly

theorem fitsCap_poly : ComputableInPolyTime fitsCap K B := by
  let lists := (fst S N).snd'
  have left := (length_list_binary L).comp lists.fst'
  have right := (length_list_binary L).comp lists.snd'
  exact binary_le' (binary_mul' (binary_mul' (const 2) left) right) (snd S N)

theorem capped_poly : ComputableInPolyTime capped K (encOption C) :=
  fitsCap_poly.ite ((optionSome C).comp (summary_poly.comp (fst S N))) (const none)

private theorem readLit_poly : ComputableInPolyTime
    (fun p : List Nat × Lit => p.2.eval (fun v => p.1.contains v)) (encPair V L) B := by
  let lit := snd V L
  exact beq (contains (fst V L) lit.fst') lit.snd'

theorem evalFiber_poly : ComputableInPolyTime evalFiber E B := by
  let P := encPair E B
  let whole := fst P L
  let data := whole.fst'
  let anchor := whole.snd'
  have value := readLit_poly.comp (data.snd'.prod (snd P L))
  have test := bool_not.comp (beq value anchor)
  have left := allWithInput
    (test := fun (p : (Boundary × List Nat) × Bool) (l : Lit) => l.eval (fun v => p.1.2.contains v) != p.2)
    (fst E B).fst'.snd'.fst' test
  have right := allWithInput
    (test := fun (p : (Boundary × List Nat) × Bool) (l : Lit) => l.eval (fun v => p.1.2.contains v) != p.2)
    (fst E B).fst'.snd'.snd' test
  have a := readLit_poly.comp ((snd S V).prod (fst S V).fst')
  exact (bool_or' left right).comp (id'.prod a)

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorStar
