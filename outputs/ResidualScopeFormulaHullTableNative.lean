import ResidualScopeFormulaHullTableDecision
import ResidualScopeAffineFeedbackNative
import ResidualSameScopeNative

/-! The exact table, the positive witness, and the eight-probe recognizer have binary polynomial time. -/
namespace CanonicalResidual.PinSummary.ClauseHull.Formula.TableHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (Table scope value words)
open ScopeConsistency (Names Word)
open PhaseJoin.AffineRows (encSystem)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev NS := encList N
private abbrev W := encList B
private abbrev WS := encList W
private abbrev S := encPair NS W
private abbrev T := encPair NS WS
private abbrev M := encPair S R
private abbrev F := encPair C NS
private abbrev E := encPair (encPair C N) (encPair C C)
private abbrev O := encOption B

private theorem compatible_poly :
    ComputableInPolyTime (fun p : (Names × Word) × Clause Nat => compatible p.1.1 p.1.2 p.2) M B := by
  let arg := fst M L
  let l := snd M L
  let s := arg.fst'
  let touched := contains s.fst' l.fst'
  let bit := SameScopeTrim.value_poly.comp (s.prod l.fst')
  have lit : ComputableInPolyTime
      (fun p : ((Names × Word) × Clause Nat) × Lit =>
        !p.1.1.1.contains p.2.1 || (value p.1.1.1 p.1.1.2 p.2.1 != p.2.2))
      (encPair M L) B := bool_or' (bool_not.comp touched) (bool_not.comp (beq bit l.snd'))
  exact allWithInput (test := fun p l => !p.1.1.contains l.1 || (value p.1.1 p.1.2 l.1 != l.2))
    (snd S R) lit

private theorem anchor_poly : ComputableInPolyTime anchor C NS := by
  have head : ComputableInPolyTime (fun f : CNF Nat => f.getD 0 []) C R := by
    change ComputableInPolyTime _ (encList R) R
    simpa only [List.getD_eq_getElem?_getD] using listGetDWithInput id' (const 0) ([] : Clause Nat)
  exact (map (fst N B)).comp head

private theorem projected_poly : ComputableInPolyTime projected C T := by
  have hit : ComputableInPolyTime (fun p : (CNF Nat × Names) × Word => p.1.1.any (compatible p.1.2 p.2))
      (encPair F W) B := by
    let p := fst (encPair F W) R
    let r := snd (encPair F W) R
    have state : ComputableInPolyTime
        (fun p : ((CNF Nat × Names) × Word) × Clause Nat => ((p.1.1.2,p.1.2),p.2))
        (encPair (encPair F W) R) M :=
      (p.fst'.snd'.prod p.snd').prod r
    exact anyWithInput (test := fun (p : (CNF Nat × Names) × Word) r => compatible p.1.2 p.2 r)
      (fst F W).fst' (compatible_poly.comp state)
  have offered := filterWithInput (test := fun (p : CNF Nat × Names) w => p.1.any (compatible p.2 w))
    (const (encOut := WS) words) hit
  exact ((snd C NS).prod offered).comp (id'.prod anchor_poly)

private theorem saturate_poly : ComputableInPolyTime saturate T T := by
  let board := ScopeAffineSamples.board_poly.comp (cons' (id' (encIn := T)) (const []))
  let projected := ScopeAffineFeedback.projectFor_poly.comp (board.prod id')
  have selected := filterWithInput (test := fun (p : XORSAT.System × Table) w =>
    ScopeAffineFeedback.testWord p.1 p.2 w) (const (encOut := WS) words)
    ScopeAffineFeedback.testWord_poly
  exact (fst NS WS).prod (selected.comp (projected.prod id'))

theorem table_poly : ComputableInPolyTime table C T :=
  saturate_poly.comp (projected_poly.comp Formula.effective_poly)

private theorem pins_poly : ComputableInPolyTime (fun p : Names × Word => pins p.1 p.2) S R := by
  let v := snd S N
  exact mapWithInput (f := fun (p : Names × Word) v => (v,value p.1 p.2 v))
    (fst NS W) (v.prod SameScopeTrim.value_poly)

private theorem outsideTable_poly :
    ComputableInPolyTime (fun t : Table =>
      (words.find? (fun w => !t.2.contains w)).map (pins t.1)) T (encOption R) := by
  let c := contains (fst T W).snd' (snd T W)
  have search := findWithInput (test := fun (t : Table) w => !t.2.contains w)
    (const (encOut := WS) words) (bool_not.comp c)
  have p := pins_poly.comp ((fst T W).fst'.prod (snd T W))
  exact (optionElimWithInput (body := fun (t : Table) w => some (pins t.1 w))
    search (const (encOut := encOption R) none) ((optionSome R).comp p)).of_enc_eq
      (fun t => by cases words.find? (fun w => !t.2.contains w) <;> simp)

theorem outside_poly : ComputableInPolyTime outside C (encOption R) :=
  outsideTable_poly.comp table_poly

private theorem probe_poly :
    ComputableInPolyTime (fun p : (Prepared × Names) × Word => probe p.1.1 p.1.2 p.2)
      (encPair (encPair E NS) W) B := by
  let arg := fst (encPair E NS) W
  let p := arg.fst'
  let word := snd (encPair E NS) W
  let payload := arg.snd'.prod word
  let bit := SameScopeTrim.value_poly.comp (payload.prod p.fst'.snd')
  let root := bit.ite p.snd'.snd' p.snd'.fst'
  have unit : ComputableInPolyTime (fun l : Lit => [l]) L R := cons' id' (const [])
  let assumptions := (map unit).comp (pins_poly.comp payload)
  exact TwoSAT.computableInPolyTime_solve.comp (listAppend' root assumptions)

set_option maxHeartbeats 650000 in
private theorem scan_poly :
    ComputableInPolyTime (fun p : Prepared × Table => scan p.1 p.2) (encPair E T) B := by
  let x := fst (encPair E T) W
  let w := snd (encPair E T) W
  have packed : ComputableInPolyTime
      (fun p : (Prepared × Table) × Word => ((p.1.1,p.1.2.1),p.2))
      (encPair (encPair E T) W) (encPair (encPair E NS) W) :=
    (x.fst'.prod x.snd'.fst').prod w
  have check : ComputableInPolyTime
      (fun p : (Prepared × Table) × Word => probe p.1.1 p.1.2.1 p.2)
      (encPair (encPair E T) W) B :=
    ComputableInPolyTime.comp (encMid := encPair (encPair E NS) W)
      (f := fun p : (Prepared × Names) × Word => probe p.1.1 p.1.2 p.2)
      (g := fun p : (Prepared × Table) × Word => ((p.1.1,p.1.2.1),p.2)) probe_poly packed
  have rows : ComputableInPolyTime (fun p : Prepared × Table => p.2.2) (encPair E T) WS :=
    ComputableInPolyTime.snd' (enc₁ := NS) (enc₂ := WS) (snd E T)
  exact anyWithInput (encIn := encPair E T) (encA := W)
    (test := fun (p : Prepared × Table) w => probe p.1 p.2.1 w) rows check

private theorem runEffective_poly : ComputableInPolyTime runEffective C O := by
  have empty : ComputableInPolyTime (fun f : CNF Nat => f.isEmpty) C B := by fun_prop
  have fallback := empty.ite (const (some true)) (const (encOut := O) none)
  have view := (saturate_poly.comp projected_poly).comp (fst C L)
  have packed : ComputableInPolyTime (fun p : CNF Nat × Lit => (p.1,p.2.1)) (encPair C L)
      (encPair C N) := (fst C L).prod (snd C L).fst'
  have checked := scan_poly.comp ((Formula.prepare_poly.comp packed).prod view)
  exact optionElimWithInput (body := fun (f : CNF Nat) (l : Lit) =>
    some (!(scan (prepare f l.1) (saturate (projected f)))))
    CommonPivot.find_poly fallback ((optionSome B).comp (bool_not.comp checked))

theorem run_poly : ComputableInPolyTime run C O := runEffective_poly.comp Formula.effective_poly

theorem decideKnownSat_poly : ComputableInPolyTime decideKnownSat C B :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => b) run_poly (const false) (snd C B)).of_enc_eq
    (fun f => by cases h : run f <;> simp [decideKnownSat,h])

end CanonicalResidual.PinSummary.ClauseHull.Formula.TableHull
