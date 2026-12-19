import ResidualProjectedAffineDeficiencyCore
import ResidualProjectedAffineHallCoreNative
import ResidualProjectedScopeAffineFeedbackNative

namespace CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.CNFPinHall.CofactorKeys

set_option maxHeartbeats 4800000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev X := encOption N
private abbrev Q := encPair C X
private abbrev ColorCode := encPair U L
private abbrev Menu := encList ColorCode
private abbrev Menus := encList Menu
private abbrev P := encPair Q U
private abbrev K := encPair C U
private abbrev O := encOption B

theorem pool_poly : ComputableInPolyTime pool U Menu := by
  have color : ComputableInPolyTime (fun j : Nat => dummy j) U ColorCode :=
    (unary_add' id' (const 1)).prod (const (0,false))
  exact (map color).comp (unary_range' id')

theorem padded_poly : ComputableInPolyTime padded P Menus := by
  let f := (fst Q U).fst'
  let omitName := (fst Q U).snd'
  let shared := pool_poly.comp (snd Q U)
  let ctx := encPair P Menu
  let c := snd ctx R
  let x := (fst ctx R).fst'.fst'.snd'
  let dummies := (fst ctx R).snd'
  have perRow := listAppend' (choices_poly.comp (c.prod x)) dummies
  have rows := mapWithInput (f := fun (p : ((CNF Nat × Option Nat) × Nat) × List Color) r =>
      choices r p.1.1.2 ++ p.2)
    (f.comp (fst P Menu)) perRow
  exact (rows.comp (id'.prod shared)).of_enc_eq (fun p => by simp [padded,matchRows,List.map_map])

theorem test_poly : ComputableInPolyTime test P B := ChoiceMatching.decideMatch_poly.comp padded_poly

theorem leastPadding_poly : ComputableInPolyTime leastPadding Q U := by
  have m := (length_list R).comp (fst C X)
  let all := unary_range' (unary_add' m (const 1))
  let search := findWithInput (test := fun (p : CNF Nat × Option Nat) k => test (p,k)) all test_poly
  exact optionGetDWithInput search m

def marks (p : CNF Nat × Nat) : List Nat := (allNames p.1).filter (fun v => !test ((p.1,some v),p.2))

def compact (f : CNF Nat) : CNF Nat := retain (f,marks (f,leastPadding (f,none)))

theorem compact_eq_core (f : CNF Nat) : compact f = core f := by
  unfold compact retain core
  apply List.filter_congr
  intro c hc
  apply Bool.eq_iff_iff.mpr
  simp only [keep,List.all_eq_true]
  have key (v : Nat) (hv : v ∈ names c) :
      (marks (f,leastPadding (f,none))).contains v = locked f v := by
    have seen : v ∈ allNames f := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨c,hc,hv⟩)
    apply Bool.eq_iff_iff.mpr
    simp [marks,seen,locked]
  exact ⟨fun good v hv => (key v hv).symm ▸ good v hv,fun good v hv => key v hv ▸ good v hv⟩

theorem compact_exact (f : CNF Nat) : (compact f).Satisfiable ↔ f.Satisfiable := by
  rw [compact_eq_core]
  exact core_sat f

theorem marks_poly : ComputableInPolyTime marks K Ns := by
  have all : ComputableInPolyTime allNames C Ns := (AutarkyProfile.dedup_poly N).comp collect_poly
  let f := (fst K N).fst'
  let v := snd K N
  let d := (fst K N).snd'
  let checked := test_poly.comp ((f.prod ((optionSome N).comp v)).prod d)
  exact filterWithInput (test := fun (p : CNF Nat × Nat) v => !test ((p.1,some v),p.2))
    (all.comp (fst C U)) (bool_not.comp checked)

theorem compact_poly : ComputableInPolyTime compact C C := by
  let measure := leastPadding_poly.comp (id'.prod (const none))
  let selected := marks_poly.comp (id'.prod measure)
  exact retain_poly.comp (id'.prod selected)

def finish (p : CNF Nat × CNF Nat) : Option Bool :=
  (ScopePeel.AffineFeedback.raw p.2).orElse (fun _ =>
    if p.2 == p.1 then none else ScopePeel.AffineFeedback.raw p.1)

def run (f : CNF Nat) : Option Bool := finish (f,compact f)

theorem run_exact {f : CNF Nat} {ans : Bool} (hit : run f = some ans) : ans = true ↔ f.Satisfiable := by
  cases trial : ScopePeel.AffineFeedback.raw (compact f) with
  | some b =>
    have yes : ScopePeel.AffineFeedback.raw (compact f) = some ans := by
      simpa [run,finish,trial] using hit
    exact (ScopePeel.AffineFeedback.raw_exact yes).trans (compact_exact f)
  | none =>
    by_cases same : compact f = f
    · exact ScopePeel.AffineFeedback.raw_exact (by simpa [run,finish,same] using hit)
    · exact ScopePeel.AffineFeedback.raw_exact (by simpa [run,finish,trial,same] using hit)

theorem run_retains {f : CNF Nat} {ans : Bool} (prior : ScopePeel.AffineFeedback.raw f = some ans) :
    run f = some ans := by
  cases trial : ScopePeel.AffineFeedback.raw (compact f) with
  | none =>
    have off : compact f ≠ f := by
      intro same
      rw [same,prior] at trial
      contradiction
    simp [run,finish,trial,off,prior]
  | some b =>
    have same : b = ans := Bool.eq_iff_iff.mpr ((ScopePeel.AffineFeedback.raw_exact trial).trans
      ((compact_exact f).trans (ScopePeel.AffineFeedback.raw_exact prior).symm))
    simp [run,finish,trial,same]

theorem run_poly : ComputableInPolyTime run C O := by
  let I := encPair C C
  let original := fst C C
  let reduced := snd C C
  let prior := ScopePeel.AffineFeedback.raw_poly.comp original
  let trial := ScopePeel.AffineFeedback.raw_poly.comp reduced
  let retry := (beq reduced original).ite (const none) prior
  let branch := optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) b => some b)
    trial retry ((optionSome B).comp (snd I B))
  have finishCode : ComputableInPolyTime finish I O := branch.of_enc_eq
    (fun p => by cases h : ScopePeel.AffineFeedback.raw p.2 <;> simp [finish,h])
  exact finishCode.comp (id'.prod compact_poly)

#print axioms leastPadding_poly
#print axioms compact_exact
#print axioms compact_poly
#print axioms run_exact
#print axioms run_retains
#print axioms run_poly

end CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency
