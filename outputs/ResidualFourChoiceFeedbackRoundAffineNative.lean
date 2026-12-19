import ResidualFourChoiceFeedbackRoundAffine

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineSharedElimination

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime Update.accepts Update.install

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev K := encPair L L
private abbrev E := encPair K (encPair C B)
private abbrev S := encList E
private abbrev G := XORSAT.encoding
private abbrev Q := encPair C Update.encBook
private abbrev P := encPair Q S
private abbrev T := encPair S B
private abbrev A := Update.encStage

theorem sharedBook_poly : ComputableInPolyTime sharedBook Update.encBook SharedAffineDenialReplay.encBook := by
  let word := XORSAT.Dense.encRow
  let stamped := encPair N word
  let stamps := encList stamped
  let book := Update.encBook
  let base := fst book N
  let names := fst (encList N) (encPair (encList (encOption word)) B)
  let coords := SignedAffineStamps.stamp_poly.comp ((base.snd'.fst'.prod base.fst').prod (snd book N))
  have rows : ComputableInPolyTime (fun b : Update.Book => b.1.map (SignedAffineStamps.stamp b.2.1 b.1)) book stamps :=
    mapWithInput names coords
  let stored := fst stamps B
  let len := (length_list stamped).comp stored
  let bit := snd stamps B
  exact (len.prod (bit.prod stored)).comp (rows.prod (snd (encList N) (encPair (encList (encOption word)) B)).snd')

theorem stockFrom_poly : ComputableInPolyTime (fun p : CNF Nat × Update.Book => stockFrom p.1 p.2)
    (encPair C Update.encBook) S := by
  let env := encPair C (encPair SharedAffineDenialReplay.encBook C)
  let input := encPair C env
  let setup := snd C env
  let known := fst C Update.encBook
  let names := (CNF.computableInPolyTime_distinctVars N).comp known
  let catalog := PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp names
  let built := known.prod ((sharedBook_poly.comp (snd C Update.encBook)).prod catalog)
  have scan : ComputableInPolyTime (fun p : CNF Nat × AffineCache.Setup => (keys p.1).map (AffineCache.entry p.2)) input S :=
    mapWithInput (f := fun (p : CNF Nat × AffineCache.Setup) k => AffineCache.entry p.2 k)
      (keys_poly.comp (fst C env)) (AffineCache.entry_poly.comp ((setup.comp (fst input K)).prod (snd input K)))
  exact scan.comp (known.prod built)

theorem basis_poly : ComputableInPolyTime basis C Q := by
  let ordinary := (fst C C).comp LocalBinary.start_poly
  exact ordinary.prod (Update.prepare_poly.comp AffineCache.core_poly)

theorem scopedHull_poly :
    ComputableInPolyTime (fun p : List Nat × CNF Nat => scopedHull p.1 p.2) (encPair (encList N) C) G := by
  let I := encPair (encList N) C
  let X := encAffineEquation N
  let outer := fst (encPair I X) N
  let v := snd (encPair I X) N
  have names : ComputableInPolyTime (fun e : AffineEquation Nat => e.vars) X (encList N) := by fun_prop
  have carries : ComputableInPolyTime (fun p : (List Nat × CNF Nat) × AffineEquation Nat =>
      p.2.vars.all p.1.1.contains) (encPair I X) B :=
    allWithInput (test := fun (p : (List Nat × CNF Nat) × AffineEquation Nat) v => p.1.1.contains v)
      (names.comp (snd I X)) (contains outer.fst'.fst' v)
  exact filterWithInput (test := fun (p : List Nat × CNF Nat) e => e.vars.all p.1.contains)
    (AffineFrameConsequences.hull_poly.comp (snd (encList N) C)) carries

theorem stage_poly :
    ComputableInPolyTime (fun p : Basis × CNF Nat => stage p.1 p.2) (encPair Q C) A := by
  let b := fst Q C
  let both := listAppend' b.fst' (snd Q C)
  let delta := scopedHull_poly.comp (b.snd'.fst'.prod both)
  exact Update.install_poly.comp (b.snd'.prod delta)

theorem pinSystem_poly : ComputableInPolyTime pinSystem K G := by
  let first := PhaseJoin.AffineClauseLearning.pin_poly.comp (fst L L)
  let second := PhaseJoin.AffineClauseLearning.pin_poly.comp (snd L L)
  exact cons' first (cons' second (const []))

theorem step_poly :
    ComputableInPolyTime (fun p : Plan × Stock => step p.1 p.2) (encPair P S) S := by
  let I := encPair P S
  let J := encPair I C
  let W := encPair J A
  let env := fst W E
  let e := snd W E
  let known := contains env.fst'.fst'.snd' e
  let fromBinary := beq (Feedback.reply_poly.comp (e.prod env.fst'.snd'))
    (const (encOut := encOption B) (some false))
  let fromAffine := bool_not.comp (Update.accepts_poly.comp
    (env.snd'.prod (pinSystem_poly.comp e.fst')))
  let stock := (fst J A).fst'.fst'.snd'
  let filter := filterWithInput (test := fun (p : ((Plan × Stock) × CNF Nat) × Update.Stage) e =>
      p.1.1.2.contains e || (reply e p.1.2 == some false) ||
        !Update.accepts p.2 (pinSystem e.1))
    stock (bool_or' (bool_or' known fromBinary) fromAffine)
  let live := Update.accepts_poly.comp ((snd J A).prod (const (encOut := G) []))
  let withRows := id'.prod (Feedback.denials_poly.comp (snd P S))
  let withStage := id'.prod (stage_poly.comp ((fst I C).fst'.fst'.prod (snd I C)))
  exact (live.ite filter stock).comp (withStage.comp withRows)

theorem tick_poly :
    ComputableInPolyTime (fun p : Plan × (Stock × Bool) => tick p.1 p.2) (encPair P T) T := by
  let current := snd P T
  let next := step_poly.comp ((fst P T).prod current.fst')
  let both := next.prod current.fst'
  let count := length_list E
  let stopped := beq (count.comp (fst S S)) (count.comp (snd S S))
  exact current.snd'.ite current (((fst S S).prod stopped).comp both)

theorem close_poly : ComputableInPolyTime close P S := by
  let count := (length_list E).comp (snd Q S)
  have traced : ComputableInPolyTime (fun p : Plan => trace p p.2.length) P T := by
    have bound : PolyBounded (fun p : Plan => (P p).length)
        (fun p => 2 * (S p.2).length + 2) :=
      ((PolyBounded.const 2).mul (snd Q S).polyBounded_length).add (.const 2)
    apply iterateWith (par := id) (step := tick) id' count (const (encOut := T) ([],false)) tick_poly bound
    intro p n _
    have short := length_encList_sublist E (trace_sublist p n)
    change (S (trace p n).1).length ≤ (S p.2).length at short
    have bit (b : Bool) : (B b).length = 1 := by cases b <;> rfl
    change (T (trace p n)).length ≤ 2 * (S p.2).length + 2
    simp only [T,length_encPair,bit]
    omega
  exact (fst S B).comp traced

theorem finish_poly : ComputableInPolyTime finish P B := by
  let bank := Feedback.denials_poly.comp close_poly
  let shared := stage_poly.comp ((fst Q S).prod bank)
  exact bool_not.comp (Update.accepts_poly.comp (shared.prod (const (encOut := G) [])))

theorem refutes_poly : ComputableInPolyTime refutes C B := by
  let b := snd C Q
  let first := stage_poly.comp (b.prod (const (encOut := C) []))
  let live := Update.accepts_poly.comp (first.prod (const (encOut := G) []))
  let run := finish_poly.comp (b.prod (stockFrom_poly.comp ((fst C Q).prod b.snd')))
  exact widthCheck_poly.ite ((live.ite run (const true)).comp (id'.prod basis_poly)) (const true)

def solve (f : CNF Nat) : Option Bool :=
  if refutes f then some false else AffineCache.solve f

theorem solve_exact : Correct solve := by
  intro f b hit
  by_cases bad : refutes f = true
  · have eq : false = b := by simpa [solve,bad] using hit
    exact iff_of_false (eq ▸ Bool.false_ne_true) (refutes_sound bad)
  · exact AffineCache.solve_exact f b (by simpa [solve,bad] using hit)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  refutes_poly.ite (const (some false)) AffineCache.solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine
