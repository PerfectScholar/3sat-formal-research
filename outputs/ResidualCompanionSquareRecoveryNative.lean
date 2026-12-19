import ResidualCompanionSquareRecovery
import ResidualProbeNative

namespace CanonicalResidual.CompanionSquare

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedInputResolution (without)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput
  (widthCheck widthCheck_exact widthCheck_poly)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning (Correct)

set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encPair L (encPair N N)
private abbrev Qs := encList Q
private abbrev O := encOption B

private theorem without_poly : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => without p.2 p.1)
    (encPair R L) R := by
  let input := encPair R L
  let target := (fst input L).snd'
  let l := snd input L
  exact filterWithInput (test := fun (p : Clause Nat × Literal Nat) l => l != p.2)
    (fst R L) (bool_not.comp (beq l target))

theorem proposal_poly : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => proposal p.1 p.2)
    (encPair R L) Q := by
  let first := (listGetDWithInput (id' (encIn := R)) (const 0) (0,false)).comp without_poly
  let second := (listGetDWithInput (id' (encIn := R)) (const 1) (0,false)).comp without_poly
  let x := first.fst'
  let y := second.fst'
  let arranged := (binary_le' x y).ite (x.prod y) (y.prod x)
  apply ((snd R L).prod arranged).of_enc_eq
  intro p
  let tail := without p.2 p.1
  let u := (tail.getD 0 (0,false)).1
  let v := (tail.getD 1 (0,false)).1
  change Q (p.2,min u v,max u v) = Q (p.2,if decide (u ≤ v) then (u,v) else (v,u))
  apply congrArg Q
  by_cases h : u ≤ v
  · simp [h]
  · have lower := Nat.le_of_lt (Nat.lt_of_not_ge h)
    simp [h,Nat.min_eq_right lower,Nat.max_eq_left lower]

theorem trials_poly : ComputableInPolyTime trials C Qs := by
  let size := decide_eq' (length_list L) (const (encOut := encUnary) 3)
  have triples : ComputableInPolyTime (fun f : CNF Nat => f.filter fun r => r.length == 3) C C :=
    ComputableInPolyTime.filter size
  let outer := fst (encPair C R) L
  let lit := snd (encPair C R) L
  have row : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.2.map (proposal p.2))
      (encPair C R) Qs :=
    mapWithInput (f := fun (p : CNF Nat × Clause Nat) l => proposal p.2 l)
      (snd C R) (proposal_poly.comp (outer.snd'.prod lit))
  have scan : ComputableInPolyTime
      (fun f : CNF Nat => (f.filter fun r => r.length == 3).flatMap fun r => r.map (proposal r)) C Qs :=
    flatMapWithInput (f := fun (_ : CNF Nat) r => r.map (proposal r)) triples row
  exact (AutarkyProfile.dedup_poly Q).comp scan

private theorem corners_poly : ComputableInPolyTime corners Q C := by
  let kept := fst L (encPair N N)
  let x := (snd L (encPair N N)).fst'
  let y := (snd L (encPair N N)).snd'
  have row (a b : Bool) : ComputableInPolyTime (fun q : Query => corner q a b) Q R :=
    cons' kept (cons' (x.prod (const a)) (cons' (y.prod (const b)) (const [])))
  exact cons' (row false false) (cons' (row false true) (cons' (row true false)
    (cons' (row true true) (const []))))

theorem witnessed_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => witnessed p.1 p.2)
    (encPair C R) B := by
  let q := encPair C R
  let read := fst (encPair q R) L
  let k := snd (encPair q R) L
  have test : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat =>
      p.2.all p.1.2.contains) (encPair q R) B :=
    allWithInput (snd q R) (contains read.fst'.snd' k)
  exact anyWithInput (test := fun (p : CNF Nat × Clause Nat) s => s.all p.2.contains) (fst C R) test

theorem forces_poly : ComputableInPolyTime (fun p : CNF Nat × Query => forces p.1 p.2)
    (encPair C Q) B := by
  let read := fst (encPair C Q) R
  let row := snd (encPair C Q) R
  exact allWithInput (test := fun (p : CNF Nat × Query) c => witnessed p.1 c)
    (corners_poly.comp (snd C Q)) (witnessed_poly.comp (read.fst'.prod row))

theorem additions_poly : ComputableInPolyTime additions C C := by
  let unit := cons' (fst L (encPair N N)) (const (encOut := R) [])
  let accepted := filterWithInput (test := fun f q => forces f q) trials_poly forces_poly
  let distinct := (AutarkyProfile.dedup_poly R).comp ((map unit).comp accepted)
  exact filterWithInput (test := fun (f : CNF Nat) c => !f.contains c) distinct
    (bool_not.comp (contains (fst C R) (snd C R)))

theorem contract_poly : ComputableInPolyTime contract C C :=
  ChainMatching.Layout.clean_poly.comp (listAppend' id' additions_poly)

theorem collapseForMatching_poly : ComputableInPolyTime collapseForMatching C C := by
  let first := OrientedLinkBatch.reduce_poly.comp CompanionCollapse.collapse_poly
  let compressed := CompanionCollapse.collapse_poly.comp (contract_poly.comp first)
  exact ChainMatching.Layout.layout_poly.comp (ChainMatching.Layout.clean_poly.comp compressed)

def refutes (f : CNF Nat) : Bool :=
  let prepared := collapseForMatching f
  Probe.emptyRow prepared || ChainMatching.reject prepared

theorem refutes_of_empty {f : CNF Nat} (empty : [] ∈ collapseForMatching f) : refutes f = true := by
  simp [refutes,(Probe.emptyRow_iff _).mpr empty]

theorem refutes_sound {f : CNF Nat} (hit : refutes f = true) : ¬ f.Satisfiable := by
  intro model
  have preserved := (collapseForMatching_sat _).mpr model
  rcases Bool.or_eq_true_iff.mp hit with empty | matching
  · obtain ⟨a,valid⟩ := preserved
    have bad := (CNF.eval_eq_true_iff ..).mp valid [] ((Probe.emptyRow_iff _).mp empty)
    simp [Clause.eval] at bad
  · exact ChainMatching.reject_sound matching preserved

theorem refutes_poly : ComputableInPolyTime refutes C B :=
  (bool_or' Probe.emptyRow_poly ChainMatching.reject_poly).comp collapseForMatching_poly

def solve (f : CNF Nat) : Option Bool :=
  if widthCheck f then
    if refutes f then some false
    else LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine.solve f
  else some false

theorem solve_exact : Correct solve := by
  intro f b found
  by_cases guard : widthCheck f = true
  · by_cases no : refutes f = true
    · have ans : false = b := by simpa [solve,guard,no] using found
      exact iff_of_false (ans ▸ Bool.false_ne_true) (fun sat => refutes_sound no sat.2)
    · apply LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine.solve_exact f b
      simpa [solve,guard,no] using found
  · have ans : false = b := by simpa [solve,guard] using found
    exact iff_of_false (ans ▸ Bool.false_ne_true) (fun sat => guard ((widthCheck_exact _).mpr sat.1))

theorem solve_poly : ComputableInPolyTime solve C O :=
  widthCheck_poly.ite (refutes_poly.ite (const (some false))
    LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine.solve_poly)
    (const (some false))

end CanonicalResidual.CompanionSquare
