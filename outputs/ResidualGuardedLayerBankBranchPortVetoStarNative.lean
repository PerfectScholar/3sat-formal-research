import ResidualGuardedLayerBankBranchPortVetoStarClosure

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups
  (pinOK pinOK_poly)

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev S := encPair L C
private abbrev O := GuardImplicationTable.encOracle
private abbrev P := encPair L O
private abbrev PS := encList P
abbrev encSetup : Setup ↪ List Bool := encPair C (encPair (encList S) C)

set_option maxHeartbeats 1500000

private theorem branch_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat =>
    CommonPivot.branch p.1 p.2.1 (!p.2.2)) (encPair C L) C := by
  let l := snd C L
  let place := (fst C L).prod l.fst'
  let run := l.snd'.ite ((CommonPivot.branch_poly false).comp place) ((CommonPivot.branch_poly true).comp place)
  exact run.of_enc_eq (fun p => by cases p.2.2 <;> rfl)

theorem report_poly : ComputableInPolyTime (fun p : CNF Nat × SignedStar => report p.1 p.2)
    (encPair C S) P := by
  let s := snd C S
  let cofactor := branch_poly.comp (s.snd'.prod s.fst')
  exact s.fst'.prod (GuardImplicationTable.build_poly.comp (listAppend' (fst C S) cofactor))

private theorem star_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => star p.1 p.2) (encPair C L) C := by
  let pair := encPair C L
  let large := LocalBinary.start_poly.snd'.comp (fst C L)
  let l := (fst pair R).snd'
  exact filterWithInput (test := fun (p : CNF Nat × Literal Nat) r => r.contains p.2)
    large (contains (snd pair R) l)

theorem setup_poly : ComputableInPolyTime setup C encSetup := by
  have schedule : ComputableInPolyTime guards C R :=
    (AutarkyProfile.dedup_poly L).comp ((flatten L).comp LocalBinary.start_poly.snd')
  have groups := mapWithInput (f := fun (f : CNF Nat) l => (l,star f l)) schedule ((snd C L).prod star_poly)
  exact LocalBinary.start_poly.fst'.prod (groups.prod StarConsequences.catalog_poly)

attribute [local irreducible] report in
private theorem reports_poly : ComputableInPolyTime (fun p : Setup × CNF Nat => reports p.1 p.2)
    (encPair encSetup C) PS := by
  let s := fst encSetup C
  let core := listAppend' s.fst' (snd encSetup C)
  let shape := encPair C (encList S)
  have fromCore := (fst C (encList S)).comp (fst shape S)
  have assemble : ComputableInPolyTime (fun p : (CNF Nat × List SignedStar) × SignedStar => (p.1.1,p.2))
      (encPair shape S) (encPair C S) := fromCore.prod (snd shape S)
  have one := report_poly.comp assemble
  have scan := mapWithInput (f := fun (p : CNF Nat × List SignedStar) sp => report p.1 sp)
    (snd C (encList S)) one
  exact (scan.comp (core.prod s.snd'.fst')).of_enc_eq (fun _ => rfl)

private theorem atIndex_poly (i : Nat) : ComputableInPolyTime
    (fun r : Clause Nat => r.getD i (0,false)) R L := by
  simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const i) (0,false))

theorem read_poly : ComputableInPolyTime (fun p : Report × Clause Nat => read p.1 p.2) (encPair P R) B := by
  let p := fst P R
  let r := snd P R
  let l := (atIndex_poly 0).comp r
  let t := (atIndex_poly 1).comp r
  let nt := t.fst'.prod (bool_not.comp t.snd')
  let same := beq l p.fst'
  let unit := bool_and' same p.snd'.fst'
  let pins := p.snd'.prod (cons' nt (const ([] : Clause Nat)))
  let pair := bool_and' same (bool_not.comp (pinOK_poly.comp pins))
  have lengthIs (k : Nat) : ComputableInPolyTime (fun r : Clause Nat => decide (r.length = k)) R B := by fun_prop
  apply (((lengthIs 1).comp r).ite unit (((lengthIs 2).comp r).ite pair (const false))).of_enc_eq
  rintro ⟨_,_ | ⟨_,_⟩⟩
  · rfl
  · simp only [read,Function.comp_apply,decide_eq_true_eq,List.headD_cons,List.getD_cons_zero,
      Std.Sat.Literal.negate]

private abbrev Frame := List Report × (CNF Nat × CNF Nat)
private abbrev F := encPair PS (encPair C C)

private theorem filter_poly : ComputableInPolyTime
    (fun p : Frame => p.2.2.filter (keep p.1 p.2.1)) F C := by
  let ctx := fst F R
  let r := snd F R
  let old := contains ctx.snd'.fst' r
  let query := (snd (encPair F R) P).prod (fst (encPair F R) P).snd'
  let carries := anyWithInput (test := fun (p : Frame × Clause Nat) w => read w p.2)
    ctx.fst' (read_poly.comp query)
  exact filterWithInput (test := fun (p : Frame) row => keep p.1 p.2.1 row)
    (snd PS (encPair C C)).snd' (bool_or' old carries)

attribute [local irreducible] reports keep in
theorem grow_poly : ComputableInPolyTime (fun p : Setup × CNF Nat => grow p.1 p.2) (encPair encSetup C) C := by
  have pass : ComputableInPolyTime (fun p : Setup × CNF Nat => (reports p.1 p.2,p.2,p.1.2.2))
      (encPair encSetup C) F :=
    reports_poly.prod ((snd encSetup C).prod (fst encSetup C).snd'.snd')
  exact (filter_poly.comp pass).of_enc_eq (fun _ => rfl)

theorem closure_poly : ComputableInPolyTime closure C C := by
  let count := (length_list R).comp StarConsequences.catalog_poly
  have machine := iterateWith (par := setup) (step := grow) setup_poly count (const ([] : CNF Nat))
    grow_poly StarConsequences.catalog_poly.polyBounded_length (fun f i _ =>
      length_encList_sublist R (rounds_sublist (setup f) i))
  exact machine

private theorem width_poly : ComputableInPolyTime StarConsequences.widthCheck C B :=
  computableInPolyTime_all_length_le 3

attribute [local irreducible] closure StarConsequences.widthCheck in
theorem addLearned_poly : ComputableInPolyTime addLearned C C := by
  exact (width_poly.ite (listAppend' id' closure_poly) id').of_enc_eq (fun _ => rfl)

attribute [local irreducible] closure StarConsequences.widthCheck StarConsequences.finish in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  let finish := StarConsequences.finish_poly.comp (id'.prod closure_poly)
  exact (width_poly.ite finish (const none)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star
