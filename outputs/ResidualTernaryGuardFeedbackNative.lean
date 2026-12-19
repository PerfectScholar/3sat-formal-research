import ResidualTernaryGuardFeedback

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encCNF
private abbrev C := BatchBinary.encRow
private abbrev V := encList encNat
private abbrev A := encPair F encBool
private abbrev R := encPair A A
private abbrev RS := encList R
private abbrev P := encPair (encPair F V) encBank
private abbrev G := encPair encState encNat
private abbrev T := encPair F (encPair F RS)
private abbrev O := encOption encBool

theorem pin_poly (p : Bool) : ComputableInPolyTime (fun q : State × Nat => pin q.1 q.2 p) G encState := by
  let s := fst encState encNat
  let v := snd encState encNat
  let unit := cons' (v.prod (const (encOut := encBool) p)) (const ([] : Clause Nat))
  exact (cons' unit s.fst').prod s.snd'

theorem closed_poly (p : Bool) : ComputableInPolyTime (fun q : State × Nat => closed q.1 q.2 p) G F :=
  Feedback.Pairwise.train_poly.comp (pin_poly p)

theorem armResult_poly (p : Bool) : ComputableInPolyTime (fun q : State × Nat => armResult q.1 q.2 p) G A :=
  (id'.prod (bool_not.comp TwoSAT.computableInPolyTime_solve)).comp (closed_poly p)

theorem report_poly : ComputableInPolyTime (fun q : State × Nat => report q.1 q.2) G R :=
  (armResult_poly false).prod (armResult_poly true)

theorem scan_poly : ComputableInPolyTime (fun q : Names × State => scan q.1 q.2) (encPair V encState) RS := by
  let ctx := encPair V encState
  let one := report_poly.comp ((fst ctx encNat).snd'.prod (snd ctx encNat))
  exact mapWithInput (f := fun (q : Names × State) v => report q.2 v) (fst V encState) one

private theorem support_poly : ComputableInPolyTime (fun p : Arm × Clause Nat => support p.1 p.2)
    (encPair A C) encBool := by
  let a := fst A C
  exact bool_or' a.snd' (contains a.fst' (snd A C))

private theorem agrees_poly : ComputableInPolyTime (fun p : Report × Clause Nat => agrees p.1 p.2)
    (encPair R C) encBool := by
  let p := fst R C
  let r := snd R C
  exact bool_and' (support_poly.comp (p.fst'.prod r)) (support_poly.comp (p.snd'.prod r))

theorem collect_poly : ComputableInPolyTime collect T F := by
  let query := fst T C
  let row := snd T C
  let args := encPair T C
  let tests := agrees_poly.comp ((snd args R).prod (fst args R).snd')
  let ok := anyWithInput (test := fun (d : (Form × (Form × Reports)) × Clause Nat) t => agrees t d.2)
    query.snd'.snd' tests
  exact filterWithInput (test := fun (d : Form × (Form × Reports)) r => d.2.1.contains r || d.2.2.any (agrees · r))
    (fst F (encPair F RS)) (bool_or' (contains query.snd'.fst' row) ok)

theorem cycle_poly : ComputableInPolyTime (fun p : Plan × Form => cycle p.1 p.2) (encPair P F) F := by
  let t := fst P F
  let g := snd P F
  let tests := scan_poly.comp (t.fst'.snd'.prod (g.prod t.snd'))
  exact collect_poly.comp (t.fst'.fst'.prod (g.prod tests))

private theorem catalog_poly : ComputableInPolyTime (fun s => (plan s).1.1) encState F :=
  CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp guards_poly

theorem plan_poly : ComputableInPolyTime plan encState P :=
  (catalog_poly.prod guards_poly).prod (snd F encBank)

theorem initial_poly : ComputableInPolyTime initial encState F :=
  filterWithInput (test := fun (s : State) r => s.1.contains r) catalog_poly
    (contains (fst encState C).fst' (snd encState C))

theorem close_poly : ComputableInPolyTime close encState F :=
  iterateWith plan_poly ((length_list C).comp catalog_poly) initial_poly cycle_poly catalog_poly.polyBounded_length
    (fun s i _ => length_encList_sublist C (rounds_sublist s i))

theorem learned_poly : ComputableInPolyTime learned encState encState :=
  close_poly.prod (snd F encBank)

theorem finish_poly : ComputableInPolyTime finish encState O := by
  have code := optionElimWithInput (body := fun (_ : State) g => some (solveBlock g))
    pick_poly (const none) ((optionSome encBool).comp (solveBlock_poly.comp (snd encState encBlock)))
  have picked : ComputableInPolyTime (fun s : State => (pick s).map solveBlock) encState O :=
    code.of_enc_eq fun s => by cases pick s <;> rfl
  exact (TwoSAT.computableInPolyTime_solve.comp (fst F encBank)).ite picked (const (some false))

set_option maxHeartbeats 1000000 in
theorem attempt_poly : ComputableInPolyTime attempt F O := by
  have step := learned_poly.comp' (encMid := encState) prepare_poly
  exact (finish_poly.comp' (encMid := encState) step).of_enc_eq (fun _ => rfl)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) F O := by
  have code := optionElimWithInput (body := fun (_ : Form) b => some b) attempt_poly
    (SharedGuard.decideCNF_poly k cap) ((optionSome encBool).comp (snd F encBool))
  exact code.of_enc_eq fun f => by cases h : attempt f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning
