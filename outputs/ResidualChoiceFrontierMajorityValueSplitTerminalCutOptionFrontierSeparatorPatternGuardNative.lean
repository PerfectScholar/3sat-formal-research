import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorPatternGuard

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.PatternGuard

open SignedSharing (Form)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1550000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev W := encList B
private abbrev J := encPair N B
private abbrev F := SignedSharing.encForm
private abbrev E := encPair N N
private abbrev Q := encPair F E
private abbrev O := encOption B
private abbrev G := encOption encCNF
private abbrev R := encPair W O
private abbrev L := encPair W B
private abbrev S := encList L
private abbrev P := encPair U (encPair Q K)
private abbrev A := encPair P S
private abbrev X := encPair U (encPair encCNF (encPair E (encPair K F)))
private abbrev BodyInput := Nat × (Query × List Nat)
private abbrev PieceInput := Nat × (CNF Nat × (Ports.Ends × (List Nat × Form)))

attribute [local irreducible] units viable schedule probe run compilePiece Binary.summarize
  conditioned Dominance.solve LocalScope.scope

theorem units_poly : ComputableInPolyTime (fun p : List Nat × List Bool => units p.1 p.2)
    (encPair K W) encCNF := by
  have one := cons' (id' (encIn := J)) (const (encOut := encList J) [])
  exact ((map one).comp (zip N B)).of_enc_eq (fun _ => by unfold units; rfl)

theorem viable_poly : ComputableInPolyTime
    (fun p : CNF Nat × (List Nat × List Bool) => viable p.1 p.2.1 p.2.2)
    (encPair encCNF (encPair K W)) B := by
  have combined := listAppend' (fst encCNF (encPair K W)) (units_poly.comp (snd encCNF (encPair K W)))
  exact (TwoSAT.computableInPolyTime_solve.comp combined).of_enc_eq (fun _ => by unfold viable; rfl)

theorem schedule_poly (width : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × List Nat => schedule width p.1 p.2) (encPair encCNF K) S := by
  let ctxt := encPair encCNF K
  let current := snd ctxt W
  have read := viable_poly.comp ((fst ctxt W).fst'.prod ((fst ctxt W).snd'.prod current))
  have plans := mapWithInput (f := fun (p : CNF Nat × List Nat) w => (w,viable p.1 p.2 w))
    ((casesAt_poly width).comp (snd encCNF K)) (current.prod read)
  exact plans.of_enc_eq (fun _ => by unfold schedule; rfl)

theorem probe_poly : ComputableInPolyTime
    (fun p : BodyInput × (List Bool × Bool) => probe p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair P L) R := by
  let data := fst P L
  let entry := snd P L
  have source := conditioned_poly.comp (data.snd'.prod entry.fst')
  have ask := Dominance.solve_poly.comp (data.fst'.prod source)
  exact (entry.fst'.prod (entry.snd'.ite ask (const (some true)))).of_enc_eq
    (fun _ => by unfold probe; rfl)

theorem run_poly : ComputableInPolyTime
    (fun p : BodyInput × List (List Bool × Bool) => run p.1.1 p.1.2.1 p.1.2.2 p.2) A G := by
  let data := fst P S
  have reports := mapWithInput
    (f := fun (p : BodyInput × List (List Bool × Bool)) entry => probe p.1.1 p.1.2.1 p.1.2.2 entry)
    (snd P S) (probe_poly.comp ((fst A L).fst'.prod (snd A L)))
  exact (Binary.summarize_poly.comp (data.snd'.snd'.prod reports)).of_enc_eq (fun _ => by unfold run; rfl)

theorem compilePiece_poly (width : Nat) : ComputableInPolyTime
    (fun p : PieceInput => compilePiece width p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) X G := by
  let data := snd U (encPair encCNF (encPair E (encPair K F)))
  let ks := Binary.scope_poly.comp data.snd'.snd'
  let q := data.snd'.snd'.snd'.prod data.snd'.fst'
  let cap := fst U (encPair encCNF (encPair E (encPair K F)))
  have fits := unary_le' ((length_list N).comp ks) (const width)
  have plan := (schedule_poly width).comp (data.fst'.prod ks)
  have output := run_poly.comp ((cap.prod (q.prod ks)).prod plan)
  refine (fits.ite output (const none)).of_enc_eq ?_
  intro p
  simp only [compilePiece,Function.comp_apply,decide_eq_true_eq]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.PatternGuard
