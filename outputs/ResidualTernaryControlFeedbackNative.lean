import ResidualTernaryControlFeedbackEntry

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
private abbrev B := encBool
private abbrev P := encList F
private abbrev O := encOption B

private theorem labels_poly : ComputableInPolyTime labels encState C := by
  let base := (flatten L).comp (fst F encBank)
  have block : ComputableInPolyTime blockLabels encBlock C :=
    listAppend' ((flatten L).comp (fst F F)) ((flatten L).comp (snd F F))
  let all := flatMapWithInput (f := fun (_ : State) b => blockLabels b)
    (snd F encBank) (block.comp (snd encState encBlock))
  exact listAppend' base all

private theorem unary_poly : ComputableInPolyTime JointPhaseHull.unaryRows C F :=
  cons' (const []) (map (cons' (id' (encIn := L)) (const [])))

private theorem pair_poly : ComputableInPolyTime JointPhaseHull.pairedRows C F := by
  let args := encPair C L
  have row : ComputableInPolyTime (fun p : (Clause Nat × Literal Nat) × Literal Nat =>
      [p.1.2,p.2]) (encPair args L) C :=
    cons' (fst args L).snd' (cons' (snd args L) (const []))
  exact flatMapWithInput id' (mapWithInput (fst C L) row)

theorem catalog_poly : ComputableInPolyTime catalog encState F :=
  (listAppend' unary_poly pair_poly).comp ((AutarkyProfile.dedup_poly L).comp labels_poly)

theorem catalog_length (s : State) :
    (catalog s).length = 1 + (labels s).dedup.length + (labels s).dedup.length^2 :=
  JointPhaseHull.candidates_length (labels s).dedup

private theorem plan_poly : ComputableInPolyTime plan encState encState :=
  catalog_poly.prod (snd F encBank)

private theorem seed_poly : ComputableInPolyTime seed encState F := by
  let r := snd encState C
  let keep := contains (fst encState C).fst' r
  exact filterWithInput (test := fun (s : State) r => s.1.contains r) catalog_poly keep

private theorem phases_poly : ComputableInPolyTime (fun p : CNF Nat × Block => phases p.1 p.2)
    (encPair F encBlock) P := by
  let frame := fst F encBlock
  let b := snd F encBlock
  exact cons' (listAppend' frame b.fst') (cons' (listAppend' frame b.snd') (const ([] : List (CNF Nat))))

theorem teach_poly : ComputableInPolyTime (fun p : State × CNF Nat => teach p.1 p.2)
    (encPair encState F) F := by
  let base := encPair encState F
  let rowCtx := encPair base C
  let outer := fst rowCtx encBlock
  let b := snd rowCtx encBlock
  let frame := outer.fst'.snd'
  let row := outer.snd'
  let applies := JointPhaseHull.common_poly.comp ((phases_poly.comp (frame.prod b)).prod row)
  let bank := (fst base C).fst'.snd'
  have learned := anyWithInput (test := fun (p : (State × CNF Nat) × Clause Nat) b =>
    JointPhaseHull.common (phases p.1.2 b) p.2) bank applies
  let old := contains (fst base C).snd' (snd base C)
  exact filterWithInput (test := fun (p : State × CNF Nat) r => admits p.1.2 p.2 r)
    (fst encState F).fst' (bool_or' old learned)

theorem train_poly : ComputableInPolyTime train encState F :=
  iterateWith (par := plan) (step := teach) plan_poly ((length_list C).comp catalog_poly) seed_poly
    teach_poly catalog_poly.polyBounded_length (fun s i _ => length_encList_sublist C (rounds_sublist s i))

theorem covered_poly : ComputableInPolyTime (fun p : CNF Nat × Block => covered p.1 p.2)
    (encPair F encBlock) B := by
  let b := snd F encBlock
  let arms := cons' b.fst' (cons' b.snd' (const ([] : List (CNF Nat))))
  exact JointPhaseCover.covers_poly.comp ((fst F encBlock).prod arms)

set_option maxHeartbeats 1000000 in
theorem residual_poly : ComputableInPolyTime residual encState encState := by
  let frame := fst F encBank
  let bank := snd F encBank
  let test := bool_not.comp (covered_poly.comp ((fst encState encBlock).fst'.prod (snd encState encBlock)))
  have render := frame.prod (filterWithInput (test := fun (p : State) b => !(covered p.1 b)) bank test)
  exact (render.comp (train_poly.prod bank)).of_enc_eq (fun _ => rfl)

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) F O :=
  (finish_poly k).comp (residual_poly.comp prepare_poly)

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) F O := by
  have code := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (attempt_poly k)
    (Elimination.decideCNF_poly k) ((optionSome B).comp (snd F B))
  exact code.of_enc_eq fun f => by cases h : attempt k f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback
