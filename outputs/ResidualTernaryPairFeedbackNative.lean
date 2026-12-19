import ResidualTernaryPairFeedbackEntry

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encCNF
private abbrev C := BatchBinary.encRow
private abbrev B := encBool
private abbrev P := encList F
private abbrev A := encList P
private abbrev O := encOption B

private theorem four_poly : ComputableInPolyTime (fun p : (CNF Nat × Block) × Block => four p.1.1 p.1.2 p.2)
    (encPair (encPair F encBlock) encBlock) P := by
  let first := fst (encPair F encBlock) encBlock
  let b := first.snd'
  let f := first.fst'
  let c := snd (encPair F encBlock) encBlock
  let left := listAppend' f b.fst'
  let right := listAppend' f b.snd'
  exact cons' (listAppend' left c.fst') (cons' (listAppend' left c.snd')
    (cons' (listAppend' right c.fst') (cons' (listAppend' right c.snd') (const ([] : List (CNF Nat))))))

theorem panels_poly : ComputableInPolyTime (fun p : List Block × CNF Nat => panels p.1 p.2)
    (encPair encBank F) A := by
  let e := encPair encBank F
  let outer := encPair e encBlock
  let p := fst outer encBlock
  let c := snd outer encBlock
  let tests := four_poly.comp ((p.fst'.snd'.prod p.snd').prod c)
  have one := mapWithInput (f := fun (p : (List Block × CNF Nat) × Block) c => four p.1.2 p.2 c)
    (fst e encBlock).fst' tests
  exact flatMapWithInput (f := fun (p : List Block × CNF Nat) b => p.1.map (four p.2 b))
    (fst encBank F) one

theorem panels_budget (bank : List Block) (f : CNF Nat) :
    (panels bank f).length = bank.length^2 ∧ ∀ ps ∈ panels bank f, ps.length = 4 := by
  have count (bs : List Block) :
      (bs.flatMap fun b => bank.map (four f b)).length = bs.length * bank.length := by
    induction bs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  refine ⟨(count bank).trans (pow_two _).symm,?_⟩
  intro ps hp
  obtain ⟨b,_,c,_,rfl⟩ := panels_mem.mp hp
  rfl

private theorem select_poly : ComputableInPolyTime
    (fun p : CNF Nat × (CNF Nat × List (List (CNF Nat))) => p.1.filter (admits p.2.2 p.2.1))
    (encPair F (encPair F A)) F := by
  let arg := encPair F (encPair F A)
  let rowCtx := encPair arg C
  let outer := fst rowCtx P
  let test := JointPhaseHull.common_poly.comp ((snd rowCtx P).prod outer.snd')
  let p := fst arg C
  let r := snd arg C
  let cached := anyWithInput (test := fun (p : (CNF Nat × (CNF Nat × List (List (CNF Nat)))) × Clause Nat) fs =>
    JointPhaseHull.common fs p.2) p.snd'.snd' test
  exact filterWithInput (test := fun (p : CNF Nat × (CNF Nat × List (List (CNF Nat)))) r => admits p.2.2 p.2.1 r)
    (fst F (encPair F A)) (bool_or' (contains p.snd'.fst' r) cached)

theorem teach_poly : ComputableInPolyTime (fun p : State × CNF Nat => teach p.1 p.2)
    (encPair encState F) F := by
  let p := fst encState F
  let f := snd encState F
  let encode := p.fst'.prod (f.prod (panels_poly.comp (p.snd'.prod f)))
  exact (select_poly.comp encode).of_enc_eq (fun _ => rfl)

private theorem seed_poly : ComputableInPolyTime seed encState F := by
  let r := snd encState C
  exact filterWithInput (test := fun (s : State) r => s.1.contains r) catalog_poly
    (contains (fst encState C).fst' r)

theorem train_poly : ComputableInPolyTime train encState F :=
  iterateWith (par := plan) (step := teach) (catalog_poly.prod (snd F encBank))
    ((length_list C).comp catalog_poly) seed_poly teach_poly catalog_poly.polyBounded_length
    (fun s i _ => length_encList_sublist C (rounds_sublist s i))

set_option maxHeartbeats 1000000 in
theorem residual_poly : ComputableInPolyTime residual encState encState := by
  let frame := fst F encBank
  let bank := snd F encBank
  let test := bool_not.comp (covered_poly.comp ((fst encState encBlock).fst'.prod (snd encState encBlock)))
  have render := frame.prod (filterWithInput (test := fun (p : State) b => !(covered p.1 b)) bank test)
  exact (render.comp (train_poly.prod bank)).of_enc_eq (fun _ => rfl)

theorem finishPair_poly (k : Nat) : ComputableInPolyTime (finishPair k) encState O := by
  let n := (length_list encBlock).comp (snd F encBank)
  let small := unary_le' n (const 2)
  let decision := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (fst F encBank))
  apply ((small.ite decision (finish_poly k)).comp residual_poly).of_enc_eq
  intro s
  by_cases fits : (residual s).2.length ≤ 2 <;> simp [finishPair,fits]

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) F O :=
  (finishPair_poly k).comp prepare_poly

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) F O := by
  have code := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (attempt_poly k)
    (Feedback.decideCNF_poly k) ((optionSome B).comp (snd F B))
  exact code.of_enc_eq fun f => by cases h : attempt k f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise
