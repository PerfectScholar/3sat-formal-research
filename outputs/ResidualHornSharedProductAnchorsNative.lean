import ResidualHornSharedProductAnchorsBounds

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductAnchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open SharedJoinHardness (Frames Joint encFrames summarize)
open SharedClosure (Blocks encBlocks eligible)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (Table encTable same_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
  (envelopeBits_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded

set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev Ps := encList (encPair N N)
private abbrev Re := encPair Ps G
private abbrev PJ := encPair G Re
private abbrev X := encPair K Re
private abbrev XG := encPair X G
private abbrev XGN := encPair XG N
private abbrev Param := encPair X K
private abbrev St := encPair Param G
private abbrev F := encFrames
private abbrev O := encOption B

private theorem anchorRow_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Bool => anchorRow p.1.1 p.1.2 p.2)
      (encPair (encPair N N) B) E := by
  let uv := fst (encPair N N) B
  let high := SharedQuadratic.product_poly.comp uv
  let col := SharedQuadratic.single_poly.comp uv.snd'
  let low := (snd (encPair N N) B).ite (cons' col (const [])) (const [])
  exact encAffineEquation_mk_polyTime N (cons' high low) (const false)

private theorem pins_poly :
    ComputableInPolyTime (fun p : (Names × Nat) × Bool => pins p.1.1 p.1.2 p.2)
      (encPair (encPair K N) B) G := by
  let src := encPair (encPair K N) B
  let info := fst src N
  let family := mapWithInput (f := fun (p : (Names × Nat) × Bool) v => anchorRow p.1.2 v p.2)
    (fst (encPair K N) B).fst' (anchorRow_poly.comp ((info.fst'.snd'.prod (snd src N)).prod info.snd'))
  let anchor := SharedQuadratic.single_poly.comp (fst (encPair K N) B).snd'
  exact cons' (AffineClauseLearning.pin_poly.comp (anchor.prod (snd (encPair K N) B))) family

theorem branch_poly (b : Bool) :
    ComputableInPolyTime (fun p : (Context × Equations) × Nat => branch p.1.1 p.1.2 p.2 b) XGN G := by
  let data := fst XG N
  let withPins := pins_poly.comp ((data.fst'.fst'.prod (snd XG N)).prod (const b))
  let branch := (listAppend' withPins data.snd').prod data.fst'.snd'
  exact ProductClosure.board_poly.comp branch

private theorem table_poly :
    ComputableInPolyTime (fun p : Equations × Equations => pair p.1 p.2) (encPair G G) encTable := by
  let one := const (1 : Int) (encOut := encIntBin) (encIn := encPair G G)
  exact cons' ((fst G G).prod one) (cons' ((snd G G).prod one) (const ([] : Table)))

private theorem atAnchor_poly :
    ComputableInPolyTime (fun p : (Context × Equations) × Nat => atAnchor p.1.1 p.1.2 p.2) XGN G :=
  Envelope.join_poly.comp (table_poly.comp ((branch_poly false).prod (branch_poly true)))

private theorem next_poly : ComputableInPolyTime (fun p : Context × Equations => next p.1 p.2) XG G := by
  let supported := flatMapWithInput (f := fun (p : Context × Equations) u => atAnchor p.1 p.2 u)
    (fst X G).fst' atAnchor_poly
  exact Envelope.compressFrame_poly.comp (listAppend' supported (snd X G))

private theorem sweep_poly : ComputableInPolyTime (fun p : Context × Equations => sweep p.1 p.2) XG G := by
  let old := snd X G
  exact (same_poly.comp (next_poly.prod old)).ite old next_poly

private theorem momentNames_poly : ComputableInPolyTime momentNames K K := by
  let nx := encPair K N
  let env := fst nx N
  let cross := mapWithInput (f := fun (p : Names × Nat) v => product p.2 v) (fst K N)
    (SharedQuadratic.product_poly.comp (env.snd'.prod (snd nx N)))
  let all := flatMapWithInput (f := fun (ns : Names) u => ns.map (product u)) id' cross
  exact listAppend' (map SharedQuadratic.single_poly) all

theorem setup_poly : ComputableInPolyTime setup F St := by
  let input := encPair F PJ
  let ns := SharedQuadratic.coordinateNames_poly.comp (fst F PJ)
  let job := snd F PJ
  let ctx := ns.prod job.snd'
  let alphabet := listAppend' (AffineRows.labels_poly.comp job.fst') (momentNames_poly.comp ns)
  let initial := ProductClosure.board_poly.comp job
  have compiled : ComputableInPolyTime (fun p : Frames × ProductClosure.Job =>
      (((coordinateNames p.1,p.2.2), XORSAT.labels p.2.1 ++ momentNames (coordinateNames p.1)),
        ProductClosure.install p.2 (ProductClosure.finish p.2).1)) input St :=
    (ctx.prod alphabet).prod initial
  exact compiled.comp (id'.prod ProductClosure.prepare_poly)

theorem refineBoard_poly : ComputableInPolyTime refineBoard F G := by
  let par := setup_poly.fst'
  let start := setup_poly.snd'
  let names := par.snd'
  let steps := unary_add' ((length_list N).comp names) (const 1)
  let env := fst Param G
  let step := sweep_poly.comp (env.fst'.prod (snd Param G))
  have extra : PolyBounded (fun p : Frames => (F p).length) (fun p => Envelope.boardBudget (boardNames p)) :=
    ((envelopeBits_poly.comp names).polyBounded).add (.const (G Envelope.impossible).length)
  have size := start.polyBounded_length.add extra
  apply iterateWith (par := fun p : Frames => (setup p).1) (step := fun ctx => sweep ctx.1) par steps start step size
  intro p i _
  exact (iterate_size (prepare_scoped p) (initial_scope p) i).trans
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

private theorem decideAt_poly : ComputableInPolyTime decideAt F O := by
  let pack := encPair G Ps
  let data := refineBoard_poly.prod ProductClosure.prepare_poly.snd'.fst'
  let live := XORSAT.computableInPolyTime_solve.comp (fst G Ps)
  exact (live.ite (ProductClosure.tight_poly.ite (const (encOut := O) (some true)) (const none))
    (const (some false))).comp data

theorem solve_poly : ComputableInPolyTime solve F O := by
  let guard := allWithInput (test := fun (_ : Frames) c => binaryCheck c) (fst C G)
    (SharedQuadratic.binaryCheck_poly.comp (snd F R))
  exact guard.ite decideAt_poly (const none)

def refutation (p : Frames) : Option Bool :=
  if solve p == some false then some false else none

def run (bs : Blocks) : Option Bool :=
  match SharedAffine.run 1 bs with
  | some b => some b
  | none => if bs.all (eligible 1) then refutation (summarize bs) else none

theorem run_extends {bs : Blocks} {b : Bool} (got : ProductClosure.run bs = some b) : run bs = some b := by
  cases prior : SharedAffine.run 1 bs with
  | some v => simpa [run,ProductClosure.run,prior] using got
  | none =>
    by_cases allowed : bs.all (eligible 1) = true
    · have hit : ProductClosure.refutation (summarize bs) = some b := by
        simpa [ProductClosure.run,prior,allowed] using got
      by_cases result : ProductClosure.solve (summarize bs) = some false
      · have val : b = false := by simpa [ProductClosure.refutation,result,eq_comm] using hit
        subst b
        simp [run,prior,allowed,refutation,solve_extends result]
      · simp [ProductClosure.refutation,result] at hit
    · simp [ProductClosure.run,prior,allowed] at got

theorem run_exact {bs : Blocks} {b : Bool} (got : run bs = some b) :
    b = true ↔ ∃ a,SharedClosure.boardModel bs a := by
  cases prior : SharedAffine.run 1 bs with
  | some v =>
    have val : v = b := by simpa [run,prior] using got
    subst b
    exact SharedAffine.run_exact prior
  | none =>
    by_cases allowed : bs.all (eligible 1) = true
    · by_cases result : solve (summarize bs) = some false
      · have val : b = false := by simpa [run,prior,allowed,refutation,result,eq_comm] using got
        subst b
        simp only [Bool.false_eq_true,false_iff]
        exact fun yes => Bool.false_ne_true ((solve_exact result).mpr
          (SharedQuadratic.summary_sound (List.all_eq_true.mp allowed) yes))
      · simp [run,prior,allowed,refutation,result] at got
    · simp [run,prior,allowed] at got

theorem run_poly : ComputableInPolyTime run encBlocks O := by
  let first := SharedAffine.run_poly 1
  let guard := allWithInput (test := fun (_ : Blocks) b => eligible 1 b) (id' (encIn := encBlocks))
    ((SharedClosure.eligible_poly 1).comp (snd encBlocks (encPair G C)))
  have rejects : ComputableInPolyTime refutation F O :=
    (beq solve_poly (const (encOut := O) (some false))).ite (const (some false)) (const none)
  exact ((optionIsSome first).ite first (guard.ite (rejects.comp SharedJoinHardness.summarize_poly) (const none))).of_enc_eq
    (fun bs => by cases h : SharedAffine.run 1 bs <;> simp [run,h])

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductAnchors
