import ResidualCyclicWindowAffineLeafContractionSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LeafContraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn Board)
open TwoTerminal (Names)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open OneBitBranch (one blockQuery restrictions)

set_option maxHeartbeats 1850000
set_option maxRecDepth 16500
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev F := encCNF
private abbrev R := BatchBinary.encRow
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev S := encPair G F
private abbrev O := encOption B
private abbrev P := encPair K G
private abbrev Q := encOption P
private abbrev W := encPair S B
private abbrev C := encPair S K
private abbrev J := encPair C E
private abbrev J₁ := encPair J B
private abbrev J₂ := encPair J₁ B

attribute [local irreducible] AffineRows.normalize in
theorem projectWith_poly :
    ComputableInPolyTime (fun p : (Names × Rows) × Names => projectWith p.1.1 p.1.2 p.2)
      (encPair (encPair K G) K) G := by
  let frame := fst (encPair K G) K
  let names := frame.fst'
  let rows := frame.snd'
  let count := (length_list E).comp rows
  have size : PolyBounded
      (fun p : (Names × Rows) × Names => (encPair (encPair K G) K p).length) (fun p => p.1.2.length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using count.polyBounded_length
  have cap := size.mul ((((PolyBounded.const 4).mul names.polyBounded_length)).add (.const 5))
  let inv (p : (Names × Rows) × Names) (_ : Names) (rs : Rows) : Prop :=
    Board p.1.1 rs ∧ rs.length ≤ p.1.2.length
  unfold projectWith AffineRows.run
  exact (foldlWith_spec (step := fun ns rs v => AffineRows.step ns v rs) names (snd (encPair K G) K)
    (AffineRows.normalize_poly.comp (names.prod rows)) AffineRows.step_poly inv
    (fun p => ⟨AffineRows.normalize_board p.1.1 p.1.2,AffineRows.normalize_length p.1.1 p.1.2⟩)
    (fun _ _ _ v _ h => ⟨AffineRows.step_board v h.1,(AffineRows.step_length ..).trans h.2⟩)
    cap (fun _ _ _ _ h => (AffineRows.board_size h.1).trans (Nat.mul_le_mul_right _ h.2))).1

attribute [local irreducible] projectWith TwoTerminal.outsideRows in
theorem contract_poly :
    ComputableInPolyTime (fun p : (Names × State) × Packet => contract p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair K S) P) S := by
  let a := fst (encPair K S) P
  let b := snd (encPair K S) P
  let rows := listAppend' a.snd'.fst' b.snd'
  let board := projectWith_poly.comp ((a.fst'.prod rows).prod b.fst')
  let clauses := TwoTerminal.outsideRows_poly.comp (a.snd'.snd'.prod b.fst')
  exact board.prod clauses

attribute [local irreducible] OneBitBranch.pin blockQuery Component.solvePieces in
private theorem query_poly (cap : Nat) (b : Bool) :
    ComputableInPolyTime (fun p : (State × Names) × Eqn =>
      Component.solvePieces cap (blockQuery p.1.1 p.1.2 [OneBitBranch.pin p.1.2 p.2 b])) J O := by
  let a := fst C E
  let x := snd C E
  let e := OneBitBranch.pin_poly.comp ((a.snd'.prod x).prod (const (encOut := B) b))
  let rs := cons' e (const (encOut := G) [])
  exact (Component.solvePieces_poly cap).comp (OneBitBranch.blockQuery_poly.comp (a.prod rs))

attribute [local irreducible] restrictions Component.solvePieces OneBitBranch.pin blockQuery in
private theorem complete_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (State × Names) × Eqn =>
      (Component.solvePieces cap (blockQuery p.1.1 p.1.2 [OneBitBranch.pin p.1.2 p.2 false])).bind fun l =>
        (Component.solvePieces cap (blockQuery p.1.1 p.1.2 [OneBitBranch.pin p.1.2 p.2 true])).map fun r =>
          (p.1.2,restrictions p.1.2 p.2 l r)) J Q := by
  let base := fst J₁ B
  let middle := base.fst'
  let g := middle.fst'.snd'
  let e := middle.snd'
  let lr := base.snd'.prod (snd J₁ B)
  let rows := OneBitBranch.restrictions_poly.comp ((g.prod e).prod lr)
  let entry := g.prod rows
  let right := optionMapWithInput (f := fun (p : ((State × Names) × Eqn) × Bool) r =>
    (p.1.1.2,restrictions p.1.1.2 p.1.2 p.2 r)) ((query_poly cap true).comp (fst J B)) entry
  let table := optionElimWithInput (body := fun (p : (State × Names) × Eqn) l =>
    (Component.solvePieces cap (blockQuery p.1.1 p.1.2 [OneBitBranch.pin p.1.2 p.2 true])).map fun r =>
      (p.1.2,restrictions p.1.2 p.2 l r)) (query_poly cap false) (const (encOut := Q) none) right
  exact table.of_enc_eq (fun p => by
    cases (Component.solvePieces cap (blockQuery p.1.1 p.1.2 [OneBitBranch.pin p.1.2 p.2 false])) <;> rfl)

attribute [local irreducible] one Component.solvePieces blockQuery OneBitBranch.pin restrictions
    TwoTerminal.localRows in
theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × Names => offer cap p.1 p.2) C Q := by
  let a := fst S K
  let g := snd S K
  let local_ := TwoTerminal.localRows_poly.comp (a.snd'.prod g)
  let absent := (listIsEmpty' R).comp local_
  let axes := OneBitBranch.one_poly.comp (a.fst'.prod g)
  let work := optionElimWithInput (body := fun (p : State × Names) e =>
    (Component.solvePieces cap (blockQuery p.1 p.2 [OneBitBranch.pin p.2 e false])).bind fun l =>
      (Component.solvePieces cap (blockQuery p.1 p.2 [OneBitBranch.pin p.2 e true])).map fun r =>
        (p.2,restrictions p.2 e l r)) axes (const (encOut := Q) none) (complete_poly cap)
  exact (absent.ite (const none) work).of_enc_eq (fun p => by
    unfold offer
    dsimp only [Function.comp_apply]
    by_cases h : (TwoTerminal.localRows p.1.2 p.2).isEmpty = true
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
      cases one p.1.1 p.2 <;> rfl)

attribute [local irreducible] offer Marginal.layout in
theorem pick_poly (cap : Nat) : ComputableInPolyTime (pick cap) S Q :=
  findSome_poly Marginal.layout_poly (offer_poly cap)

attribute [local irreducible] pick contract in
theorem tick_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Names × Stage => tick cap p.1 p.2) (encPair K W) W := by
  let arg := encPair K W
  let frame := fst arg P
  let p := snd arg P
  let input := frame.snd'.fst'
  let pair := frame.fst'.prod input
  let rewrite := contract_poly.comp (pair.prod p)
  let result := rewrite.prod (const (encOut := B) false)
  let stage := snd K W
  let finish := stage.fst'.prod (const (encOut := B) true)
  let choice := optionElimWithInput (body := fun (p : Names × Stage) (e : Packet) =>
    (contract p.1 p.2.1 e.1 e.2,false))
    ((pick_poly cap).comp stage.fst') finish result
  exact stage.snd'.ite stage choice

attribute [local irreducible] AffineRows.normalize in
theorem initial_poly : ComputableInPolyTime initial S W := by
  let es := fst G F
  let ns := AffineRows.labels_poly.comp es
  let norm := AffineRows.normalize_poly.comp (ns.prod es)
  exact (norm.prod (snd G F)).prod (const (encOut := B) false)

attribute [local irreducible] tick initial in
theorem close_poly (cap : Nat) : ComputableInPolyTime (close cap) S W := by
  let input := fst G F
  let vars := AffineRows.labels_poly.comp input
  let clauses := snd G F
  let frame := fst (encPair K W) R
  let step := tick_poly cap |>.comp frame
  let invariant (s : State) (done : CNF Nat) (p : Stage) : Prop :=
    Board (XORSAT.labels s.1) p.1.1 ∧
      p.1.1.length ≤ s.1.length + done.length ∧ p.1.2.Sublist s.2
  have start (s : State) : invariant s [] (initial s) := by
    unfold invariant initial
    exact ⟨AffineRows.normalize_board (XORSAT.labels s.1) s.1,by simpa using (AffineRows.normalize_length .. :
      (AffineRows.normalize (XORSAT.labels s.1) s.1).length ≤ s.1.length),List.Sublist.refl _⟩
  have proceed (s : State) (done : CNF Nat) (p : Stage) (r : Clause Nat)
      (_ : done ++ [r] <+: s.2) (ok : invariant s done p) :
      invariant s (done ++ [r]) (tick cap (XORSAT.labels s.1) p) := by
    obtain ⟨nb,rows,clauses⟩ := tick_shape cap _ p ok.1
    have old := ok.2.1
    exact ⟨nb,by simp only [List.length_append,List.length_singleton]; omega,clauses.trans ok.2.2⟩
  let limit (s : State) :=
    4 * ((s.1.length + s.2.length) * (4 * (K (XORSAT.labels s.1)).length + 5)) +
      2 * (F s.2).length + 6
  have na : PolyBounded (fun s : State => (S s).length) (fun s => s.1.length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using
      ((length_list E).comp input).polyBounded_length
  have nc : PolyBounded (fun s : State => (S s).length) (fun s => s.2.length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using
      ((length_list R).comp clauses).polyBounded_length
  have shape := ((PolyBounded.const 4).mul vars.polyBounded_length).add (.const 5)
  have cost : PolyBounded (fun s : State => (S s).length) limit :=
    (((PolyBounded.const 4).mul ((na.add nc).mul shape)).add
      ((PolyBounded.const 2).mul clauses.polyBounded_length)).add (.const 6)
  exact (foldlWith_spec (encL := encList R) (step := fun ns p (_ : Clause Nat) => tick cap ns p)
    vars clauses initial_poly step invariant start proceed cost (by
      intro s done p sub hist
      have len := hist.2.1.trans (Nat.add_le_add_left sub.length_le _)
      have lengthRows := Nat.mul_le_mul_right (4 * (K (XORSAT.labels s.1)).length + 5) len
      have before : (G p.1.1).length ≤ p.1.1.length * (4 * (K (XORSAT.labels s.1)).length + 5) :=
        AffineRows.board_size hist.1
      have body : (F p.1.2).length ≤ (F s.2).length := length_encList_sublist R hist.2.2
      have affine := before.trans lengthRows
      have flag : (B p.2).length = 1 := by cases p.2 <;> rfl
      unfold limit
      simp only [length_encPair,flag]
      omega)).1

attribute [local irreducible] close XORSAT.solve OneBitBranch.solveResidual in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  let q := (close_poly cap).fst'
  let flag := (listIsEmpty' R).comp (snd G F)
  let affine := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (fst G F))
  exact (flag.ite affine (OneBitBranch.solveResidual_poly cap)).comp q

attribute [local irreducible] solveResidual Orientation.reduced in
private theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (solveResidual_poly cap).comp Orientation.reduced_poly

private theorem merge_poly : ComputableInPolyTime merge (encPair O O) O :=
  ComputableInPolyTime.of_finite _

private theorem header_poly : ComputableInPolyTime Boundary.header S U :=
  unary_div' (unary_sub' ((length_list BatchBinary.encRow).comp (snd G F)) (const 2)) (const 3)

attribute [local irreducible] recognized Boundary.header branch merge in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  let n := fst U G
  let rows := snd U G
  let scan (phase : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) phase)).prod rows)
  let execute := merge_poly.comp ((scan false).prod (scan true))
  exact recognized_poly.ite (execute.comp (header_poly.prod (fst G F))) (const none)

attribute [local irreducible] attempt OneBitBranch.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (OneBitBranch.solveMixed_poly cap)

attribute [local irreducible] solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp TwoEdgePaths.image_poly

#print axioms projectWith_poly
#print axioms contract_poly
#print axioms offer_poly
#print axioms pick_poly
#print axioms tick_poly
#print axioms initial_poly
#print axioms close_poly
#print axioms solveResidual_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LeafContraction
