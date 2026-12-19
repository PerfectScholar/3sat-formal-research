import ResidualAffineDenialOrbitTwoKernels
import ResidualAffineDenialOrbitCellsNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query Denials SAT)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine
  (parallel_poly)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev W := encBits
private abbrev Ws := encList W
private abbrev Q := encPair G D
private abbrev Qs := encPair Q Q
private abbrev T := encPair G Ws
private abbrev BanksCode := encPair T T
private abbrev I := encPair G BanksCode
private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev O := encOption B
private abbrev J := encPair G G

private theorem split_poly : ComputableInPolyTime split Q Qs := by
  let unpack := (fst G D).prod Cells.liveDenials_poly
  let p := id' (encIn := Q)
  let ref := listAppend' p.fst' ((headD (encA := G) []).comp p.snd')
  let ctx := fst (encPair Q G) G
  let d := snd (encPair Q G) G
  let test := parallel_poly.comp (ctx.snd'.prod (listAppend' ctx.fst'.fst' d))
  let yes := filterWithInput (test := fun (p : Query × Equations) d =>
      Parallels.parallel p.2 (p.1.1 ++ d)) (fst Q G).snd' test
  let no := filterWithInput (test := fun (p : Query × Equations) d =>
      !(Parallels.parallel p.2 (p.1.1 ++ d))) (fst Q G).snd' (bool_not.comp test)
  let frame := p.prod ref
  exact (((p.fst'.prod (yes.comp frame)).prod (p.fst'.prod (no.comp frame))).comp unpack)

attribute [local irreducible] split Cells.compile in
theorem compileBanks_poly : ComputableInPolyTime compileBanks Q (encOption BanksCode) := by
  let left := Cells.compile_poly.comp (fst Q Q)
  let right := Cells.compile_poly.comp (snd Q Q)
  let right' := right.comp (fst Qs T)
  let leftCell := (fst (encPair Qs T) T).snd'
  let otherCell := snd (encPair Qs T) T
  let join := optionMapWithInput (f := fun (p : (Query × Query) × Table) other => (p.2,other))
    right' (leftCell.prod otherCell)
  let both := optionElimWithInput (body := fun (p : Query × Query) (a : Table) => (Cells.compile p.2).map fun b => (a,b))
    left (const none) join
  refine (both.comp split_poly).of_enc_eq ?_
  intro q
  unfold compileBanks
  dsimp only [Function.comp_apply]
  cases Cells.compile (split q).1 <;> rfl

theorem pinned_poly : ComputableInPolyTime
    (fun p : Equations × Word => pinned p.1 p.2) (encPair G W) G := by
  let p := id' (encIn := encPair E B)
  have pin : ComputableInPolyTime (fun p : Eqn × Bool => rowWith p.2 p.1) (encPair E B) E :=
    encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N p.fst') p.snd'
  let zipped := (ComputableInPolyTime.zip E B).comp ((fst G W).prod (bitsToList.comp (snd G W)))
  exact (map pin).comp zipped

private theorem free_poly : ComputableInPolyTime
    (fun p : Equations × Equations × Equations => free p.1 p.2.1 p.2.2) (encPair G J) G := by
  let p := id' (encIn := encPair G J)
  exact AffineRelativeBasis.select_poly.comp
    ((Cells.zeroRows_poly.comp (listAppend' p.fst' p.snd'.fst')).prod
      (Cells.zeroRows_poly.comp p.snd'.snd'))

private abbrev Frame := (Equations × Equations) × (Equations × Equations)
private abbrev FrameCode := encPair J J
private abbrev CallCode := encPair FrameCode W

private theorem leftMark_poly : ComputableInPolyTime
    (fun p : Frame × Word => leftMark p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) CallCode W := by
  let p := id' (encIn := CallCode)
  let chart := p.fst'.fst'.snd'
  let tagged := pinned_poly.comp (chart.prod p.snd')
  let region := listAppend' (listAppend' p.fst'.fst'.fst' tagged) p.fst'.snd'.snd'
  exact Cells.wordOf_poly.comp (p.fst'.snd'.fst'.prod region)

private theorem rightMark_poly : ComputableInPolyTime
    (fun p : Frame × Word => rightMark p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) CallCode W := by
  let p := id' (encIn := CallCode)
  let base := p.fst'.fst'.fst'
  let left := p.fst'.fst'.snd'
  let right := p.fst'.snd'.fst'
  let fr := p.fst'.snd'.snd'
  let region := listAppend' base (pinned_poly.comp (right.prod p.snd'))
  let bits := Cells.wordOf_poly.comp (fr.prod region)
  let corr := listAppend' (Cells.zeroRows_poly.comp (listAppend' base left)) (pinned_poly.comp (fr.prod bits))
  let mask := Cells.wordOf_poly.comp (right.prod corr)
  exact Cells.addWord_poly.comp (p.snd'.prod mask)

attribute [local irreducible] leftMark rightMark free in
theorem marked_poly : ComputableInPolyTime marked I (encPair Ws Ws) := by
  let p := id' (encIn := I)
  let a := p.snd'.fst'.fst'
  let b := p.snd'.snd'.fst'
  let residual := free_poly.comp (p.fst'.prod (a.prod b))
  let frame := (p.fst'.prod a).prod (b.prod residual)
  let x := fst (encPair FrameCode Ws) W
  let w := snd (encPair FrameCode Ws) W
  let ls := mapWithInput (f := fun (p : Frame × List Word) w =>
      leftMark p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 w) (snd FrameCode Ws)
    (leftMark_poly.comp (x.fst'.prod w))
  let rs := mapWithInput (f := fun (p : Frame × List Word) w =>
      rightMark p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 w) (snd FrameCode Ws)
    (rightMark_poly.comp (x.fst'.prod w))
  exact (ls.comp (frame.prod p.snd'.fst'.snd')).prod (rs.comp (frame.prod p.snd'.snd'.snd'))

theorem frequency_poly : ComputableInPolyTime (fun p : List Word × Word => frequency p.1 p.2)
    (encPair Ws W) N := by
  let p := fst (encPair Ws W) W
  let w := snd (encPair Ws W) W
  let hits := filterWithInput (test := fun (p : List Word × Word) w => w == p.2) (fst Ws W) (beq w p.snd')
  exact unary_to_binary.comp ((length_list W).comp hits)

theorem joined_poly : ComputableInPolyTime (fun p : List Word × List Word => joined p.1 p.2)
    (encPair Ws Ws) N := by
  let p := fst (encPair Ws Ws) W
  let w := snd (encPair Ws Ws) W
  let l := frequency_poly.comp (p.fst'.prod w)
  let r := frequency_poly.comp (p.snd'.prod w)
  let contributions := mapWithInput (f := fun (p : List Word × List Word) w => frequency p.1 w * frequency p.2 w)
    ((AutarkyProfile.dedup_poly W).comp (fst Ws Ws)) (binary_mul' l r)
  exact binary_sum.comp contributions

private abbrev WeightInput := encPair U J

theorem weight_poly : ComputableInPolyTime (fun p : Nat × Equations × Equations => weight p.1 p.2.1 p.2.2)
    WeightInput N := by
  let ctx := id' (encIn := WeightInput)
  let frames := (Cells.zeroRows_poly.comp ctx.snd'.fst').prod (Cells.zeroRows_poly.comp ctx.snd'.snd')
  let rank := (length_list E).comp (AffineRelativeBasis.select_poly.comp frames)
  exact binary_two_pow.comp (unary_sub' ctx.fst' rank)

attribute [local irreducible] marked weight joined in
theorem compare_poly : ComputableInPolyTime compare I B := by
  let p := id' (encIn := I)
  let left := p.snd'.fst'
  let right := p.snd'.snd'
  let width := unary_add' ((length_list E).comp left.fst') ((length_list E).comp right.fst')
  let first := binary_mul' (unary_to_binary.comp ((length_list W).comp left.snd'))
    (weight_poly.comp (width.prod (p.fst'.prod left.fst')))
  let second := binary_mul' (unary_to_binary.comp ((length_list W).comp right.snd'))
    (weight_poly.comp (width.prod (p.fst'.prod right.fst')))
  let matched := joined_poly.comp marked_poly
  let shared := binary_mul' matched
    (weight_poly.comp (width.prod (p.fst'.prod (listAppend' left.fst' right.fst'))))
  exact binary_lt' (binary_add' first second) (binary_add' (binary_two_pow.comp width) shared)

attribute [local irreducible] compileBanks compare in
theorem run_poly : ComputableInPolyTime run Q O := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G D)
  let query := fst Q BanksCode
  let banks := snd Q BanksCode
  let result := optionMapWithInput (f := fun (q : Query) banks => compare (q.1,banks))
    compileBanks_poly (compare_poly.comp (query.fst'.prod banks))
  exact live.ite result (const (some false))

def afterOne (q : Query) : Option Bool := (run q).orElse fun _ => Aligned.afterClosure q

def finish (q : Query) : Option Bool := (Cells.run q).orElse fun _ => afterOne q

theorem finish_exact {q : Query} {b : Bool} (hit : finish q = some b) : b = true ↔ SAT q := by
  cases single : Cells.run q with
  | some v => exact Cells.run_exact (single.trans (by simpa only [finish,single,Option.orElse_some] using hit))
  | none =>
    cases double : run q with
    | some v => exact run_exact (double.trans
        (by simpa only [finish,single,afterOne,double,Option.orElse_none,Option.orElse_some] using hit))
    | none =>
      exact Aligned.afterClosure_exact (by simpa only [finish,single,afterOne,double,Option.orElse_none] using hit)

theorem finish_retains {q : Query} {b : Bool} (prior : Cells.finish q = some b) : finish q = some b := by
  cases single : Cells.run q with
  | some v => simpa only [Cells.finish,finish,single,Option.orElse_some] using prior
  | none =>
    have previous : Aligned.afterClosure q = some b := by
      simpa only [Cells.finish,single,Option.orElse_none] using prior
    cases double : run q with
    | none => simpa only [finish,single,afterOne,double,Option.orElse_none] using previous
    | some v =>
      have same : v = b :=
        Bool.eq_iff_iff.mpr ((run_exact double).trans (Aligned.afterClosure_exact previous).symm)
      simp only [finish,single,afterOne,double,Option.orElse_none,Option.orElse_some,same]

private theorem afterOne_poly : ComputableInPolyTime afterOne Q O := by
  let yes := (optionSome B).comp (snd Q B)
  let check := optionElimWithInput (body := fun (_ : Query) b => some b)
    run_poly Aligned.afterClosure_poly yes
  exact check.of_enc_eq fun q => by unfold afterOne; cases run q <;> rfl

theorem finish_poly : ComputableInPolyTime finish Q O := by
  let yes := (optionSome B).comp (snd Q B)
  let check := optionElimWithInput (body := fun (_ : Query) b => some b) Cells.run_poly afterOne_poly yes
  exact check.of_enc_eq fun q => by unfold finish; cases Cells.run q <;> rfl

#print axioms compileBanks_poly
#print axioms marked_poly
#print axioms joined_poly
#print axioms compare_poly
#print axioms run_poly
#print axioms finish_exact
#print axioms finish_retains
#print axioms finish_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels
