import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickRadiusSearch
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentMomentNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev E := encPair N V
private abbrev Es := encList E
private abbrev R := encList (encPair N N)
private abbrev Is := encList I
private abbrev Tab := encList (encPair I Vs)
private abbrev Ids := encList (encPair I V)
private abbrev Layer := encPair E (encOption (encPair Tab Ids))
private abbrev Layers := encList Layer
private abbrev Ctx := encPair (encPair R Is) Es
private abbrev Req := encPair Ctx N
private abbrev S := encPair N N
private abbrev Step := encPair Ctx S

theorem radius_context_ready_poly :
    ComputableInPolyTime (fun p : ThickRadiusContext×Nat=>radiusContextReady p.1 p.2) Req B := by
  let ctx := fst Ctx N
  let r := snd Ctx N
  let prep := thick_prepare_layers_poly.comp (((ctx.fst'.fst'.prod r).prod ctx.fst'.snd').prod ctx.snd')
  exact allWithInput (test := fun (_ : ThickRadiusContext×Nat) (stage : ThickPreparedLayer)=>stage.2.isSome)
    prep (optionIsSome (snd Req Layer).snd')

theorem radius_search_step_poly :
    ComputableInPolyTime (fun p : ThickRadiusContext×RadiusBounds=>radiusSearchStep p.1 p.2) Step S := by
  let ctx := fst Ctx S
  let state := snd Ctx S
  let lo := state.fst'
  let hi := state.snd'
  let mid := binary_div' (binary_add' lo hi) (const 2)
  let ready := radius_context_ready_poly.comp (ctx.prod mid)
  let next := ready.ite (lo.prod mid) ((binary_add' mid (const 1)).prod hi)
  exact ((binary_lt' lo hi).ite next state).of_enc_eq (fun p=>by
    unfold radiusSearchStep
    simp only [decide_eq_true_eq]
    rfl)

private theorem radius_search_iter_endpoints (ctx : ThickRadiusContext) (upper fuel : Nat) :
    ((radiusSearchStep ctx)^[fuel] (0,upper)).1≤((radiusSearchStep ctx)^[fuel] (0,upper)).2 ∧
      ((radiusSearchStep ctx)^[fuel] (0,upper)).2≤upper := by
  induction fuel with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := radius_search_step_interval ctx _ ih.1
    exact ⟨h.2.1,h.2.2.trans ih.2⟩

theorem radius_search_run_poly :
    ComputableInPolyTime (fun p : ThickRadiusContext×Nat=>radiusSearchRun p.1 p.2) Req S := by
  let upper := snd Ctx N
  let cap : PolyBounded (fun p : ThickRadiusContext×Nat=>(Req p).length)
      (fun p=>3*(N p.2).length+1) :=
    ((PolyBounded.const 3).mul upper.polyBounded_length).add (.const 1)
  exact iterateWith (par := Prod.fst) (step := radiusSearchStep) (fst Ctx N)
    (binary_size.comp upper) ((const (encOut:=N) 0).prod upper) radius_search_step_poly cap
    (fun p n _ => by
      have bounds := radius_search_iter_endpoints p.1 p.2 n
      have hi := length_encNat_mono bounds.2
      have lo := length_encNat_mono (bounds.1.trans bounds.2)
      rw [length_encPair]
      change (N ((radiusSearchStep p.1)^[n] (0,p.2)).2).length≤(N p.2).length at hi
      change (N ((radiusSearchStep p.1)^[n] (0,p.2)).1).length≤(N p.2).length at lo
      omega)

theorem minimum_thick_radius_poly :
    ComputableInPolyTime (fun p : ThickRadiusContext×Nat=>minimumThickRadius p.1 p.2) Req (encOption N) := by
  let chosen := (optionSome N).comp radius_search_run_poly.fst'
  exact (radius_context_ready_poly.ite chosen (const none)).of_enc_eq (fun p=>rfl)

#print axioms radius_search_step_poly
#print axioms radius_search_run_poly
#print axioms minimum_thick_radius_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

