import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmReachableNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime OneSidedObjective
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

def signHullRowGuard (lim : Nat) (h : SignHullSummary) : Bool :=
  decide (h.1.1.natAbs≤lim) && decide (h.1.2.natAbs≤lim) && sampleRowGuard 2 lim (0,h.2)

theorem sign_hull_row_guard_iff (lim : Nat) (h : SignHullSummary) :
    signHullRowGuard lim h=true ↔
      h.1.1.natAbs≤lim ∧ h.1.2.natAbs≤lim ∧ SampleBound 2 lim h.2 := by
  simp only [signHullRowGuard,Bool.and_eq_true,decide_eq_true_eq,sample_row_guard_iff]
  tauto

abbrev SignHullBudget := (Ramps×Nat)×Nat
abbrev SignHullRunState := Option (List SignHullSummary)

def boundedSignHullStep (ctx : SignHullBudget) (st : SignHullRunState) (w : Int) : SignHullRunState :=
  st.bind fun old => (signHullStep ctx.1.1 w old).bind fun out =>
    if decide (out.length≤ctx.1.2) && out.all (signHullRowGuard ctx.2) then some out else none

def boundedSignHullRun (p : SignHullBudget×List Int) : SignHullRunState :=
  p.2.foldr (fun w st=>boundedSignHullStep p.1 st w) (some [singletonSignHull 0])

theorem bounded_sign_hull_run_exact (rs : Ramps) (cap lim : Nat) (ws : List Int)
    (hc : 4*rs.length+2≤cap) (hl : fieldLimit ws≤lim) :
    boundedSignHullRun (((rs,cap),lim),ws)=signHullRun rs ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have rad : fieldLimit (w::ws)=w.natAbs+fieldLimit ws := rfl
    have tail := ih (by omega)
    unfold boundedSignHullRun at tail ⊢
    rw [List.foldr_cons,tail]
    cases prev : signHullRun rs ws with
    | none => simp [boundedSignHullStep,signHullRun,prev]
    | some hs =>
      cases next : signHullStep rs w hs with
      | none => simp [boundedSignHullStep,signHullRun,prev,next]
      | some out =>
        have hit : signHullRun rs (w::ws)=some out := by simp [signHullRun,prev,next]
        obtain ⟨size,rows⟩ := sign_hull_run_storage hit
        have all : out.all (signHullRowGuard lim)=true := by
          apply List.all_eq_true.mpr
          intro h mem
          obtain ⟨lo,hi,samples⟩ := rows h mem
          apply (sign_hull_row_guard_iff lim h).mpr
          refine ⟨lo.trans hl,hi.trans hl,?_⟩
          cases hs : h.2 with
          | none => trivial
          | some xs =>
            exact sample_bound_mono (show SampleBound 2 (fieldLimit (w::ws)) (some xs) from samples xs hs) hl
        have pass : out.length≤cap := size.trans hc
        simp [boundedSignHullStep,signHullRun,prev,next,pass,all]

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Is := encList I
private abbrev O := encOption Is
private abbrev H := encPair V O
private abbrev Hs := encList H
private abbrev OHs := encOption Hs
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev M := encPair (encPair R U) N
private abbrev Q := encPair (encPair M OHs) I
private abbrev K := encPair M Is

theorem sign_hull_row_guard_poly :
    ComputableInPolyTime (fun p : Nat×SignHullSummary=>signHullRowGuard p.1 p.2) (encPair N H) B := by
  let lim := fst N H
  let h := snd N H
  let lo := binary_le' (intBin_natAbs.comp h.fst'.fst') lim
  let hi := binary_le' (intBin_natAbs.comp h.fst'.snd') lim
  let sm := sample_row_guard_poly.comp (((const (encOut:=U) 2).prod lim).prod ((const (encOut:=I) 0).prod h.snd'))
  exact bool_and' (bool_and' lo hi) sm

private theorem sign_hull_guard_output_poly :
    ComputableInPolyTime (fun p : (SignHullBudget×List SignHullSummary)=>
      if decide (p.2.length≤p.1.1.2) && p.2.all (signHullRowGuard p.1.2) then some p.2 else none)
      (encPair M Hs) OHs := by
  let ctx := fst M Hs
  let rows := snd M Hs
  let size := unary_le' ((length_list H).comp rows) ctx.fst'.snd'
  let guard := allWithInput (test:=fun (p : SignHullBudget×List SignHullSummary) h=>signHullRowGuard p.1.2 h) rows
    (sign_hull_row_guard_poly.comp (((fst (encPair M Hs) H).fst'.snd').prod (snd (encPair M Hs) H)))
  exact (bool_and' size guard).ite ((optionSome Hs).comp rows) (const none)

theorem bounded_sign_hull_step_poly :
    ComputableInPolyTime (fun p : (SignHullBudget×SignHullRunState)×Int=>boundedSignHullStep p.1.1 p.1.2 p.2) Q OHs := by
  let ctx := (fst Q Hs).fst'.fst'
  let old := snd Q Hs
  let w := (fst Q Hs).snd'
  let out := sign_hull_step_poly.comp ((ctx.fst'.fst'.prod w).prod old)
  let body := sign_hull_guard_output_poly.comp ((ctx.comp (fst (encPair Q Hs) Hs)).prod (snd (encPair Q Hs) Hs))
  have inner : ComputableInPolyTime (fun p : ((SignHullBudget×SignHullRunState)×Int)×List SignHullSummary=>
      (signHullStep p.1.1.1.1.1 p.1.2 p.2).bind fun out =>
        if decide (out.length≤p.1.1.1.1.2) && out.all (signHullRowGuard p.1.1.1.2) then some out else none) (encPair Q Hs) OHs :=
    (optionElimWithInput (body:=fun (p : ((SignHullBudget×SignHullRunState)×Int)×List SignHullSummary) (out : List SignHullSummary)=>if decide (out.length≤p.1.1.1.1.2) &&
      out.all (signHullRowGuard p.1.1.1.2) then some out else none)
      out (const (encOut:=OHs) none) body).of_enc_eq (fun p=>by
        simp only [Function.comp_apply]
        cases signHullStep p.1.1.1.1.1 p.1.2 p.2 <;> rfl)
  exact (optionElimWithInput (body:=fun p old=>(signHullStep p.1.1.1.1 p.2 old).bind fun out=>
    if decide (out.length≤p.1.1.1.2) && out.all (signHullRowGuard p.1.1.2) then some out else none)
    (fst (encPair M OHs) I).snd' (const (encOut:=OHs) none) inner).of_enc_eq
      (fun p=>by cases p.1.2 <;> rfl)

private def hullStateBound (n : Nat) : Nat := n*(2*(16*n+30)+1)+1

private theorem hull_state_bound_poly : PolyBounded (fun p : SignHullBudget×List Int=>(K p).length)
    (fun p=>hullStateBound (K p).length) := by
  unfold hullStateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul (((PolyBounded.const 16).mul .self).add (.const 30))).add (.const 1))).add (.const 1)

private theorem bounded_sign_hull_step_growth (p : SignHullBudget×List Int) (st : SignHullRunState) (w : Int)
    (_ : w∈p.2.reverse) :
    (OHs (boundedSignHullStep p.1 st w)).length≤(OHs st).length+hullStateBound (K p).length := by
  let n := (K p).length
  have b1 := (length_le_encPair_left (encPair R U) N p.1).trans (length_le_encPair_left M Is p)
  have cap : p.1.1.2≤n := by
    have h := (length_le_encPair_right R U p.1.1).trans b1
    simpa only [encUnary_apply,List.length_replicate] using h
  have lim : (N p.1.2).length≤n := (length_le_encPair_right (encPair R U) N p.1).trans (length_le_encPair_left M Is p)
  have endpoint (z : Int) (hz : z.natAbs≤p.1.2) : (I z).length≤n+1 := by
    have le := (length_encNat_mono hz).trans lim
    rw [length_encNat_eq_size] at le
    rw [length_encIntBin]
    omega
  cases st with
  | none => simp [boundedSignHullStep,encOption_none]
  | some hs =>
    cases step : signHullStep p.1.1.1 w hs with
    | none => simp [boundedSignHullStep,step,encOption_none]
    | some out =>
      simp only [boundedSignHullStep,Option.bind_some,step]
      split
      next pass =>
        have good : out.length≤p.1.1.2 ∧ out.all (signHullRowGuard p.1.2)=true := by
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using pass
        have len : out.length≤n := good.1.trans cap
        have rowSize (h : SignHullSummary) (mem : h∈out) : (H h).length≤16*n+30 := by
          obtain ⟨lo,hi,sm⟩ := (sign_hull_row_guard_iff _ _).mp (List.all_eq_true.mp good.2 h mem)
          have l := endpoint h.1.1 lo
          have r := endpoint h.1.2 hi
          have range : (V h.1).length≤3*(n+1)+1 := by
            rw [length_encPair]
            omega
          have samples : (O h.2).length≤2*(2*(n+1)+1)+1 := by
            cases eq : h.2 with
            | none => simp [encOption_none]
            | some xs =>
              rw [eq] at sm
              have sm' : xs.length≤2 ∧ ∀ z∈xs,z.natAbs≤p.1.2 := sm
              have bound : (Is xs).length≤2*(2*(n+1)+1) :=
                (length_encList_le I xs (fun z hz=>endpoint z (sm'.2 z hz))).trans (Nat.mul_le_mul_right _ sm'.1)
              rw [encOption_some,List.length_cons]
              omega
          rw [length_encPair]
          omega
        have bits : (Hs out).length≤n*(2*(16*n+30)+1) :=
          (length_encList_le H out rowSize).trans (Nat.mul_le_mul_right _ len)
        rw [encOption_some,List.length_cons]
        change (Hs out).length+1≤(OHs (some hs)).length+hullStateBound n
        unfold hullStateBound
        omega
      next => simp only [encOption_none,List.length_nil]; omega

theorem bounded_sign_hull_run_poly : ComputableInPolyTime boundedSignHullRun K OHs := by
  have run := foldlWith_of_bounded_growth (step:=boundedSignHullStep) (fst M Is)
    ((listReverse I).comp (snd M Is)) (const (encOut:=OHs) (some [singletonSignHull 0]))
    bounded_sign_hull_step_poly hull_state_bound_poly bounded_sign_hull_step_growth
  exact run.of_enc_eq (fun p=>by simp only [boundedSignHullRun,List.foldr_eq_foldl_reverse,Function.comp_def])

theorem sign_hull_run_poly :
    ComputableInPolyTime (fun p : Ramps×List Int=>signHullRun p.1 p.2) (encPair R Is) OHs := by
  let rs := fst R Is
  let ws := snd R Is
  let cap := unary_add' (unary_mul' (const 4) ((length_list RR).comp rs)) (const 2)
  let lim := field_limit_poly.comp ws
  exact (bounded_sign_hull_run_poly.comp (((rs.prod cap).prod lim).prod ws)).of_enc_eq
    (fun p=>by
      simp only [Function.comp_apply]
      rw [bounded_sign_hull_run_exact _ _ _ _ (by rfl) (by rfl)])

#print axioms bounded_sign_hull_run_exact
#print axioms sign_hull_run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
