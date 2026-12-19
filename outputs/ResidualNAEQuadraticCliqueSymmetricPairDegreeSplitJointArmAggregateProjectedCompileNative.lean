import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateProjectedCompile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Ns := encList N
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev F := encPair Ns I
private abbrev Fs := encList F
private abbrev P := encCliqueProjection
private abbrev Ps := encCliqueProjectionBank
private abbrev O := encOption E
private abbrev R := encOption B

theorem clique_projection_can_compile_poly : ComputableInPolyTime cliqueProjectionCanCompile P B := by
  let hidden := (snd Ns (encPair U I)).fst'
  let size := (length_list N).comp (fst Ns (encPair U I))
  exact bool_or' (beq hidden (const 0)) (bool_and' (beq size (const 3)) (beq hidden (const 1)))

theorem clique_projection_weight_poly : ComputableInPolyTime cliqueProjectionWeight P I := by
  let p := snd Ns (encPair U I)
  refine ((beq p.fst' (const 0)).ite (intBin_mul' (const 2) p.snd') p.snd').of_enc_eq ?_
  intro p
  by_cases h : p.2.1=0 <;> simp [cliqueProjectionWeight,h]

theorem clique_projection_shift_poly : ComputableInPolyTime cliqueProjectionShift P I := by
  let p := snd Ns (encPair U I)
  refine ((beq p.fst' (const 0)).ite (const 0) (intBin_mul' (const 3) p.snd')).of_enc_eq ?_
  intro p
  by_cases h : p.2.1=0 <;> simp [cliqueProjectionShift,h]

theorem clique_projection_rows_poly : ComputableInPolyTime cliqueProjectionRows P Ws :=
  uniform_poly.comp ((fst Ns (encPair U I)).prod clique_projection_weight_poly)

attribute [local irreducible] cliqueProjectionRows cliqueProjectionShift

theorem clique_projection_compile_rows_poly : ComputableInPolyTime cliqueProjectionCompileRows Ps Ws := by
  have item : ComputableInPolyTime (fun p : CliqueProjectionBank×CliqueProjection=>cliqueProjectionRows p.2)
      (encPair Ps P) Ws := clique_projection_rows_poly.comp (snd Ps P)
  exact flatMapWithInput (f:=fun (_ : CliqueProjectionBank) p=>cliqueProjectionRows p) (id' (encIn:=Ps)) item

theorem clique_projection_compile_shift_poly : ComputableInPolyTime cliqueProjectionCompileShift Ps I :=
  intBin_sum.comp (map clique_projection_shift_poly)

attribute [local irreducible] cliqueProjectBank cliqueProjectionCompileRows cliqueProjectionCompileShift
  cliqueProjectionCanCompile

theorem clique_projected_energy_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueProjectedEnergy p.1 p.2) (encPair Fs I) O := by
  let ps := fst Ps I
  let target := snd Ps I
  let shift := clique_projection_compile_shift_poly.comp ps
  let t := intBin_add' (intBin_mul' (const 2) target) shift
  let rows := clique_projection_compile_rows_poly.comp ps
  let each := allWithInput (test:=fun (_ : CliqueProjectionBank×Int) p=>cliqueProjectionCanCompile p)
    ps (clique_projection_can_compile_poly.comp (snd (encPair Ps I) P))
  let good := (optionSome E).comp (t.prod rows)
  exact (each.ite good (const none)).comp ((clique_project_bank_poly.comp (fst Fs I)).prod (snd Fs I))

attribute [local irreducible] cliqueProjectedEnergy cliquePeelRunWith cliqueBankFloor

theorem aggregate_projection_bank_reduce_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateProjectionBankReduce p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let bs := original.fst'
  let t := original.snd'
  let delta := intBin_sub' (clique_bank_floor_poly.comp bs) (clique_bank_floor_poly.comp rs)
  let target := intBin_sub' t delta
  let solve := clique_projected_energy_poly.comp (rs.prod target)
  let run := clique_peel_run_with_poly clique_sharp_can_peel_poly
  exact solve.comp ((id' (encIn:=X)).prod (run.comp (fst Fs I)))

attribute [local irreducible] aggregateProjectionBankReduce cliqueBankCheck cliqueBankValid discoverCliqueBank

theorem aggregate_projected_reduce_poly : ComputableInPolyTime aggregateProjectedReduce E O := by
  let X := encPair E Fs
  let e := fst E Fs
  let bs := snd E Fs
  let raw := aggregate_projection_bank_reduce_poly.comp (bs.prod e.fst')
  let input := fst X E
  let q := snd X E
  let smaller := unary_lt' ((length_list W).comp q.snd') ((length_list W).comp input.fst'.snd')
  let answer := smaller.ite (optionSome E |>.comp q) (const (encOut:=O) none)
  have keep : ComputableInPolyTime (fun p : (Energy×CliqueBank)×Energy=>
      if p.2.2.length<p.1.1.2.length then some p.2 else none) (encPair X E) O := by
    refine answer.of_enc_eq ?_
    intro p
    by_cases h : p.2.2.length<p.1.1.2.length <;> simp [h]
  let filter := optionElimWithInput (body:=fun (p : Energy×CliqueBank) q=>
    if q.2.length<p.1.2.length then some q else none) raw (const none) keep
  let valid := bool_and' clique_bank_check_poly (clique_bank_valid_poly.comp bs)
  let run := (valid.ite filter (const none)).comp (id'.prod (discover_clique_bank_poly.comp (snd I Ws)))
  refine (run.comp Recover.normalize_poly).of_enc_eq ?_
  intro e
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  change O (if cliqueBankCheck r bs && cliqueBankValid bs then
      (aggregateProjectionBankReduce bs r.1).filter (fun q=>decide (q.2.length<r.2.length)) else none)=
    O (if cliqueBankCheck r bs && cliqueBankValid bs then
      (aggregateProjectionBankReduce bs r.1).elim none (fun q=>if q.2.length<r.2.length then some q else none) else none)
  by_cases h : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · rw [ite_eq_left h,ite_eq_left h]
    cases reply : aggregateProjectionBankReduce bs r.1 <;> simp [Option.filter]
  · rw [ite_eq_right h,ite_eq_right h]

attribute [local irreducible] aggregateProjectedReduce sharpUnifiedDecide

theorem projected_aggregate_decide_poly : ComputableInPolyTime projectedAggregateDecide E R := by
  refine (optionElimWithInput (body:=fun (_ : Energy) r=>sharpUnifiedDecide r)
    aggregate_projected_reduce_poly (const (encOut:=R) none) (sharp_unified_decide_poly.comp (snd E E))).of_enc_eq ?_
  intro e
  cases h : aggregateProjectedReduce e <;> simp [projectedAggregateDecide,h]

def projectedCombinedOracle (e : Energy) : Option Bool :=
  (sharpAggregateDecide e).orElse fun _=>projectedAggregateDecide e

theorem projected_combined_oracle_sound : AggregateOracleSound projectedCombinedOracle := by
  intro e b hit
  cases h : sharpAggregateDecide e with
  | some c => exact sharp_aggregate_decide_exact (show sharpAggregateDecide e=some b from by
      simpa [projectedCombinedOracle,h] using hit)
  | none => exact projected_aggregate_decide_exact (show projectedAggregateDecide e=some b from by
      simpa [projectedCombinedOracle,h] using hit)

theorem projected_combined_oracle_poly : ComputableInPolyTime projectedCombinedOracle E R :=
  Recover.FourBoundary.or_else_poly sharp_aggregate_decide_poly projected_aggregate_decide_poly

def projectedUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide projectedCombinedOracle e).orElse fun _=>sharpUnifiedDecide e

theorem projected_unified_decide_exact {e : Energy} {b : Bool} (hit : projectedUnifiedDecide e=some b) :
    b=true↔Feasible e := by
  cases h : aggregateOracleDecide projectedCombinedOracle e with
  | some c =>
    have yes : aggregateOracleDecide projectedCombinedOracle e=some b := by simpa [projectedUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=projectedCombinedOracle) projected_combined_oracle_sound yes
  | none => exact sharp_unified_decide_exact (show sharpUnifiedDecide e=some b from by
      simpa [projectedUnifiedDecide,h] using hit)

theorem projected_unified_decide_poly : ComputableInPolyTime projectedUnifiedDecide E R :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly projected_combined_oracle_poly) sharp_unified_decide_poly

theorem P_eq_NP_of_projected_unified_complete
    (total : ∀ e,Fixed.run e=none → ∃ b,projectedUnifiedDecide e=some b)
    {α : Type} (enc : α ↪ List Bool) : Cslib.Complexity.P enc=NP enc := by
  let check := fun e=>(projectedUnifiedDecide e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput projected_unified_decide_poly (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using projected_unified_decide_exact hit

#print axioms clique_projected_energy_poly
#print axioms aggregate_projection_bank_reduce_poly
#print axioms aggregate_projected_reduce_poly
#print axioms projected_aggregate_decide_poly
#print axioms projected_unified_decide_exact
#print axioms projected_unified_decide_poly
#print axioms P_eq_NP_of_projected_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

