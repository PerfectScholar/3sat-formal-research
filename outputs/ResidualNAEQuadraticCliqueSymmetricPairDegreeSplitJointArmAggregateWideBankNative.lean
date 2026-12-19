import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWideBank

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
private abbrev Lit := BatchBinary.encLit
private abbrev Cl := BatchBinary.encRow
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev F := encPair Ns I
private abbrev Fs := encList F
private abbrev G := encPair F Fs
private abbrev Pr := encCliqueProjection
private abbrev O := encOption E
private abbrev R := encOption B

theorem clique_wide_can_compile_poly :
    ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>cliqueWideCanCompile p.1 p.2) G B := by
  let p := id' (encIn:=Pr)
  let h := p.snd'.fst'
  let s := (length_list N).comp p.fst'
  let enough := unary_le' (const 3) s
  let two := beq s (unary_add' h (const 2))
  let three := beq s (unary_add' h (const 3))
  let check := bool_or' (beq h (const 0)) (bool_and' enough (bool_or' two three))
  exact check.comp clique_project_factor_poly

theorem clique_wide_helpers_poly :
    ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>cliqueWideHelpers p.1 p.2) G Ns := by
  let count := unary_sub' ((length_list N).comp clique_shared_poly) (const 3)
  exact listTakeWithInput clique_private_poly count

theorem clique_wide_literals_poly : ComputableInPolyTime cliqueWideLiterals Pr Cl := by
  let names := fst Ns (encPair U I)
  exact mapWithInput (f:=fun (_ : CliqueProjection) v=>(v,true)) names
    ((snd Pr N).prod (const (encOut:=B) true))

theorem clique_wide_weight_poly : ComputableInPolyTime cliqueWideWeight Pr I := by
  let p := id' (encIn:=Pr)
  let s := (length_list N).comp p.fst'
  let h := p.snd'.fst'
  let w := p.snd'.snd'
  refine ((beq s (unary_add' h (const 2))).ite w (intBin_mul' (const 2) w)).of_enc_eq ?_
  intro p
  by_cases same : p.1.length=p.2.1+2 <;> simp [cliqueWideWeight,same]

theorem clique_projection_floor_score_poly : ComputableInPolyTime cliqueProjectionFloorScore Pr I := by
  let w := (snd Ns (encPair U I)).snd'
  let n := clique_projected_size_poly
  let parity := unary_mod' n (const 2)
  let z := intBin_natCast.comp (unary_to_binary.comp n)
  let r := intBin_natCast.comp (unary_to_binary.comp parity)
  exact intBin_mul' w (intBin_sub' r z)

attribute [local irreducible] cliqueProjectFactor cliqueWideHelpers cliqueWideLiterals cliqueWideWeight
  cliqueProjectionFloorScore

theorem clique_wide_rows_poly :
    ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>cliqueWideRows p.1 p.2) G Ws := by
  let p := clique_project_factor_poly
  let h := p.snd'.fst'
  let w := p.snd'.snd'
  let uniformCode := uniform_poly.comp (p.fst'.prod (intBin_mul' (const 2) w))
  let chainCode := clique_chain_energy_rows_poly.comp ((clique_wide_weight_poly.comp p).prod
    (clique_wide_helpers_poly.prod (clique_wide_literals_poly.comp p)))
  refine ((beq h (const 0)).ite uniformCode chainCode).of_enc_eq ?_
  intro p
  by_cases zero : (cliqueProjectFactor p.1 p.2).2.1=0 <;> simp [cliqueWideRows,zero,Function.comp_apply]

theorem clique_wide_shift_poly :
    ComputableInPolyTime (fun p : CliqueFactor×CliqueBank=>cliqueWideShift p.1 p.2) G I := by
  let p := clique_project_factor_poly
  let h := p.snd'.fst'
  let floor := clique_projection_floor_score_poly.comp p
  let w := clique_wide_weight_poly.comp p
  let count := intBin_natCast.comp (unary_to_binary.comp
    (unary_add' ((length_list N).comp clique_wide_helpers_poly) (const 1)))
  let shift := intBin_sub' (intBin_neg.comp floor) (intBin_mul' w count)
  refine ((beq h (const 0)).ite (const 0) shift).of_enc_eq ?_
  intro p
  by_cases zero : (cliqueProjectFactor p.1 p.2).2.1=0 <;> simp [cliqueWideShift,zero,Function.comp_apply]

attribute [local irreducible] cliqueWideCanCompile cliqueWideRows cliqueWideShift

theorem clique_wide_bank_can_compile_poly : ComputableInPolyTime cliqueWideBankCanCompile Fs B :=
  allWithInput (test:=fun (bs : CliqueBank) b=>cliqueWideCanCompile b (bs.erase b))
    (id' (encIn:=Fs)) (clique_wide_can_compile_poly.comp ((snd Fs F).prod clique_erase_poly))

theorem clique_wide_bank_rows_poly : ComputableInPolyTime cliqueWideBankRows Fs Ws := by
  have item : ComputableInPolyTime (fun p : CliqueBank×CliqueFactor=>cliqueWideRows p.2 (p.1.erase p.2))
      (encPair Fs F) Ws := clique_wide_rows_poly.comp ((snd Fs F).prod clique_erase_poly)
  exact flatMapWithInput (f:=fun (bs : CliqueBank) b=>cliqueWideRows b (bs.erase b))
    (id' (encIn:=Fs)) item

theorem clique_wide_bank_shift_poly : ComputableInPolyTime cliqueWideBankShift Fs I := by
  have item : ComputableInPolyTime (fun p : CliqueBank×CliqueFactor=>cliqueWideShift p.2 (p.1.erase p.2))
      (encPair Fs F) I := clique_wide_shift_poly.comp ((snd Fs F).prod clique_erase_poly)
  exact intBin_sum.comp (mapWithInput (f:=fun (bs : CliqueBank) b=>cliqueWideShift b (bs.erase b))
    (id' (encIn:=Fs)) item)

attribute [local irreducible] cliqueWideBankRows cliqueWideBankShift cliqueWideBankCanCompile

theorem clique_wide_bank_energy_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueWideBankEnergy p.1 p.2) (encPair Fs I) O := by
  let bs := fst Fs I
  let target := snd Fs I
  let t := intBin_add' (intBin_mul' (const 2) target) (clique_wide_bank_shift_poly.comp bs)
  let rows := clique_wide_bank_rows_poly.comp bs
  exact (clique_wide_bank_can_compile_poly.comp bs).ite
    ((optionSome E).comp (t.prod rows)) (const none)

attribute [local irreducible] cliqueWideBankEnergy cliquePeelRunWith cliqueBankFloor

theorem aggregate_wide_bank_reduce_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>aggregateWideBankReduce p.1 p.2) (encPair Fs I) O := by
  let X := encPair Fs I
  let original := fst X Fs
  let rs := snd X Fs
  let bs := original.fst'
  let t := original.snd'
  let delta := intBin_sub' (clique_bank_floor_poly.comp bs) (clique_bank_floor_poly.comp rs)
  let target := intBin_sub' t delta
  let solve := clique_wide_bank_energy_poly.comp (rs.prod target)
  let run := clique_peel_run_with_poly clique_sharp_can_peel_poly
  exact solve.comp ((id' (encIn:=X)).prod (run.comp (fst Fs I)))

attribute [local irreducible] aggregateWideBankReduce cliqueBankCheck cliqueBankValid discoverCliqueBank

theorem aggregate_wide_reduce_poly : ComputableInPolyTime aggregateWideReduce E O := by
  let X := encPair E Fs
  let e := fst E Fs
  let bs := snd E Fs
  let raw := aggregate_wide_bank_reduce_poly.comp (bs.prod e.fst')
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
      (aggregateWideBankReduce bs r.1).filter (fun q=>decide (q.2.length<r.2.length)) else none)=
    O (if cliqueBankCheck r bs && cliqueBankValid bs then
      (aggregateWideBankReduce bs r.1).elim none (fun q=>if q.2.length<r.2.length then some q else none) else none)
  by_cases h : (cliqueBankCheck r bs && cliqueBankValid bs)=true
  · rw [ite_eq_left h,ite_eq_left h]
    cases reply : aggregateWideBankReduce bs r.1 <;> simp [Option.filter]
  · rw [ite_eq_right h,ite_eq_right h]

attribute [local irreducible] aggregateWideReduce projectedUnifiedDecide

theorem wide_aggregate_decide_poly : ComputableInPolyTime wideAggregateDecide E R := by
  refine (optionElimWithInput (body:=fun (_ : Energy) r=>projectedUnifiedDecide r)
    aggregate_wide_reduce_poly (const (encOut:=R) none)
    (projected_unified_decide_poly.comp (snd E E))).of_enc_eq ?_
  intro e
  cases h : aggregateWideReduce e <;> simp [wideAggregateDecide,h]

def wideCombinedOracle (e : Energy) : Option Bool :=
  (projectedCombinedOracle e).orElse fun _=>wideAggregateDecide e

theorem wide_combined_oracle_sound : AggregateOracleSound wideCombinedOracle := by
  intro e b hit
  cases h : projectedCombinedOracle e with
  | some c =>
    have yes : projectedCombinedOracle e=some b := by simpa [wideCombinedOracle,h] using hit
    exact projected_combined_oracle_sound yes
  | none =>
    have yes : wideAggregateDecide e=some b := by simpa [wideCombinedOracle,h] using hit
    exact wide_aggregate_decide_exact yes

theorem wide_combined_oracle_poly : ComputableInPolyTime wideCombinedOracle E R :=
  Recover.FourBoundary.or_else_poly projected_combined_oracle_poly wide_aggregate_decide_poly

def wideUnifiedDecide (e : Energy) : Option Bool :=
  (aggregateOracleDecide wideCombinedOracle e).orElse fun _=>projectedUnifiedDecide e

theorem wide_unified_decide_exact {e : Energy} {b : Bool} (hit : wideUnifiedDecide e=some b) :
    b=true↔Feasible e := by
  cases h : aggregateOracleDecide wideCombinedOracle e with
  | some c =>
    have yes : aggregateOracleDecide wideCombinedOracle e=some b := by simpa [wideUnifiedDecide,h] using hit
    exact aggregate_oracle_decide_exact (oracle:=wideCombinedOracle) wide_combined_oracle_sound yes
  | none => exact projected_unified_decide_exact (show projectedUnifiedDecide e=some b from by
      simpa [wideUnifiedDecide,h] using hit)

theorem wideUnifiedDecide_poly : ComputableInPolyTime wideUnifiedDecide E R :=
  Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly wide_combined_oracle_poly) projected_unified_decide_poly

theorem wide_unified_preserves_projected {e : Energy} {b : Bool} (old : projectedUnifiedDecide e=some b) :
    wideUnifiedDecide e=some b := by
  cases h : aggregateOracleDecide wideCombinedOracle e with
  | none => simp [wideUnifiedDecide,h,old]
  | some c =>
    have found : wideUnifiedDecide e=some c := by simp [wideUnifiedDecide,h]
    have eq : c=b := Bool.eq_iff_iff.mpr ((wide_unified_decide_exact found).trans (projected_unified_decide_exact old).symm)
    simpa [eq] using found

theorem P_eq_NP_of_wide_unified_complete
    (total : ∀ e,Fixed.run e=none → ∃ b,wideUnifiedDecide e=some b)
    {α : Type} (enc : α ↪ List Bool) : Cslib.Complexity.P enc=NP enc := by
  let check := fun e=>(wideUnifiedDecide e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput wideUnifiedDecide_poly (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using wide_unified_decide_exact hit

#print axioms clique_wide_bank_energy_poly
#print axioms aggregate_wide_bank_reduce_poly
#print axioms aggregate_wide_reduce_poly
#print axioms wide_aggregate_decide_poly
#print axioms wide_unified_decide_exact
#print axioms wideUnifiedDecide_poly
#print axioms wide_unified_preserves_projected
#print axioms P_eq_NP_of_wide_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

