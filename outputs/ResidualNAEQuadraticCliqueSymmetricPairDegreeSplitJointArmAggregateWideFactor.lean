import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWeightedChainNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateProjectedCompileNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def cliqueWideCanCompile (b : CliqueFactor) (bs : CliqueBank) : Bool :=
  let p := cliqueProjectFactor b bs
  p.2.1==0 || (decide (3≤p.1.length) && (p.1.length==p.2.1+2 || p.1.length==p.2.1+3))

def cliqueWideLiterals (p : CliqueProjection) : Clause Nat := p.1.map (fun v=>(v,true))

def cliqueWideHelpers (b : CliqueFactor) (bs : CliqueBank) : List Nat :=
  (cliquePrivate b bs).take ((cliqueShared b bs).length-3)

def cliqueWideWeight (p : CliqueProjection) : Int :=
  if p.1.length=p.2.1+2 then p.2.2 else 2*p.2.2

def cliqueWideRows (b : CliqueFactor) (bs : CliqueBank) : List Coupling :=
  let p := cliqueProjectFactor b bs
  if p.2.1=0 then uniform p.1 (2*p.2.2)
  else cliqueChainEnergyRows (cliqueWideWeight p) (cliqueWideHelpers b bs) (cliqueWideLiterals p)

def cliqueWideShift (b : CliqueFactor) (bs : CliqueBank) : Int :=
  let p := cliqueProjectFactor b bs
  if p.2.1=0 then 0
  else -cliqueProjectionFloorScore p-cliqueWideWeight p*(((cliqueWideHelpers b bs).length+1:Nat):Int)

theorem clique_wide_compile_cases {b : CliqueFactor} {bs : CliqueBank}
    (ok : cliqueWideCanCompile b bs=true) :
    (cliquePrivate b bs).length=0∨
      (3≤(cliqueShared b bs).length ∧
       ((cliqueShared b bs).length=(cliquePrivate b bs).length+2∨
        (cliqueShared b bs).length=(cliquePrivate b bs).length+3)) := by
  unfold cliqueWideCanCompile cliqueProjectFactor at ok
  rcases Bool.or_eq_true_iff.mp ok with none|rest
  · exact Or.inl (beq_iff_eq.mp none)
  · obtain ⟨large,gap⟩ := Bool.and_eq_true_iff.mp rest
    refine Or.inr ⟨of_decide_eq_true large,?_⟩
    rcases Bool.or_eq_true_iff.mp gap with two|three
    · exact Or.inl (beq_iff_eq.mp two)
    · exact Or.inr (beq_iff_eq.mp three)

theorem clique_wide_helper_properties (b : CliqueFactor) (bs : CliqueBank)
    (nd : b.1.Nodup) (large : 3≤(cliqueShared b bs).length)
    (gap : (cliqueShared b bs).length=(cliquePrivate b bs).length+2∨
      (cliqueShared b bs).length=(cliquePrivate b bs).length+3) :
    (cliqueWideLiterals (cliqueProjectFactor b bs)).length=(cliqueWideHelpers b bs).length+3 ∧
      (cliqueWideHelpers b bs).Nodup ∧
      (∀ h∈cliqueWideHelpers b bs,h∉(cliqueWideLiterals (cliqueProjectFactor b bs)).map Prod.fst) ∧
      (∀ h∈cliqueWideHelpers b bs,h∈b.1 ∧ h∉cliqueBankNames bs) := by
  have enough : (cliqueShared b bs).length-3≤(cliquePrivate b bs).length := by omega
  have count : (cliqueWideHelpers b bs).length=(cliqueShared b bs).length-3 := by
    simp [cliqueWideHelpers,Nat.min_eq_left enough]
  have width : (cliqueWideLiterals (cliqueProjectFactor b bs)).length=(cliqueWideHelpers b bs).length+3 := by
    simp [cliqueWideLiterals,cliqueProjectFactor,count]
    omega
  have privatePart : ∀ h∈cliqueWideHelpers b bs,h∈b.1∧h∉cliqueBankNames bs := by
    intro h used
    exact clique_private_mem_iff.mp (List.mem_of_mem_take used)
  refine ⟨width,(nd.filter _).take,?_,privatePart⟩
  intro h used inLits
  have inShared : h∈cliqueShared b bs := by simpa [cliqueWideLiterals,cliqueProjectFactor,List.map_map,Function.comp_def] using inLits
  exact (privatePart h used).2 (clique_shared_mem_iff.mp inShared).2

theorem clique_wide_literal_bad (p : CliqueProjection) (a : Nat→Bool) :
    cliqueLiteralBad (cliqueWideLiterals p) a=if cliqueProjectionMixed p a then 0 else 1 := by
  have on : true∈p.1.map a↔0<p.1.countP a := by
    rw [List.mem_map,List.countP_pos_iff]
  have off : false∈p.1.map a↔p.1.countP a<p.1.length := by
    rw [List.mem_map,List.countP_lt_length_iff]
  unfold cliqueLiteralBad cliqueWideLiterals cliqueNAEBad
  have same : (p.1.map (fun v=>(v,true))).map (fun l : Literal Nat=>l.eval a)=p.1.map a := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    cases h : a v <;> simp [Literal.eval,h,Function.comp_apply]
  rw [same]
  simp only [on,off]

theorem clique_wide_gap_score (p : CliqueProjection) (a : Nat→Bool)
    (gap : p.1.length=p.2.1+2∨p.1.length=p.2.1+3) :
    cliqueProjectedScore p a=cliqueProjectionFloorScore p+
      4*cliqueWideWeight p*(cliqueLiteralBad (cliqueWideLiterals p) a:Int) := by
  rw [clique_projected_gap_two_three p gap a,clique_wide_literal_bad]
  by_cases mixed : cliqueProjectionMixed p a
  · rw [ite_eq_left mixed,ite_eq_left mixed]
    simp
  · rw [ite_eq_right mixed,ite_eq_right mixed]
    rcases gap with h|h
    · have sub : p.1.length-p.2.1=2 := by omega
      have par : cliqueProjectedSize p%2=0 := by unfold cliqueProjectedSize; omega
      simp [cliqueWideWeight,h,par]
      ring
    · have sub : p.1.length-p.2.1=3 := by omega
      have par : cliqueProjectedSize p%2=1 := by unfold cliqueProjectedSize; omega
      have notTwo : p.1.length≠p.2.1+2 := by omega
      simp [cliqueWideWeight,notTwo,sub,par]
      ring

private theorem clique_wide_no_private (b : CliqueFactor) (bs : CliqueBank) (a : Nat→Bool)
    (none : (cliquePrivate b bs).length=0) :
    (cliqueProjectedScore (cliqueProjectFactor b bs) a:ℚ)=
      energyCost a (cliqueWideRows b bs)-(cliqueWideShift b bs:ℚ) := by
  let p := cliqueProjectFactor b bs
  have zero : p.2.1=0 := none
  have ok : cliqueProjectionCanCompile p=true := by simp [cliqueProjectionCanCompile,zero]
  have eq := clique_projection_compile_exact p a ok
  unfold cliqueWideRows cliqueWideShift
  change (cliqueProjectedScore p a:ℚ)=energyCost a (if p.2.1=0 then uniform p.1 (2*p.2.2) else _)-
    ((if p.2.1=0 then 0 else _ :Int):ℚ)
  simpa [cliqueProjectionRows,cliqueProjectionWeight,cliqueProjectionShift,zero] using eq

theorem clique_wide_factor_lower (b : CliqueFactor) (bs : CliqueBank) (a : Nat→Bool)
    (nd : b.1.Nodup) (nn : 0≤b.2) (ok : cliqueWideCanCompile b bs=true) :
    (cliqueProjectedScore (cliqueProjectFactor b bs) a:ℚ)≤
      energyCost a (cliqueWideRows b bs)-(cliqueWideShift b bs:ℚ) := by
  let p := cliqueProjectFactor b bs
  rcases clique_wide_compile_cases ok with none|⟨large,gap⟩
  · exact (clique_wide_no_private b bs a none).le
  · by_cases zero : p.2.1=0
    · exact (clique_wide_no_private b bs a zero).le
    · obtain ⟨size,_,_,_⟩ := clique_wide_helper_properties b bs nd large gap
      have pgap : p.1.length=p.2.1+2∨p.1.length=p.2.1+3 := gap
      have wn : 0≤cliqueWideWeight p := by
        have nonneg : 0≤p.2.2 := nn
        unfold cliqueWideWeight
        split <;> omega
      have lower := clique_chain_energy_lower (cliqueWideWeight p) wn
        (cliqueWideHelpers b bs) (cliqueWideLiterals p) size a
      have score := clique_wide_gap_score p a pgap
      change (cliqueProjectedScore p a:ℚ)≤energyCost a (if p.2.1=0 then uniform p.1 (2*p.2.2) else
        cliqueChainEnergyRows (cliqueWideWeight p) (cliqueWideHelpers b bs) (cliqueWideLiterals p))-
        ((if p.2.1=0 then 0 else -cliqueProjectionFloorScore p-
          cliqueWideWeight p*(((cliqueWideHelpers b bs).length+1:Nat):Int):Int):ℚ)
      rw [ite_eq_right zero,ite_eq_right zero,score]
      push_cast
      push_cast at lower
      linarith

theorem clique_wide_factor_attained (b : CliqueFactor) (bs : CliqueBank) (a : Nat→Bool)
    (nd : b.1.Nodup) (ok : cliqueWideCanCompile b bs=true) :
    ∃ c : Nat→Bool,(∀ v∈cliqueBankNames bs,c v=a v) ∧
      (cliqueProjectedScore (cliqueProjectFactor b bs) a:ℚ)=
        energyCost c (cliqueWideRows b bs)-(cliqueWideShift b bs:ℚ) := by
  let p := cliqueProjectFactor b bs
  by_cases zero : p.2.1=0
  · exact ⟨a,fun _ _=>rfl,clique_wide_no_private b bs a zero⟩
  · rcases clique_wide_compile_cases ok with none|⟨large,gap⟩
    · exact (zero none).elim
    · obtain ⟨size,unique,apart,inside⟩ := clique_wide_helper_properties b bs nd large gap
      have pgap : p.1.length=p.2.1+2∨p.1.length=p.2.1+3 := gap
      obtain ⟨c,agree,paid⟩ := clique_chain_energy_attained (cliqueWideWeight p)
        (cliqueWideHelpers b bs) (cliqueWideLiterals p) size unique apart a
      refine ⟨c,(fun v hv=>agree v (fun listed=>(inside v listed).2 hv)),?_⟩
      have score := clique_wide_gap_score p a pgap
      change (cliqueProjectedScore p a:ℚ)=energyCost c (if p.2.1=0 then uniform p.1 (2*p.2.2) else
        cliqueChainEnergyRows (cliqueWideWeight p) (cliqueWideHelpers b bs) (cliqueWideLiterals p))-
        ((if p.2.1=0 then 0 else -cliqueProjectionFloorScore p-
          cliqueWideWeight p*(((cliqueWideHelpers b bs).length+1:Nat):Int):Int):ℚ)
      rw [ite_eq_right zero,ite_eq_right zero,score,paid]
      push_cast
      ring

theorem clique_wide_factor_congr (b : CliqueFactor) (bs : CliqueBank) (a c : Nat→Bool)
    (nd : b.1.Nodup) (ok : cliqueWideCanCompile b bs=true) (same : ∀ v∈b.1,c v=a v) :
    energyCost c (cliqueWideRows b bs)=energyCost a (cliqueWideRows b bs) := by
  let p := cliqueProjectFactor b bs
  by_cases zero : p.2.1=0
  · have tallyEq : tally c p.1=tally a p.1 := by
      unfold tally
      congr 1
      apply List.map_congr_left
      intro v hv
      have inside : v∈b.1 := (clique_shared_mem_iff.mp hv).1
      simp [same v inside]
    have ec := uniform_square c p.1 (2*p.2.2)
    have ea := uniform_square a p.1 (2*p.2.2)
    rw [tallyEq] at ec
    change energyCost c (if p.2.1=0 then uniform p.1 (2*p.2.2) else _)=
      energyCost a (if p.2.1=0 then uniform p.1 (2*p.2.2) else _)
    simp only [ite_eq_left zero]
    linarith
  · rcases clique_wide_compile_cases ok with none|⟨large,gap⟩
    · exact (zero none).elim
    · obtain ⟨size,_,_,inside⟩ := clique_wide_helper_properties b bs nd large gap
      change energyCost c (if p.2.1=0 then _ else
        cliqueChainEnergyRows (cliqueWideWeight p) (cliqueWideHelpers b bs) (cliqueWideLiterals p))=
        energyCost a (if p.2.1=0 then _ else
        cliqueChainEnergyRows (cliqueWideWeight p) (cliqueWideHelpers b bs) (cliqueWideLiterals p))
      simp only [ite_eq_right zero]
      apply clique_chain_energy_congr _ _ _ size
      intro v hv
      apply same v
      rcases hv with hl|hh
      · have shared : v∈cliqueShared b bs := by
          simpa [cliqueWideLiterals,p,cliqueProjectFactor,List.map_map,Function.comp_def] using hl
        exact (clique_shared_mem_iff.mp shared).1
      · exact (inside v hh).1

#print axioms clique_wide_helper_properties
#print axioms clique_wide_literal_bad
#print axioms clique_wide_gap_score
#print axioms clique_wide_factor_lower
#print axioms clique_wide_factor_attained
#print axioms clique_wide_factor_congr

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

