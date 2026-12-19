import ResidualColourPaletteBoundaryGateWitnessPrivateBlockersNative
import ResidualColourPaletteBoundaryGateWitnessTwoWayReplacementControls

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)
open TwoWay.Controls (lit)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

private theorem service_exact {o : Oracle} {rs : CNF Nat} {x u v : Lit}
    {l r row : Clause Nat} :
    service ((o,rs,x,u,v),(l,r)) row = true ↔
      (u ∈ row ∨ v ∈ row) ∨ ∃ t ∈ row,permitted ((o,rs,x,u,v),(l,r)) t = true := by
  simp only [service,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true]

theorem private_pairs_shrink {o : Oracle} {rs : CNF Nat} {mask : Clause Nat} {x u v : Lit}
    (aliveU : u ∈ mask) (aliveV : v ∈ mask)
    (possible : hasPrivatePair (o,rs.map (fun r => narrowRow (mask,r)),x,u,v) = true) :
    hasPrivatePair (o,rs,x,u,v) = true := by
  obtain ⟨afterL,memL,afterR,memR,left,right,all⟩ := hasPrivatePair_exact.mp possible
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp memL
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp memR
  obtain ⟨newU,noV⟩ := privateCandidate_exact.mp left
  obtain ⟨newV,noU⟩ := privateCandidate_exact.mp right
  refine hasPrivatePair_exact.mpr ⟨l,hl,r,hr,
    privateCandidate_exact.mpr ⟨(narrowRow_exact.mp newU).1,fun h => noV (narrowRow_exact.mpr ⟨h,aliveV⟩)⟩,
    privateCandidate_exact.mpr ⟨(narrowRow_exact.mp newV).1,fun h => noU (narrowRow_exact.mpr ⟨h,aliveU⟩)⟩,?_⟩
  intro row seen
  apply service_exact.mpr
  rcases service_exact.mp (all _ (List.mem_map_of_mem seen)) with (byU | byV) | ⟨t,used,permitted_⟩
  · exact .inl (.inl (narrowRow_exact.mp byU).1)
  · exact .inl (.inr (narrowRow_exact.mp byV).1)
  · obtain ⟨there,live⟩ := narrowRow_exact.mp used
    obtain ⟨notL,notR,fx,fu,fv⟩ := permitted_exact.mp permitted_
    exact .inr ⟨t,there,permitted_exact.mpr
      ⟨fun h => notL (narrowRow_exact.mpr ⟨h,live⟩),fun h => notR (narrowRow_exact.mpr ⟨h,live⟩),fx,fu,fv⟩⟩

theorem private_relaxation_exact {o : Oracle} {rs : CNF Nat} {x u v : Lit} (apart : u ≠ v) :
    hasPrivatePair (o,rs,x,u,v) = true ↔
      ∃ ps,covers (rs,ps) = true ∧
        (∃ l ∈ rs,PrivateFor ps u l) ∧ (∃ r ∈ rs,PrivateFor ps v r) ∧
        ∀ t ∈ ps,t ≠ u → t ≠ v → fitsThree o (x,u,v) t = true := by
  constructor
  · intro passes
    obtain ⟨l,hl,r,hr,left,right,all⟩ := hasPrivatePair_exact.mp passes
    obtain ⟨ul,notVL⟩ := privateCandidate_exact.mp left
    obtain ⟨vr,notUR⟩ := privateCandidate_exact.mp right
    let rest := rs.flatten.filter (permitted ((o,rs,x,u,v),(l,r)))
    let ps := u::v::rest
    refine ⟨ps,covers_exact.mpr (fun row atR => ?_),⟨l,hl,ul,?_⟩,⟨r,hr,vr,?_⟩,fun t ht nu nv => ?_⟩
    · rcases service_exact.mp (all _ atR) with (hitU | hitV) | ⟨t,here,yes⟩
      · exact ⟨u,hitU,List.mem_cons_self⟩
      · exact ⟨v,hitV,List.mem_cons_of_mem _ List.mem_cons_self⟩
      · have extra : t ∈ rest := List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨row,atR,here⟩,yes⟩
        exact ⟨t,here,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ extra)⟩
    · intro t here ht
      rcases List.mem_cons.mp ht with eq | more
      · exact eq
      · rcases List.mem_cons.mp more with rfl | extra
        · exact (notVL here).elim
        · exact ((permitted_exact.mp (List.mem_filter.mp extra).2).1 here).elim
    · intro t here ht
      rcases List.mem_cons.mp ht with rfl | more
      · exact (notUR here).elim
      · rcases List.mem_cons.mp more with eq | extra
        · exact eq
        · exact ((permitted_exact.mp (List.mem_filter.mp extra).2).2.1 here).elim
    · have extra := (List.mem_cons.mp ((List.mem_cons.mp ht).resolve_left nu)).resolve_left nv
      exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp extra).2).2
  · rintro ⟨ps,all,⟨l,hl,pl⟩,⟨r,hr,pr⟩,fit⟩
    obtain ⟨p,ph,pu⟩ := covers_exact.mp all _ hl
    obtain ⟨q,qh,qv⟩ := covers_exact.mp all _ hr
    have hu : u ∈ ps := pl.2 _ ph pu ▸ pu
    have hv : v ∈ ps := pr.2 _ qh qv ▸ qv
    refine hasPrivatePair_exact.mpr ⟨l,hl,r,hr,privateCandidate_exact.mpr ⟨pl.1,?_⟩,
      privateCandidate_exact.mpr ⟨pr.1,?_⟩,fun row atR => ?_⟩
    · exact fun h => apart (pl.2 _ h hv).symm
    · exact fun h => apart (pr.2 _ h hu)
    · obtain ⟨t,there,on⟩ := covers_exact.mp all _ atR
      apply service_exact.mpr
      by_cases sameU : t = u
      · exact .inl (.inl (sameU ▸ there))
      by_cases sameV : t = v
      · exact .inl (.inr (sameV ▸ there))
      have outsideL : t ∉ l := fun h => sameU (pl.2 _ h on)
      have outsideR : t ∉ r := fun h => sameV (pr.2 _ h on)
      have good := fit t on sameU sameV
      simp only [fitsThree,Bool.and_eq_true,Bool.not_eq_true'] at good
      exact .inr ⟨t,there,permitted_exact.mpr ⟨outsideL,outsideR,good.1.1,good.1.2,good.2⟩⟩

private abbrev oldMiss := TwoWay.Controls.query false
private abbrev original := TwoWay.Controls.rows 0

theorem matched_old_fixed : TwoWay.execute oldMiss = original := TwoWay.Controls.negative_fixed

theorem matched_no_two_private :
    hasPrivatePair (oldMiss.1,outside original (lit 0),lit 0,lit 3,lit 4) = false := by
  decide +kernel

theorem matched_new_choice : choose (oldMiss.1,oldMiss.2,prepare oldMiss) =
    some TwoWay.Controls.examplePair := by
  apply beq_iff_eq.mp
  decide +kernel

theorem matched_binary : execute oldMiss = [[lit 1,lit 2],[lit 5]] := by decide +kernel

theorem prior_raw_binary_declines :
    TwoWay.tryClosure (TwoWay.Controls.rawFrame false) = none := by decide +kernel

theorem new_raw_binary : (tryClosure (TwoWay.Controls.rawFrame false)).isSome = true := by
  decide +kernel

theorem new_raw_entry : run (TwoWay.Controls.raw false) = some true := by
  obtain ⟨ans,got⟩ := Option.isSome_iff_exists.mp new_raw_binary
  have open_ : (WitnessSplit.prepare (TwoWay.Controls.raw false)).1 = false := by decide +kernel
  have first : run (TwoWay.Controls.raw false) = some ans := by
    have hit : tryClosure (Exchange.attach (Latent.openFrame
        (Roots.preparedScope (WitnessSplit.prepare (TwoWay.Controls.raw false))))) = some ans := got
    simp [run,attempt,open_,solve,hit]
  have sat : (TwoWay.Controls.raw false).Satisfiable :=
    ⟨fun k => k == 1 || k == 5,by decide⟩
  have yes := (run_exact first).mpr sat
  rwa [yes] at first

def overlapRows : CNF Nat := [[lit 1,lit 3],[lit 2,lit 4],[lit 3,lit 4]]

theorem overlap_different_private_occurrences :
    privateCandidate [lit 1,lit 3] (lit 1) (lit 2) = true ∧
    privateCandidate [lit 2,lit 4] (lit 2) (lit 1) = true := by decide

theorem overlap_unserved :
    hasPrivatePair (build [],overlapRows,lit 0,lit 1,lit 2) = false := by decide +kernel

def gapRows : CNF Nat :=
  [[lit 1,lit 3],[lit 2,lit 4],[lit 3,lit 5],[lit 4,lit 6]]

def gapBase : CNF Nat := [[(5,false),(6,false)]]

theorem individually_served : mayNeedBoth (build gapBase,gapRows,lit 0,lit 1,lit 2) = true := by
  decide +kernel

theorem no_joint_private_model :
    ¬ ∃ ps,covers (gapRows,ps) = true ∧ BinaryClauseMinimum.Model gapBase (lit 0::ps) ∧
      (∃ l ∈ gapRows,PrivateFor ps (lit 1) l) ∧ (∃ r ∈ gapRows,PrivateFor ps (lit 2) r) := by
  rintro ⟨ps,covered,model,⟨l,hl,pl⟩,⟨r,hr,pr⟩⟩
  have rowL : l = [lit 1,lit 3] := by
    have one := pl.1
    simp only [gapRows,List.mem_cons,List.mem_nil_iff,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> revert one <;> decide
  have rowR : r = [lit 2,lit 4] := by
    have one := pr.1
    simp only [gapRows,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> revert one <;> decide
  subst l
  subst r
  have no3 : lit 3 ∉ ps := fun h => (by decide : lit 3 ≠ lit 1) (pl.2 _ (by decide) h)
  have no4 : lit 4 ∉ ps := fun h => (by decide : lit 4 ≠ lit 2) (pr.2 _ (by decide) h)
  have yes5 : lit 5 ∈ ps := by
    obtain ⟨t,one,used⟩ := covers_exact.mp covered [lit 3,lit 5] (by decide)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at one
    rcases one with rfl | rfl
    · exact (no3 used).elim
    · exact used
  have yes6 : lit 6 ∈ ps := by
    obtain ⟨t,one,used⟩ := covers_exact.mp covered [lit 4,lit 6] (by decide)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at one
    rcases one with rfl | rfl
    · exact (no4 used).elim
    · exact used
  obtain ⟨a,hb,pins⟩ := model
  have a5 : a 5 = true := pins _ (List.mem_cons_of_mem _ yes5)
  have a6 : a 6 = true := pins _ (List.mem_cons_of_mem _ yes6)
  simp [gapBase,CNF.eval_cons,Clause.eval_cons,a5,a6] at hb

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Controls
