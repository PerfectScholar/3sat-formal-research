import ResidualComponentCutLocalClosureSchedule
import ResidualScopeGuardResolutionChainsNative
import ResidualBoundedPivotNative
import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCutsNative

/-! Charge the full alternating computation with a polynomial bound on every stage. -/
namespace CanonicalResidual.ComponentCutLocalClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev N := encNat
private abbrev S := encPair B C

theorem widthCheck_poly : ComputableInPolyTime widthCheck C B := by
  exact allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))

theorem learned_poly : ComputableInPolyTime learned C C :=
  (AutarkyProfile.dedup_poly R).comp PinSummary.ExteriorScope.GuardResolutionChains.strengthen_poly

theorem start_poly : ComputableInPolyTime start C S := by
  exact widthCheck_poly.ite ((const false).prod (AutarkyProfile.dedup_poly R)) ((const true).prod id')

theorem step_poly : ComputableInPolyTime step S S := by
  have project :
      ComputableInPolyTime (fun p : CNF Nat × Nat => (false,(BoundedPivot.output p).dedup)) (encPair C N) S :=
    (const false).prod ((AutarkyProfile.dedup_poly R).comp BoundedPivot.output_poly)
  have active := optionElimWithInput
    (body := fun (f : CNF Nat) v => (false,(BoundedPivot.output (f,v)).dedup))
    BoundedPivot.pick_poly ((const true).prod id') project
  have finish := active.comp (learned_poly.comp (snd B C))
  apply ((fst B C).ite id' finish).of_enc_eq
  intro s
  cases hs : s.1 <;> cases h : BoundedPivot.pick (learned s.2) <;> simp [step,hs,h]

def rowCapacity (n : Nat) : Nat := 1+2*n+(2*n)^2+(2*n)^3

theorem rows_bounded {f g : CNF Nat} (width : RowBound g 3) (unique : g.Nodup)
    (source : g.vars ⊆ f.vars) : g.length ≤ rowCapacity f.distinctVars.length := by
  have covers : g ⊆ (PinSummary.ExteriorScope.GuardResolutionChains.prepare f).2 := by
    intro r hr
    apply ConsequenceClosure.mem_shortWords.mpr
    refine ⟨width r hr,?_⟩
    intro l used
    apply ConsequenceClosure.signedNames_mem.mpr
    exact CNF.mem_distinctVars.mpr (source (CNF.mem_vars.mpr ⟨r,hr,l.2,used⟩))
  exact (unique.length_le_of_subset covers).trans_eq (PinSummary.ExteriorScope.GuardResolutionChains.candidate_count f)

private theorem capacity_mono {n m : Nat} (le : n ≤ m) : rowCapacity n ≤ rowCapacity m := by
  unfold rowCapacity
  gcongr

private theorem names_bounded (f : CNF Nat) : f.distinctVars.length ≤ (C f).length := by
  rw [CNF.length_distinctVars,CNF.numVars]
  exact (List.toFinset_card_le f.vars).trans (SAT.length_vars_le f)

private theorem literal_bounded {f : CNF Nat} {l : Literal Nat} (source : l.1 ∈ f.vars) :
    (L l).length ≤ (C f).length := by
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp source
  have original := (length_le_encList_of_mem L used).trans (length_le_encList_of_mem R hr)
  have same : (L l).length = (L (l.1,b)).length := by
    rcases l with ⟨v,c⟩
    change (encPair encNat encBool (v,c)).length = (encPair encNat encBool (v,b)).length
    simp only [length_encPair,encBool_apply,List.length_singleton]
  exact same.trans_le original

def stageSize (f : CNF Nat) : Nat :=
  let n := (C f).length
  rowCapacity n * (12*n+7) + 3

theorem stageSize_poly : PolyBounded (fun f => (C f).length) stageSize := by
  let twice : PolyBounded (fun f => (C f).length) (fun f => 2*(C f).length) :=
    (PolyBounded.const 2).mul PolyBounded.self
  have rows : PolyBounded (fun f => (C f).length) (fun f => rowCapacity (C f).length) := by
    simpa only [rowCapacity,pow_succ,pow_zero,one_mul] using
      (((PolyBounded.const 1).add twice).add (twice.mul twice)).add ((twice.mul twice).mul twice)
  exact (rows.mul (((PolyBounded.const 12).mul PolyBounded.self).add (.const 7))).add (.const 3)

theorem stageSize_bound (f : CNF Nat) {s : Stage} (bound : StateBound f s) :
    (S s).length ≤ stageSize f := by
  let n := (C f).length
  have total : (S s).length = (C s.2).length + 3 := by
    rcases s with ⟨flag,g⟩
    rw [length_encPair]
    simp only [encBool_apply,List.length_singleton]
    omega
  have upper : (C s.2).length ≤ rowCapacity n * (12*n+7) := by
    rcases bound with ⟨width,unique,source⟩ | rfl
    · have row (r : Clause Nat) (hr : r ∈ s.2) : (R r).length ≤ 6*n+3 := by
        have lit (l : Literal Nat) (used : l ∈ r) : (L l).length ≤ n :=
          literal_bounded (source (CNF.mem_vars.mpr ⟨r,hr,l.2,used⟩))
        have nrows := width r hr
        exact (length_encList_le L r lit).trans
          ((Nat.mul_le_mul_right (2*n+1) nrows).trans_eq (by omega))
      have size := length_encList_le R s.2 row
      have count := (rows_bounded width unique source).trans (capacity_mono (names_bounded f))
      exact size.trans ((Nat.mul_le_mul_right _ count).trans_eq (by rw [show 2*(6*n+3)+1=12*n+7 by omega]))
    · change n ≤ rowCapacity n * (12*n+7)
      have positive : 1 ≤ rowCapacity n := by unfold rowCapacity; omega
      exact (show n ≤ 12*n+7 by omega).trans
        (by simpa using Nat.mul_le_mul_right (12*n+7) positive)
  rw [total]
  exact Nat.add_le_add_right upper _

theorem prepareState_poly : ComputableInPolyTime prepareState C S := by
  have count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have rounds := unary_add' count (const 1)
  exact (iterate_spec rounds start_poly step_poly (fun f (_ : Nat) s => StateBound f s)
    start_bound (fun _ _ _ _ good => step_bound good) stageSize_poly
    (fun f _ _ _ good => stageSize_bound f good)).1

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  (snd B C).comp prepareState_poly

def run (k : Nat) (f : CNF Nat) : Option Bool :=
  PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.solve
    k (prepare f)

theorem run_exact (k : Nat) : Sound (run k) := by
  intro f b got
  exact (solve_exact k got).trans (prepare_sat f)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) C (encOption B) :=
  (solve_poly k).comp prepare_poly

theorem run_refutation (k : Nat) : RefutesAt (run k) (3+k) := by
  intro f width got
  exact transfer_rows le_rfl (solve_refutation k (prepare_width width) got)
    (prepare_rows (Nat.le_add_right 3 k) width)

end CanonicalResidual.ComponentCutLocalClosure
