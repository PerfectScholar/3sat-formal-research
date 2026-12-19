import ResidualJointBoundaryUnateFourJointClosure

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open IncidenceSaturated.Relative.Rounds (normalize normalize_poly)
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
  (earlyResidual early_residual_poly)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_poly)

set_option maxHeartbeats 1600000
set_option maxRecDepth 15500

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

theorem next_poly : ComputableInPolyTime next C (encOption C) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) (g : CNF Nat) => some g)
    IncidenceSaturated.Relative.reduce_poly prefer_poly ((optionSome C).comp (snd C C))
  apply run.of_enc_eq
  intro f
  cases h : IncidenceSaturated.Relative.reduce f <;> simp [next,h]

theorem step_poly : ComputableInPolyTime step C C := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) g => normalize g)
    next_poly (id' (encIn := C)) (normalize_poly.comp (snd C C))
  exact width_poly.ite run id'

private theorem input_var_bits {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) :
    (encNat v).length ≤ (C f).length := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  exact (length_le_encPair_left encNat B (v,b)).trans
    ((length_le_encList_of_mem L lit).trans (length_le_encList_of_mem R hr))

theorem run_name_bits (f : CNF Nat) (k : Nat) {v : Nat} (used : v ∈ (step^[k] f).vars) :
    (encNat v).length ≤ (C f).length+k := by
  let size := (C f).length
  have names (i : Nat) : ∀ w ∈ (step^[i] f).vars,w < 2^(size+i) := by
    induction i with
    | zero =>
      intro w seen
      have bits := input_var_bits seen
      rw [encNat_apply,Nat.size_eq_bits_len] at bits
      exact Nat.size_le.mp bits
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact step_name_bound ih
  rw [encNat_apply,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (names k v used)

private theorem inventory_le {m n : Nat} (bound : m ≤ n) :
    WidthThreeProjection.inventory m ≤ WidthThreeProjection.inventory n := by
  unfold WidthThreeProjection.inventory
  gcongr

def storageBound (n : Nat) : Nat := n + WidthThreeProjection.inventory (2*n) * (48*n+31)

theorem storage_poly : PolyBounded (fun f : CNF Nat => (C f).length)
    (fun f => storageBound (C f).length) := by
  let n : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => (C f).length) := .self
  let t := (PolyBounded.const 2).mul n
  let one : PolyBounded (fun f : CNF Nat => (C f).length) (fun _ => 1) := .const 1
  exact n.add ((one.add (t.mul (one.add (t.mul (one.add t))))).mul
    (((PolyBounded.const 48).mul n).add (.const 31)))

theorem run_storage (f : CNF Nat) (k : Nat) (within : k ≤ f.distinctVars.length) :
    (C (step^[k] f)).length ≤ storageBound (C f).length := by
  let n := (C f).length
  let g := step^[k] f
  let reserve := BinaryCoreSummary.literals g.distinctVars
  have base : f.distinctVars.length ≤ n := by
    rw [CNF.length_distinctVars,CNF.numVars]
    exact (List.toFinset_card_le f.vars).trans (SAT.length_vars_le f)
  obtain ⟨num,same | ⟨distinct,width⟩⟩ := run_shape f k
  · rw [same]
    exact Nat.le_add_right ..
  · have signed : reserve.length ≤ 2*n := by
      have len : reserve.length = 2*g.distinctVars.length := by
        simp [reserve,BinaryCoreSummary.literals,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
      exact len ▸ Nat.mul_le_mul_left 2 (num.trans base)
    have listed : g ⊆ ConsequenceClosure.shortWords reserve 3 := by
      intro r hr
      apply ConsequenceClosure.mem_shortWords.mpr
      refine ⟨width r hr,?_⟩
      intro l hl
      exact (BinaryCoreSummary.mem_literals _ _).mpr
        (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩))
    have count : g.length ≤ WidthThreeProjection.inventory (2*n) :=
      (distinct.length_le_of_subset listed).trans
        ((WidthThreeProjection.shortWords_count reserve).le.trans (inventory_le signed))
    have rowBits (r : Clause Nat) (hr : r ∈ g) : (R r).length ≤ 3*(8*n+5) := by
      have lit (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 4*n+2 := by
        have used : l.1 ∈ g.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
        have bits := (run_name_bits f k used).trans (Nat.add_le_add_left (within.trans base) n)
        change (encPair encNat B l).length ≤ _
        rw [length_encPair,encBool_apply,List.length_singleton]
        omega
      have bound := (length_encList_le L r lit).trans (Nat.mul_le_mul_right _ (width r hr))
      simpa only [show 2*(4*n+2)+1 = 8*n+5 by omega] using bound
    have storage := length_encList_le R g rowBits
    rw [show 2*(3*(8*n+5))+1 = 48*n+31 by omega] at storage
    exact (storage.trans (Nat.mul_le_mul_right _ count)).trans (Nat.le_add_left ..)

theorem close_poly : ComputableInPolyTime close C C := by
  have fuel : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.length) C encUnary :=
    (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  exact iterate fuel id' step_poly storage_poly (fun f k h => run_storage f k (by omega))

attribute [local irreducible] close earlyResidual in
theorem source_close_poly : ComputableInPolyTime sourceClose C C := by
  unfold sourceClose
  exact ComputableInPolyTime.comp (f := close) (g := earlyResidual) close_poly early_residual_poly

def attemptFinish (f : CNF Nat) : Option Bool := WidthThreeProjection.finish (sourceClose f)

theorem attempt_finish_exact {f : CNF Nat} {b : Bool} (hit : attemptFinish f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (WidthThreeProjection.finish_exact hit).trans (source_close_sat f)

attribute [local irreducible] sourceClose WidthThreeProjection.finish in
theorem attempt_finish_poly : ComputableInPolyTime attemptFinish C (encOption B) := by
  unfold attemptFinish
  exact ComputableInPolyTime.comp (f := WidthThreeProjection.finish) (g := sourceClose)
    WidthThreeProjection.finish_poly source_close_poly

attribute [local irreducible] sourceClose in
theorem P_eq_NP_of_joint_fixed_core (solve : CNF Nat → Bool)
    (native : ComputableInPolyTime solve C B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) →
      IncidenceSaturated.Relative.reduce f = none → (∀ ps,¬ Admissible f ps) →
      (solve f = true ↔ f.Satisfiable)) {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => solve (sourceClose f))
    (native.comp source_close_poly) _ enc
  intro f
  exact (correct _ (source_close_width f) (source_close_fixed f).1 (source_close_fixed f).2).trans
    (source_close_sat f)

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure
