import ResidualContextualBinaryPaddingBarrier

namespace CanonicalResidual.ContextualBinaryPivot.Padding

open Cslib.Logic.PL Cslib.Complexity DistinctSupports Turing.MultiTapeTM ComputableInPolyTime

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

private theorem center_poly : ComputableInPolyTime center encNat encNat := by
  change ComputableInPolyTime (fun v : Nat => 7*v) encNat encNat
  exact binary_mul' (const 7) id'

theorem block_poly : ComputableInPolyTime block encNat encCNF := by
  let enc := encPair encNat encRow
  let ctx := fst enc encLit
  let l := snd enc encLit
  have name := binary_add' (binary_mul' (const 7) ctx.fst') l.fst'
  have row : ComputableInPolyTime (fun p : Nat × Clause Nat => p.2.relabel (fun i => 7*p.1+i))
      enc encRow := mapWithInput (snd encNat encRow) (name.prod l.snd')
  have compiled : ComputableInPolyTime
      (fun v : Nat => (template.relabel Fin.val).map (Clause.relabel (fun i => 7*v+i))) encNat encCNF :=
    mapWithInput (const (template.relabel Fin.val)) row
  apply compiled.of_enc_eq
  intro v
  simp [block,CNF.relabel,Clause.relabel,List.map_map,Function.comp_def,address]

theorem attach_poly : ComputableInPolyTime attach encCNF encCNF :=
  listAppend' (CNF.computableInPolyTime_relabel center_poly)
    (flatMapWithInput (CNF.computableInPolyTime_distinctVars encNat) (block_poly.comp (snd encCNF encNat)))

theorem attach_linear_clauses {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) :
    (attach f).length ≤ 22 * f.length := by
  rw [attach_length]
  have vars := CNF.length_vars_le_mul_length wide
  have distinct : f.distinctVars.length ≤ f.vars.length := by
    rw [CNF.length_distinctVars]
    exact List.toFinset_card_le _
  omega

def reduce (f : CNF Nat) : CNF Nat := attach (SupportBlindReduction.reduceThreeSAT f)

theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  attach_poly.comp SupportBlindReduction.reduceThreeSAT_poly

private theorem underlying_nonempty (f : CNF Nat) : SupportBlindReduction.reduceThreeSAT f ≠ [] := by
  have g (f : CNF Nat) : SupportBlindReduction.native f ≠ [] := by
    simp [SupportBlindReduction.native, show (DistinctSupportPins.pins.relabel Fin.val) ≠ [] by decide]
  unfold SupportBlindReduction.reduceThreeSAT
  split <;> apply g

theorem reduce_nonempty (f : CNF Nat) : reduce f ≠ [] := by
  intro empty
  have size := congrArg List.length empty
  rw [reduce,attach_length] at size
  have nonzero := List.length_pos_iff.mpr (underlying_nonempty f)
  simp only [List.length_nil] at size
  omega

theorem reduce_distinct (f : CNF Nat) : DistinctThree (reduce f) :=
  attach_distinct (SupportBlindReduction.reduceThreeSAT_shape f)

theorem reduce_fixed (f : CNF Nat) : pick (reduce f) = none :=
  fixed_pick (SupportBlindReduction.reduceThreeSAT_shape f) (reduction_spare f)

def HardResidual (f : CNF Nat) : Prop := DistinctThree f ∧ f ≠ [] ∧ pick f = none

theorem reduce_image (f : CNF Nat) : HardResidual (reduce f) :=
  ⟨reduce_distinct f,reduce_nonempty f,reduce_fixed f⟩

theorem residual_unknown {f : CNF Nat} (hard : HardResidual f) :
    attempt f = none ∧ GuardSupport.SourceProjection.attempt f = none := by
  refine ⟨?_, GuardSupport.SourceProjection.distinct_attempt_unknown hard.1 hard.2.1⟩
  have closeEq : close f = f := by
    have one : step f = f := by simp [step,hard.2.2]
    rw [close,Function.iterate_fixed one]
  have wide : f.all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true ((hard.1.1 r hr).1.le))
  have narrow : f.all (fun r => decide (r.length ≤ 2)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨r,seen⟩ := List.exists_mem_of_ne_nil f hard.2.1
    have small := of_decide_eq_true (List.all_eq_true.mp yes r seen)
    have large := (hard.1.1 r seen).1
    omega
  rw [attempt,ite_eq_left wide,closeEq]
  change (if f.all (fun r => decide (r.length ≤ 2)) then _ else none) = none
  simp [narrow]

theorem reduce_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ (reduce f).Satisfiable := by
  have prior : f ∈ ThreeSAT ↔ (SupportBlindReduction.reduceThreeSAT f).Satisfiable :=
    (SupportBlindReduction.reduceThreeSAT_correct f).trans (and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f))
  exact prior.trans (attach_sat _).symm

def FixedSAT : Set (CNF Nat) := {f | HardResidual f ∧ f.Satisfiable}

theorem fixedSAT_hard : NPHard encCNF FixedSAT := by
  apply ThreeSAT_npHard.trans ⟨reduce,reduce_poly,?_⟩
  intro f
  change f ∈ ThreeSAT ↔ HardResidual (reduce f) ∧ (reduce f).Satisfiable
  exact (reduce_exact f).trans (and_iff_right (reduce_image f)).symm

theorem P_eq_NP_of_residual_decider (solve : CNF Nat → Bool)
    (poly : ComputableInPolyTime solve encCNF encBool)
    (correct : ∀ f, HardResidual f → (solve f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solve ∘ reduce) (poly.comp reduce_poly)
    (fun f => (correct (reduce f) (reduce_image f)).trans (reduce_exact f).symm) enc

end CanonicalResidual.ContextualBinaryPivot.Padding

#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.reduce_poly
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.residual_unknown
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.fixedSAT_hard
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.P_eq_NP_of_residual_decider
