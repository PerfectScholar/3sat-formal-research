import ResidualUnitBankAdaptiveSharedGateTripartiteFixed
import ResidualUnitBankAdaptiveSharedGateNative
import ResidualScopeGuardStarLinearNative

/-! The remaining fixed class for the shared-gate bridge is NP-complete. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 1800000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool

private theorem home_poly : ComputableInPolyTime home N N := binary_mul' (const 32) id'

private theorem gadget_poly : ComputableInPolyTime gadget N C := by
  let ctx := encPair N R
  let k := snd ctx L
  let v := (fst ctx L).fst'
  have named : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat => address p.1.1 p.2.1)
      (encPair ctx L) N := binary_add' (home_poly.comp v) k.fst'
  have rowCode := mapWithInput (f := fun (p : Nat × Clause Nat) l => (address p.1 l.1,l.2))
    (snd N R) (named.prod k.snd')
  exact mapWithInput (f := fun v r => Clause.relabel (address v) r) (const (encIn := N) (encOut := C) table) rowCode

theorem pad_poly : ComputableInPolyTime pad C C := by
  have litCode : ComputableInPolyTime (fun l : Literal Nat => (home l.1,l.2)) L L :=
    (home_poly.comp (fst N B)).prod (snd N B)
  have body := map (map litCode)
  have attached := flatMapWithInput (f := fun (_ : CNF Nat) v => gadget v)
    (CNF.computableInPolyTime_distinctVars N) (gadget_poly.comp (snd C N))
  exact listAppend' body attached

theorem padded_units_fixed {f : CNF Nat} (linear : HornPair.LinearThree f) : (pad f).unitPropagate = pad f := by
  have none : (pad f).findUnit? = none := (CNF.findUnit?_eq_none_iff).mpr fun r hr len => by
    have three := ((pad_linear linear).1 r hr).1
    omega
  have aux (k : Nat) : CNF.unitPropagateWithTrailAux k (pad f) = ([],pad f) := by
    cases k with
    | zero => rfl
    | succ k => simp [CNF.unitPropagateWithTrailAux,none]
  simp [CNF.unitPropagate,CNF.unitPropagateWithTrail,aux]

theorem normalized_pad_fixed {f : CNF Nat} (linear : HornPair.LinearThree f) :
    prepare (pad f).unitPropagate = pad f := by
  rw [padded_units_fixed linear]
  exact Function.iterate_fixed (step_fixed linear) _

def Fixed (f : CNF Nat) : Prop := (∀ r ∈ f,r.length ≤ 3) ∧ step f = f

def fixedSAT : Set (CNF Nat) := {f | Fixed f ∧ f.Satisfiable}

theorem fixed_core (f : CNF Nat) : Fixed f ↔
    (∀ r ∈ f,r.length ≤ 3) ∧ ScopeWindow.NoWindow f ∧ SymbolicBlock.NoShortBlock f ∧ NoPackedBlock f := by
  refine ⟨fun ⟨width,steady⟩ => ⟨width,(step_fixed_iff width).mp steady⟩,?_⟩
  rintro ⟨width,conditions⟩
  exact ⟨width,(step_fixed_iff width).mpr conditions⟩

def fixedCheck (f : CNF Nat) : Bool := NAE.SharedSelectors.widthCheck f && (step f == f)

theorem fixed_check_exact (f : CNF Nat) : fixedCheck f = true ↔ Fixed f := by
  simp [fixedCheck,Fixed,ScopeProjection.width_iff]

theorem fixed_check_poly : ComputableInPolyTime fixedCheck C B :=
  bool_and' ScopeProjection.width_poly (beq step_poly id')

def reduce (f : CNF Nat) : CNF Nat := pad (LinearEncoding.reduce f)

theorem reduce_poly : ComputableInPolyTime reduce C C := pad_poly.comp LinearEncoding.reduce_poly

theorem reduce_fixed (f : CNF Nat) : Fixed (reduce f) :=
  ⟨padded_width (LinearEncoding.reduce_linear f).1,step_fixed (LinearEncoding.reduce_linear f).1⟩

theorem reduce_exact (f : CNF Nat) : (reduce f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (pad_sat (LinearEncoding.reduce f)).trans (LinearEncoding.reduce_preserves f)

theorem reduce_normalized (f : CNF Nat) : prepare (reduce f).unitPropagate = reduce f :=
  normalized_pad_fixed (LinearEncoding.reduce_linear f).1

theorem fixed_hard : NPHard C fixedSAT := by
  refine EUThreeSAT_npHard.trans ⟨reduce,reduce_poly,?_⟩
  intro f
  change f ∈ EUThreeSAT ↔ Fixed (reduce f) ∧ (reduce f).Satisfiable
  exact ((and_iff_right (reduce_fixed f)).trans (reduce_exact f)).symm

theorem fixed_complete : NPComplete C fixedSAT := by
  have back : PolyTimeReducible C C fixedSAT ThreeSAT := by
    refine ⟨fun f => if fixedCheck f then f else ([[]] : CNF Nat),
      fixed_check_poly.ite id' (const [[]]),?_⟩
    intro f
    change (Fixed f ∧ f.Satisfiable) ↔ (if fixedCheck f then f else [[]]) ∈ ThreeSAT
    cases check : fixedCheck f with
    | true =>
      have ready := (fixed_check_exact f).mp check
      change (Fixed f ∧ f.Satisfiable) ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
      exact ⟨fun h => ⟨ready.1,h.2⟩,fun h => ⟨ready,h.2⟩⟩
    | false =>
      have no : ¬ Fixed f := fun h => Bool.false_ne_true (check.symm.trans ((fixed_check_exact f).mpr h))
      simp [no,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,fixed_hard⟩

theorem fixed_in_P_iff : fixedSAT ∈ P C ↔ P C = NP C := by
  constructor
  · exact fun solved => fixed_complete.P_eq_NP_of_mem_P solved C
  · intro equal
    rw [equal]
    exact fixed_complete.1

theorem P_eq_NP_of_padded_solver (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, HornPair.LinearThree f → f ≠ [] → (ask (pad f) = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have solved : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨ask ∘ reduce,native.comp reduce_poly,fun f => ?_⟩
    have shape := LinearEncoding.reduce_linear f
    exact ((correct _ shape.1 shape.2).trans (LinearEncoding.reduce_preserves f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P solved enc

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite
