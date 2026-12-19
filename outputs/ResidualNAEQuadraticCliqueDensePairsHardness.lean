import ResidualNAEQuadraticCliqueDensePairsTriangles
import ResidualNAEQuadraticCliqueDensePairsNative
import ResidualNAEQuadraticCliqueParityQuotientNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)
open Recover

set_option maxHeartbeats 6500000
attribute [local irreducible] ComputableInPolyTime

private abbrev E := encEnergy
private abbrev B := encBool

def directCheck (e : Energy) : Bool :=
  (Budget.normalize e == e) && (Cubic.next e).isNone && (ParityQuotient.reduce e).isNone &&
    !Gauge.switchable true e.2 && !Gauge.switchable false e.2

def DirectFeasible : Set Energy := {e | directCheck e = true ∧ Feasible e}

theorem pad_passes (e : Energy) : directCheck (pad e) = true := by
  have canon : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _
  have norm : Budget.normalize (pad e) = pad e := Fixed.normalize_id canon
  have noSwitch (b : Bool) : Gauge.switchable b (pad e).2 = false := by
    have h := outside_unswitchable e [] (by decide) b
    simpa [PortPartition.outside] using h
  simp [directCheck,norm,cubic_refuses,parity_refuses,noSwitch]

theorem direct_check_poly : ComputableInPolyTime directCheck E B := by
  let rows := snd encIntBin (encList encCoupling)
  let canon := beq Recover.normalize_poly (id' (encIn := E))
  let noCubic := bool_not.comp Cubic.next_poly.optionIsSome
  let noParity := bool_not.comp ParityQuotient.reduce_poly.optionIsSome
  let gauge := fun b => bool_not.comp (Gauge.switchable_poly.comp ((const b).prod rows))
  have test := bool_and' (bool_and' (bool_and' (bool_and' canon noCubic) noParity) (gauge true)) (gauge false)
  have none {α : Type} (o : Option α) : (!o.isSome) = o.isNone := by cases o <;> rfl
  exact test.of_enc_eq (fun e => by
    simp only [directCheck,Function.comp_apply,none])

theorem direct_reduction : PolyTimeReducible encCNF E NAEEUThreeSAT DirectFeasible := by
  let middle := (snd encUnary E).comp Residual.source_poly
  refine ⟨fun f => pad (Residual.source f).2,pad_poly.comp middle,fun f => ?_⟩
  change f ∈ NAEEUThreeSAT ↔ directCheck (pad (Residual.source f).2) = true ∧ Feasible (pad (Residual.source f).2)
  rw [pad_passes,pad_exact,Residual.source_exact]
  simp

theorem direct_npComplete : NPComplete E DirectFeasible := by
  let send : Energy → Residual.Query := fun e => if directCheck e then (0,e) else (0,(-1,[]))
  have time : ComputableInPolyTime send E Residual.encQuery :=
    direct_check_poly.ite ((const (0 : Nat) (encOut := encUnary)).prod id') (const (0,(-1,[])))
  have back : PolyTimeReducible E Residual.encQuery DirectFeasible {q | Feasible q.2} := by
    refine ⟨send,time,fun e => ?_⟩
    by_cases h : directCheck e = true
    · simp [DirectFeasible,send,h]
    · have no : ¬ Feasible (-1,[]) := by
        rintro ⟨a,absurd⟩
        norm_num [energyCost] at absurd
      simp [DirectFeasible,send,h,no]
  exact ⟨back.mem_NP Residual.feasible_mem_NP,NAEEUThreeSAT_npHard.trans direct_reduction⟩

theorem direct_mem_P_iff : DirectFeasible ∈ P E ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc := by
  constructor
  · intro h α enc
    exact direct_npComplete.P_eq_NP_of_mem_P h enc
  · intro equal
    rw [equal E]
    exact direct_npComplete.1

#print axioms pad_passes
#print axioms direct_check_poly
#print axioms direct_reduction
#print axioms direct_npComplete
#print axioms direct_mem_P_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
