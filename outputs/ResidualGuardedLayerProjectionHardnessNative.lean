import ResidualGuardedLayerProjectionHardness
import ResidualProjectionWidthNative

namespace CanonicalResidual.GuardedLayerCut.ProjectionHardness

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 400000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev B := encBool

abbrev encInput : Input ↪ List Bool := encPair C K

private theorem exterior_poly : ComputableInPolyTime exterior N N :=
  binary_mul' (const 2) id'

private theorem shift_poly : ComputableInPolyTime shift N N := binary_add' id' (const 3)

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem dual_poly : ComputableInPolyTime dual C C := map (map negate_poly)

theorem plan_poly : ComputableInPolyTime plan C C :=
  dual_poly.comp (listAppend'
    ((CNF.computableInPolyTime_relabel shift_poly).comp computableInPolyTime_toThreeSAT)
    (const flagsOff))

theorem ports_poly : ComputableInPolyTime ports C K :=
  (map exterior_poly).comp (CNF.computableInPolyTime_distinctVars N)

theorem query_poly : ComputableInPolyTime query C encInput := frame_poly.prod ports_poly

theorem reduce_poly : ComputableInPolyTime reduce C encInput := query_poly.comp plan_poly

def Domain (q : Input) : Prop := Layered q ∧ q.1.Satisfiable

theorem reduce_in_domain (f : CNF Nat) : Domain (reduce f) :=
  ⟨reduce_layered f,reduce_always_sat f⟩

def TotalLanguage : Set Input := {q | Domain q ∧ Total q}

def BinaryLanguage : Set Input := {q | Domain q ∧ BinaryProjection q}

theorem total_coNP_hard : coNPHard encInput TotalLanguage := by
  have reduction : PolyTimeReducible C encInput UNSAT TotalLanguage :=
    ⟨reduce,reduce_poly,fun f => mem_UNSAT.trans
      ((and_iff_right (reduce_in_domain f)).trans (total_exact f)).symm⟩
  exact CookLevin.UNSAT_coNPComplete.2.trans reduction

theorem binary_coNP_hard : coNPHard encInput BinaryLanguage := by
  have reduction : PolyTimeReducible C encInput UNSAT BinaryLanguage :=
    ⟨reduce,reduce_poly,fun f => mem_UNSAT.trans
      ((and_iff_right (reduce_in_domain f)).trans (binary_exact f)).symm⟩
  exact CookLevin.UNSAT_coNPComplete.2.trans reduction

private def withinThree (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem within_three_poly : ComputableInPolyTime withinThree C B := by
  unfold withinThree
  fun_prop

private theorem P_eq_NP_of_test (property : Input → Prop) (equiv : ∀ f,property (reduce f) ↔ ¬f.Satisfiable)
    (ask : Input → Bool) (cost : ComputableInPolyTime ask encInput B)
    (correct : ∀ q,Domain q → (ask q = true ↔ property q))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  refine PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider
    (fun f => withinThree f && !ask (reduce f))
    (bool_and' within_three_poly (bool_not.comp (cost.comp reduce_poly))) ?_ enc
  intro f
  have test := (correct _ (reduce_in_domain f)).trans (equiv f)
  have negated : (ask (reduce f) ≠ true) ↔ f.Satisfiable := (not_congr test).trans not_not
  rw [Bool.and_eq_true_iff,Bool.not_eq_true',Bool.eq_false_iff,negated]
  change (withinThree f = true ∧ f.Satisfiable) ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  simp [withinThree,List.all_eq_true]

theorem P_eq_NP_of_total_test (ask : Input → Bool) (cost : ComputableInPolyTime ask encInput B)
    (correct : ∀ q,Domain q → (ask q = true ↔ Total q))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_test Total total_exact ask cost correct enc

theorem P_eq_NP_of_binary_test (ask : Input → Bool) (cost : ComputableInPolyTime ask encInput B)
    (correct : ∀ q,Domain q → (ask q = true ↔ BinaryProjection q))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_test BinaryProjection binary_exact ask cost correct enc

theorem P_eq_NP_of_complete_binary_compiler
    (emit : Input → Option (CNF Nat)) (cost : ComputableInPolyTime emit encInput (encOption C))
    (sound : ∀ q,Domain q → ∀ h,emit q = some h → BinaryProjection q)
    (complete : ∀ q,Domain q → BinaryProjection q → ∃ h,emit q = some h)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  refine P_eq_NP_of_binary_test (fun q => (emit q).isSome) (optionIsSome cost) ?_ enc
  intro q shape
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨h,found⟩ => sound q shape h found,complete q shape⟩

end CanonicalResidual.GuardedLayerCut.ProjectionHardness
