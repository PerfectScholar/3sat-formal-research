import ResidualCyclicWindowRelativeBinarySharedMaskSolve

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.Control

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open SeparatorRank (candidates)
open FrameClosure (Small)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

def frame : CNF Nat := [[(0,false),(1,true)],[(0,true),(1,false)],[(2,true),(3,true)]]

def cancel : State := ([⟨[0,1,2],false⟩],frame)
def sensitive : State := ([⟨[0],true⟩],frame)

#eval [cancel,sensitive].map fun s =>
  let o := GuardImplicationTable.build s.2
  let l := fixed o s.2 [(0,false)]
  let r := fixed o s.2 [(0,true)]
  let t := shape s.2 (mask l) (candidates s)
  let x := repairRows t (reducedRows s l)
  let y := repairRows t (reducedRows s r)
  (mask l,mask r,decide (x = y),finishPair 0 t.2 x x,finishPair 0 t.2 x y,tryPivot 0 s o 0)

#eval let s : State := ([],[[(0,false),(1,true)]])
  let o := GuardImplicationTable.build s.2
  (mask (fixed o s.2 [(0,false)]), mask (fixed o s.2 [(0,true)]),tryPivot 0 s o 0)

/-- An independent auxiliary target is forced precisely when its source guard is true. -/
def arms (n : Nat) : CNF Nat :=
  (List.finRange n).map fun i => [(i.val,false),(n+i.val,true)]

def assignmentPins {n : Nat} (bits : Fin n → Bool) : Clause Nat :=
  (List.finRange n).map fun i => (i.val,bits i)

private theorem arms_small (n : Nat) : Small (arms n) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact Nat.le_refl 2

private def witness {n : Nat} (bits : Fin n → Bool) (extra : Bool) (v : Nat) : Bool :=
  if h : v < n then bits ⟨v,h⟩
  else if h : v - n < n then bits ⟨v-n,h⟩ || extra
  else false

private theorem first_read {n : Nat} (bits : Fin n → Bool) (extra : Bool) (i : Fin n) :
    witness bits extra i.val = bits i := by
  simp [witness,i.isLt]

private theorem second_read {n : Nat} (bits : Fin n → Bool) (extra : Bool) (i : Fin n) :
    witness bits extra (n+i.val) = (bits i || extra) := by
  have high : ¬ n+i.val < n := by omega
  have sub : n+i.val-n = i.val := by omega
  simp [witness,high,sub,i.isLt]

private theorem witness_models {n : Nat} (bits : Fin n → Bool) (extra : Bool) :
    Models (arms n) (assignmentPins bits) (witness bits extra) := by
  refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    cases hb : bits i
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(i.val,false),by simp,(first_read bits extra i).trans hb⟩
    · exact (Clause.eval_eq_true_iff ..).mpr
        ⟨(n+i.val,true),by simp,by simp [second_read,hb]⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact first_read bits extra i

def armMask {n : Nat} (bits : Fin n → Bool) : List Nat :=
  mask (fixed (GuardImplicationTable.build (arms n)) (arms n) (assignmentPins bits))

theorem armMask_read {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    n+i.val ∈ armMask bits ↔ bits i = true := by
  let qs := fixed (GuardImplicationTable.build (arms n)) (arms n) (assignmentPins bits)
  let l : Literal Nat := (n+i.val,true)
  have small := arms_small n
  have live : ∃ a,Models (arms n) (assignmentPins bits) a := ⟨witness bits false,witness_models bits false⟩
  have memPin : (i.val,bits i) ∈ assignmentPins bits := List.mem_map_of_mem (by simp)
  have clauseIn : [(i.val,false),l] ∈ arms n := List.mem_map_of_mem (by simp)
  have needed : l.1 ∈ names (arms n) (assignmentPins bits) :=
    List.mem_dedup.mpr (List.mem_append_left _
      (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,clauseIn,l.2,by simp⟩)))
  change l.1 ∈ mask qs ↔ _
  constructor
  · intro hit
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp hit
    have force := ((fixed_exact small live k).mp hk).2
    have h₀ := force (witness bits false) (witness_models bits false)
    have h₁ := force (witness bits true) (witness_models bits true)
    rw [eq,show l.1 = n+i.val from rfl,second_read] at h₀ h₁
    simpa using h₀.trans h₁.symm
  · intro on
    apply List.mem_map_of_mem
    apply (fixed_exact small live l).mpr
    refine ⟨needed,?_⟩
    intro a h
    have read := h.2 (i.val,bits i) memPin
    have yes := (CNF.eval_eq_true_iff ..).mp h.1 _ clauseIn
    obtain ⟨k,hk,known⟩ := (Clause.eval_eq_true_iff ..).mp yes
    rcases List.mem_pair.mp hk with rfl | rfl
    · exact (Bool.false_ne_true (known.symm.trans (read.trans on))).elim
    · exact known

theorem armMask_injective (n : Nat) : Function.Injective (@armMask n) := by
  intro a b eq
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [← armMask_read a i,← armMask_read b i,eq]

theorem armMask_card (n : Nat) : Nat.card (Set.range (@armMask n)) = 2^n := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (armMask_injective n))]
  simp [Nat.card_eq_fintype_card]

#print axioms armMask_read
#print axioms armMask_injective
#print axioms armMask_card

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.Control
