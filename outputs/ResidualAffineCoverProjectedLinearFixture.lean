import ResidualAffineCoverProjectedSourceNative
import ResidualAffineCoverTwoCutsIterationInference
import ResidualAffineCoverTwoCutsDecisionProduct

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.LinearWitness

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open Product (pack pack_mem)
open DistinctSupports (support)

set_option maxRecDepth 18200
set_option maxHeartbeats 3500000

def base (phase : Bool) (i : Fin 3) : Nat :=
  1 + 8 * ((if phase then 3 else 0) + i.val)

def switch (phase : Bool) (i : Fin 3) : Nat := base phase i

def triangles (phase : Bool) (i : Fin 3) (j : Bool) : CNF Nat :=
  let n := base phase i
  let t := n + 4 + 2*j.toNat
  let s := t + 1
  let w := n + 2 + j.toNat
  [[(t,true),(s,true),(0,!phase)],
   [(t,false),(n,true),(w,true)],
   [(s,false),(n+1,false),(w,true)]]

def low (phase : Bool) (i : Fin 3) : Clause Nat :=
  [(0,!phase),(base phase i,true),(base phase i+1,true)]

def conflict (phase : Bool) (i : Fin 3) : Clause Nat :=
  [(0,!phase),(base phase i+2,false),(base phase i+3,false)]

def joinRow (phase : Bool) (i : Fin 3) (sign : Bool) : Clause Nat :=
  let n := base phase i
  if sign then [(0,!phase),(n,true),(n+1,false),(n+3,true)]
  else [(n,true),(n+1,false),(0,!phase),(n+3,false)]

def clauseForBank (phase : Bool) : Clause Nat :=
  [(switch phase 0,false),(switch phase 1,false),(switch phase 2,false)]

def inputBank (phase : Bool) : CNF Nat :=
  (pack fun i => triangles phase i false ++ triangles phase i true ++ [low phase i,conflict phase i]) ++
    [clauseForBank phase]

def input : CNF Nat := inputBank false ++ inputBank true

private def retainedBank (phase : Bool) : CNF Nat :=
  (List.finRange 3).map (low phase) ++ [clauseForBank phase]

private def producedBank (phase : Bool) : CNF Nat :=
  pack fun i => [joinRow phase i true,joinRow phase i false]

def projected : CNF Nat := retainedBank false ++ retainedBank true ++ producedBank false ++ producedBank true

def root : Query := ([],(ordered projected).map deny)

def gate (phase : Bool) : Eqn := ⟨[0],phase⟩

def side (phase : Bool) (i : Fin 3) (value : Bool) : Eqn := ⟨[switch phase i],value⟩

def guide (phase : Bool) (i : Fin 3) : Equations := [gate phase,side phase i false]

def guideBank (phase : Bool) : Denials := (List.finRange 3).map (guide phase)

def coreFor (phase : Bool) (i : Fin 3) : CNF Nat :=
  [low phase i,joinRow phase i true,joinRow phase i false]

theorem input_linear : HornPair.LinearThree input := by
  unfold HornPair.LinearThree
  decide +kernel

theorem input_nodup : input.Nodup := by decide +kernel

theorem after_thirty : (reduce^[30] input) = projected := by
  decide +kernel

theorem preparation_recovers : prepare input = projected := by
  have idle : reduce projected = projected := by
    have done : pick projected = none := by decide +kernel
    simp [reduce,done]
  have mass : input.length = 20+30 := by decide +kernel
  rw [prepare,mass,Function.iterate_add_apply,after_thirty,Function.iterate_fixed idle]

theorem compilation_recovers : compile input = root := by
  unfold compile root
  rw [preparation_recovers]

theorem sizes :
    input.length = 50 ∧ input.distinctVars.length = 49 ∧
      projected.length = 20 ∧ projected.distinctVars.length = 19 := by
  decide +kernel

theorem member_in_root {r : Clause Nat} (used : r ∈ projected) : deny r ∈ root.2 := by
  have order : (ordered projected).Perm projected := List.perm_insertionSort ..
  exact List.mem_map_of_mem (order.mem_iff.mpr used)

theorem core_in_projected (phase : Bool) (i : Fin 3) : coreFor phase i ⊆ projected := by
  intro r used
  cases phase
  · simp only [coreFor,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with eq | eq | eq <;> subst r
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem (by simp)))))
    · exact List.mem_append_left _ (List.mem_append_right _ (pack_mem.mpr ⟨i,by simp⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (pack_mem.mpr ⟨i,by simp⟩))
  · simp only [coreFor,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with eq | eq | eq <;> subst r
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem (by simp)))))
    · exact List.mem_append_right _ (pack_mem.mpr ⟨i,by simp⟩)
    · exact List.mem_append_right _ (pack_mem.mpr ⟨i,by simp⟩)

theorem aggregate_member (phase : Bool) : deny (clauseForBank phase) ∈ root.2 := by
  apply member_in_root
  cases phase
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (by simp))))

theorem root_fixed : AffineCoverGrouped.Saturation.close root = root := by
  have idle : AffineCoverGrouped.Saturation.step root = root := by decide +kernel
  exact Function.iterate_fixed idle _

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.LinearWitness

