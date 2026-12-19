import ResidualBinaryBatchChoices
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! Compile bounded branch-pool expansion on binary CNFs and a unary allocation limit. -/
namespace CanonicalResidual.BatchBinary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

abbrev encLit := encPair encNat encBool
abbrev encRow := encList encLit
abbrev encPool : Pool ↪ List Bool := encList encCNF
abbrev encBudget : (Nat × CNF Nat) ↪ List Bool := encPair encUnary encCNF

private abbrev encOpt := encOption encPool

private theorem expand_poly : ComputableInPolyTime (fun p : Pool × Clause Nat => expand p.1 p.2)
    (encPair encPool encRow) encPool := by
  let outer := encPair encPool encRow
  let inner := encPair outer encCNF
  have insert : ComputableInPolyTime (fun p : ((Pool × Clause Nat) × CNF Nat) × Literal Nat => [p.2] :: p.1.2)
      (encPair inner encLit) (encList encRow) := by
    fun_prop
  have map_ : ComputableInPolyTime (fun p : (Pool × Clause Nat) × CNF Nat => p.1.2.map (fun l => [l] :: p.2))
      inner encPool :=
    mapWithInput ((snd encPool encRow).comp (fst outer encCNF)) insert
  exact flatMapWithInput (fst encPool encRow) map_

private theorem bounded_step_poly :
    ComputableInPolyTime (fun p : (Nat × Option Pool) × Clause Nat => expandBounded p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encOpt) encRow) encOpt := by
  let input := encPair (encPair encUnary encOpt) encRow
  let filled := encPair encUnary (encPair encPool encRow)
  have test : ComputableInPolyTime (fun p : Nat × Pool × Clause Nat =>
      decide (p.2.1.length*p.2.2.length ≤ p.1)) filled encBool := by
    fun_prop
  have body : ComputableInPolyTime (fun p : ((Nat × Option Pool) × Clause Nat) × Pool =>
      if p.2.length*p.1.2.length ≤ p.1.1.1 then some (expand p.2 p.1.2) else none)
      (encPair input encPool) encOpt := by
    have pack : ComputableInPolyTime (fun p : ((Nat × Option Pool) × Clause Nat) × Pool =>
        (p.1.1.1,p.2,p.1.2)) (encPair input encPool) filled := by
      fun_prop
    simpa only [Function.comp_def,decide_eq_true_eq] using
      ((test.ite ((optionSome encPool).comp (expand_poly.comp (snd encUnary _))) (const none)).comp pack)
  have prior : ComputableInPolyTime (fun p : (Nat × Option Pool) × Clause Nat => p.1.2) input encOpt := by
    fun_prop
  apply (optionElimWithInput (body := fun p pool =>
      if pool.length*p.2.length ≤ p.1.1 then some (expand pool p.2) else none)
    prior (const none) body).of_enc_eq
  intro p
  cases p.1.2 <;> simp [expandBounded]

private theorem clauseBits (l : Literal Nat) (r : Clause Nat) (seen : l ∈ r) :
    (encRow [l]).length ≤ (encRow r).length := by
  induction r with
  | nil => simp at seen
  | cons head tail ih =>
    simp only [length_encList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ih ⊢
    rcases List.mem_cons.mp seen with rfl | later
    · omega
    · have part := ih later
      omega

private theorem consBits (r : Clause Nat) (f : CNF Nat) :
    (encCNF (r :: f)).length = 2*(encRow r).length+1+(encCNF f).length := by
  change (encList encRow (r :: f)).length = _ + (encList encRow f).length
  simp only [length_encList,List.map_cons,List.sum_cons]

private theorem appendBits (f g : CNF Nat) :
    (encCNF (f ++ g)).length = (encCNF f).length + (encCNF g).length := by
  change (encList encRow (f ++ g)).length = (encList encRow f).length + (encList encRow g).length
  rw [encList_append,List.length_append]

private theorem emptyBits : (encCNF ([] : CNF Nat)).length = 0 := rfl

private def bounded (input : Nat × CNF Nat) (consumed : CNF Nat) (state : Option Pool) : Prop :=
  ∀ pool, state = some pool →
    pool.length ≤ input.1 ∧ ∀ branch ∈ pool, (encCNF branch).length ≤ (encCNF consumed).length

private theorem bounded_step (input : Nat × CNF Nat) (consumed : CNF Nat) (state : Option Pool)
    (row : Clause Nat) (h : bounded input consumed state) :
    bounded input (consumed ++ [row]) (expandBounded input.1 state row) := by
  intro after accepted
  cases state with
  | none => simp [expandBounded] at accepted
  | some pool =>
    by_cases ok : pool.length*row.length ≤ input.1
    · have eq : expand pool row = after := by simpa [expandBounded,ok] using accepted
      subst after
      refine ⟨(expand_length _ _).le.trans ok,fun branch used => ?_⟩
      obtain ⟨before,known,picked⟩ := List.mem_flatMap.mp used
      obtain ⟨l,inside,rfl⟩ := List.mem_map.mp picked
      have available := (h pool rfl).2 before known
      have small := clauseBits l row inside
      rw [consBits,appendBits,consBits,emptyBits]
      omega
    · simp [expandBounded,ok] at accepted

private theorem poolBits (pool : Pool) (n : Nat) (all : ∀ b ∈ pool, (encCNF b).length ≤ n) :
    (encPool pool).length ≤ pool.length*(2*n+1) := by
  induction pool with
  | nil => simp [encPool]
  | cons b rest ih =>
    have here := all b List.mem_cons_self
    have bound := ih fun c used => all c (List.mem_cons_of_mem _ used)
    change (encList encCNF (b :: rest)).length ≤ (b :: rest).length*(2*n+1)
    simp only [length_encList,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at bound ⊢
    omega

theorem enumerate_poly :
    ComputableInPolyTime (fun q : Nat × CNF Nat => enumerate q.1 q.2) encBudget encOpt := by
  let init (q : Nat × CNF Nat) : Option Pool := if 1 ≤ q.1 then some [[]] else none
  have test : ComputableInPolyTime (fun q : Nat × CNF Nat => decide (1 ≤ q.1)) encBudget encBool := by
    fun_prop
  have seed : ComputableInPolyTime init encBudget encOpt := by
    simpa only [init,decide_eq_true_eq] using (test.ite (const (some ([[]] : Pool)) (encOut := encOpt)) (const none))
  have rows : ComputableInPolyTime (fun q : Nat × CNF Nat => q.2) encBudget (encList encRow) :=
    snd encUnary encCNF
  let bitSize (q : Nat × CNF Nat) := (encBudget q).length
  have size : PolyBounded bitSize (fun q => bitSize q*(2*bitSize q+1)+1) :=
    (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1))).add (.const 1)
  exact (foldlWith_spec (step := expandBounded) (fst encUnary encCNF) rows
    seed bounded_step_poly bounded
    (fun q => by
      intro pool found
      by_cases ok : 1 ≤ q.1
      · have eq : ([[]] : Pool) = pool := by simpa [init,ok] using found
        subst pool
        exact ⟨ok,by simp⟩
      · simp [init,ok] at found)
    (fun q consumed state row _ h => bounded_step q consumed state row h) size
    (fun q consumed state pref good => by
      have right := length_le_encPair_right encUnary encCNF q
      have left := length_le_encPair_left encUnary encCNF q
      have limitSize : q.1 ≤ bitSize q := by simpa [bitSize,encUnary_apply] using left
      obtain ⟨rest,eq⟩ := pref
      have prefixSize : (encCNF consumed).length ≤ bitSize q := by
        have same : consumed ++ rest = q.2 := eq
        rw [← same,appendBits] at right
        exact (Nat.le_add_right _ _).trans right
      cases state with
      | none =>
        simp [encOpt,encOption_none]
      | some pool =>
        obtain ⟨fits,all⟩ := good pool rfl
        have bits := poolBits pool (bitSize q) (fun b hb => (all b hb).trans prefixSize)
        have total := bits.trans (Nat.mul_le_mul_right _ (fits.trans limitSize))
        simp only [encOpt,encOption_some,List.length_cons]
        omega)).1

end CanonicalResidual.BatchBinary

#print axioms CanonicalResidual.BatchBinary.enumerate_poly
