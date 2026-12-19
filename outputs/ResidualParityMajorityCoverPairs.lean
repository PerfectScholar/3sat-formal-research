import ResidualParityMajorityCover
import BinaryCoreBarrier

namespace CanonicalResidual.ParityMajorityCover

open Cslib.Logic.PL
open Cslib.BitString (bitEquiv)
open scoped BigOperators

set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

private def pairRows {ι : Type} (x y : ι) (b : Bool) : CNF ι :=
  [[(x,false),(y,!b)],[(x,true),(y,b)]]

private theorem pairRows_exact {ι : Type} (x y : ι) (b : Bool) (a : Word ι) :
    (pairRows x y b).eval a = true ↔ bitEquiv.symm (a x) + bitEquiv.symm (a y) = bitEquiv.symm b := by
  cases b <;> cases hx : a x <;> cases hy : a y <;>
    simp only [pairRows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy] <;> decide

private theorem pairRows_width {ι : Type} (x y : ι) (b : Bool) :
    ∀ r ∈ pairRows x y b, r.length ≤ 2 := by
  intro r hr
  have shape : r = [(x,false),(y,!b)] ∨ r = [(x,true),(y,b)] := by simpa [pairRows] using hr
  rcases shape with rfl | rfl <;> exact le_rfl

private theorem tally_pair {n : Nat} (a : Word (Fin (n+2))) :
    tally a = bitEquiv.symm (a 0) + bitEquiv.symm (a (Fin.succ 0)) +
      tally (fun i : Fin n => a i.succ.succ) := by
  unfold tally
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  exact (add_assoc _ _ _).symm

/-- Pair consecutive positions and let the final one or two positions carry the remaining parity. -/
theorem parity_paired_cover (n : Nat) (b : BitField) :
    ∃ fs : Word (Fin (n/2)) → CNF (Fin (n+1)),
      (∀ i r, r ∈ fs i → r.length ≤ 2) ∧
      ∀ a, tally a = b ↔ ∃ i, (fs i).eval a = true := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    rcases n with _ | ⟨_ | n⟩
    · refine ⟨fun _ => [[(0,bitEquiv b)]],?_,?_⟩
      · intro i r hr
        have eq : r = [(0,bitEquiv b)] := by simpa using hr
        subst r
        change 1 ≤ 2
        decide
      · intro a
        have fix : tally a = b ↔ a 0 = bitEquiv b := by
          unfold tally
          rw [Fin.sum_univ_one]
          exact ⟨fun h => by rw [← h,bitEquiv.apply_symm_apply],
            fun h => by rw [h,bitEquiv.symm_apply_apply]⟩
        constructor
        · intro h
          exact ⟨fun _ => false,by simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,fix.mp h]⟩
        · rintro ⟨_,h⟩
          apply fix.mpr
          simpa [CNF.eval_cons,Clause.eval_cons,Literal.eval] using h
    · refine ⟨fun _ => pairRows 0 (Fin.succ 0) (bitEquiv b),
        fun _ => pairRows_width _ _ _,?_⟩
      intro a
      have heads : tally a = bitEquiv.symm (a 0) + bitEquiv.symm (a (Fin.succ 0)) := by
        rw [tally_pair]
        simp [tally]
      have eq := pairRows_exact 0 (Fin.succ 0) (bitEquiv b) a
      rw [bitEquiv.symm_apply_apply,← heads] at eq
      exact ⟨fun ht => ⟨fun _ => false,eq.mpr ht⟩,fun ⟨_,h⟩ => eq.mp h⟩
    · change ∃ fs : Word (Fin ((n+2)/2)) → CNF (Fin (n+3)),
        (∀ i r, r ∈ fs i → r.length ≤ 2) ∧
        ∀ a, tally a = b ↔ ∃ i, (fs i).eval a = true
      have half : (n+2)/2 = n/2+1 := by omega
      rw [half]
      classical
      have prev (t : BitField) := ih n (by omega) t
      let small (t : BitField) := (prev t).choose
      let names : Fin (n+1) → Fin (n+3) := fun j => j.succ.succ
      let rest (i : Word (Fin (n/2+1))) := small (b - bitEquiv.symm (i 0)) (fun j => i j.succ)
      let fs (i : Word (Fin (n/2+1))) :=
        pairRows 0 (Fin.succ 0) (i 0) ++ (rest i).relabel names
      refine ⟨fs,?_,?_⟩
      · intro i r hr
        rcases List.mem_append.mp hr with pair | inside
        · exact pairRows_width _ _ _ _ pair
        · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inside
          rw [Clause.length_relabel]
          exact (prev (b - bitEquiv.symm (i 0))).choose_spec.1 _ _ hs
      · intro a
        have piece (i : Word (Fin (n/2+1))) :
            (fs i).eval a = true ↔
              bitEquiv.symm (a 0) + bitEquiv.symm (a (Fin.succ 0)) = bitEquiv.symm (i 0) ∧
              (rest i).eval (a ∘ names) = true := by
          dsimp only [fs]
          rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,pairRows_exact]
        constructor
        · intro ht
          let sum := bitEquiv.symm (a 0) + bitEquiv.symm (a (Fin.succ 0))
          have remain : tally (a ∘ names) = b - sum := by
            apply eq_sub_iff_add_eq.mpr
            rw [add_comm]
            exact (tally_pair a).symm.trans ht
          obtain ⟨j,hit⟩ := ((prev (b - sum)).choose_spec.2 _).mp remain
          refine ⟨Fin.cons (bitEquiv sum) j,(piece _).mpr ⟨?_,?_⟩⟩
          · rw [Fin.cons_zero,bitEquiv.symm_apply_apply]
          · simpa only [rest,Fin.cons_zero,Fin.cons_succ,bitEquiv.symm_apply_apply] using hit
        · rintro ⟨i,hi⟩
          obtain ⟨first,last⟩ := (piece i).mp hi
          have remain := ((prev (b - bitEquiv.symm (i 0))).choose_spec.2 _).mpr ⟨_,last⟩
          change tally (a ∘ names) = b - bitEquiv.symm (i 0) at remain
          rw [tally_pair,first]
          change bitEquiv.symm (i 0) + tally (a ∘ names) = b
          exact (congrArg (bitEquiv.symm (i 0) + ·) remain).trans (by rw [add_comm,sub_add_cancel])

end CanonicalResidual.ParityMajorityCover
