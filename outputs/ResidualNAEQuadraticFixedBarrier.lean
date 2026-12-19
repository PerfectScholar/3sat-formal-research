import ResidualNAEQuadraticFixedShape

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Fixed

open Budget (edgeMass floor pins step)
open Iteration (Feasible advance fuel)

set_option maxHeartbeats 1900000

private theorem mass_append (a b : List Coupling) : edgeMass (a++b) = edgeMass a + edgeMass b := by
  simp [edgeMass]

private theorem mass_rename (es : List Coupling) : edgeMass (es.map rename) = edgeMass es := by
  simp [edgeMass,rename,List.map_map,Function.comp_def]

private theorem mass_fans (xs : List Nat) : edgeMass (fans xs) = 5*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change edgeMass (fan x ++ fans xs) = 5*(xs.length+1)
    rw [mass_append,ih]
    change 5+5*xs.length = 5*(xs.length+1)
    omega

private theorem mass_reserves (k : Int) : edgeMass (reserves k) = 6*k.natAbs := by
  simp only [edgeMass,reserves,reserveKeys,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change k.natAbs+(k.natAbs+(k.natAbs+(k.natAbs+(k.natAbs+(k.natAbs+0))))) = 6*k.natAbs
  omega

private theorem original_weight {r : Coupling} {es : List Coupling} (h : r ∈ es) :
    r.2.natAbs ≤ edgeMass es := by
  induction es with
  | nil => cases h
  | cons t ts ih =>
    change r.2.natAbs ≤ t.2.natAbs + edgeMass ts
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_add_right ..
    · exact (ih tail).trans (Nat.le_add_left ..)

private theorem pad_weight (e : Energy) {r : Coupling} (h : r ∈ (pad e).2) :
    r.2.natAbs ≤ strength (Budget.normalize e) := by
  let c := Budget.normalize e
  let k : Int := strength c
  change r ∈ c.2.map rename ++ fans (liveNames c.2) ++ reserves k at h
  rcases List.mem_append.mp h with left | right
  · rcases List.mem_append.mp left with base | fan
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp base
      have init := original_weight hs
      change s.2.natAbs ≤ 1+c.1.natAbs+edgeMass c.2
      omega
    · obtain ⟨x,_,j,_,rfl⟩ := mem_fans.mp fan
      change 1 ≤ 1+c.1.natAbs+edgeMass c.2
      omega
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp right
    change k.natAbs ≤ strength c
    exact le_of_eq (Int.natAbs_natCast _)

theorem pad_slack (e : Energy) :
    2*(strength (Budget.normalize e) : Int) ≤ (pad e).1 - floor (pad e).2 := by
  let c := Budget.normalize e
  let k : Int := strength c
  have off : Budget.NoLoops (pad e) := fun r hr => Nat.ne_of_lt ((pad_canonical e).2 r hr).1
  rw [Budget.floor_noLoops _ off]
  change 2*k ≤ (c.1 - 5*(liveNames c.2).length - 2*k) -
    -(edgeMass (c.2.map rename ++ fans (liveNames c.2) ++ reserves k) : Int)
  rw [mass_append,mass_append,mass_rename,mass_fans,mass_reserves]
  have magnitude : |k| = k := abs_of_nonneg (Int.natCast_nonneg _)
  push_cast
  rw [magnitude]
  have capacityNat : c.1.natAbs ≤ strength c := by unfold strength; omega
  have capacity : |c.1| ≤ k := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr capacityNat
  omega

theorem pad_no_pins (e : Energy) : pins (pad e) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p used
  obtain ⟨r,hr,marked,_⟩ := Budget.pin_source used
  have below := of_decide_eq_true (Bool.and_eq_true_iff.mp marked).2
  have slack := pad_slack e
  have weight : (r.2.natAbs : Int) ≤ strength (Budget.normalize e) := by exact_mod_cast pad_weight e hr
  change (pad e).1 - floor (pad e).2 < 2*(r.2.natAbs : Int) at below
  omega

theorem pad_pass_fixed (e : Energy) : Alternating.pass (some (pad e)) = some (pad e) := by
  apply (Alternating.pass_fixed_iff (pad e)).mpr
  have slack := pad_slack e
  have nonneg : (0 : Int) ≤ ↑(strength (Budget.normalize e)) := Int.natCast_nonneg _
  have high : ¬ (pad e).1 < floor (pad e).2 := by omega
  refine ⟨?_,?_⟩
  · rw [Budget.step,ite_eq_right high,pad_no_pins]
    rfl
  · cases found : advance (pad e) with
    | none => rfl
    | some r =>
      obtain ⟨cs,next⟩ := r
      obtain ⟨nonempty,shape⟩ := Iteration.picked_profile (Iteration.advance_data found).1
      obtain ⟨v,vs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
      exact (pad_no_four e v (shape v List.mem_cons_self).2).elim

def run (e : Energy) : Option Bool := Alternating.finish (Alternating.close e)

theorem run_exact {e : Energy} {ans : Bool} (h : run e = some ans) :
    ans = true ↔ Feasible e :=
  (Alternating.finish_exact h).trans (Alternating.close_exact e)

theorem pad_close_fixed (e : Energy) : Alternating.close (pad e) = some (pad e) := by
  unfold Alternating.close
  rw [normalize_id (pad_canonical e),Function.iterate_fixed (pad_pass_fixed e)]

theorem pad_undecided (e : Energy) : run (pad e) = none := by
  have width := pad_live_floor e
  have large : ¬ fuel (pad e) ≤ 4 := by omega
  simpa [run,pad_close_fixed,Alternating.finish,Iteration.terminal,fuel] using large

#print axioms pad_slack
#print axioms pad_no_pins
#print axioms pad_pass_fixed
#print axioms pad_close_fixed
#print axioms pad_undecided

end CanonicalResidual.NAE.QuadraticStar.Batch.Fixed
