import ResidualPairRowSummaryNative

namespace CanonicalResidual.PairRowSummary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (phase)

set_option maxHeartbeats 840000

private theorem phase_parent {p : PairProjection.Input} {x y : Bool} {r : Clause Nat}
    (used : r ∈ phase p x y) : ∃ c ∈ p.1,r.Sublist c := by
  obtain ⟨mid,hm,_,rfl⟩ := CNF.mem_restrict.mp used
  obtain ⟨old,ho,_,rfl⟩ := CNF.mem_restrict.mp hm
  exact ⟨old,(PairUniversalErase.local_mem.mp ho).1,List.filter_sublist.trans List.filter_sublist⟩

theorem candidate_parent {f : CNF Nat} {r : Clause Nat} (used : r ∈ candidates f) :
    ∃ c ∈ f,r.Sublist c := by
  obtain ⟨p,_,hr⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨g,hg,hrow⟩ := List.mem_flatten.mp (List.mem_filter.mp hr).1
  simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact phase_parent hrow

theorem step_parent (d : Nat) {f : CNF Nat} {r : Clause Nat} (used : r ∈ step d f) :
    ∃ c ∈ f,r.Sublist c := by
  cases found : pick d f with
  | none =>
    exact ⟨r,by simpa only [step,found,Option.elim_none] using used,List.Sublist.refl _⟩
  | some c =>
    rw [step,found,Option.elim_some] at used
    rcases preserveRow_mem.mp used with old | rfl
    · exact ⟨r,(UniformAutarky.erase_sublist _ _).subset old,List.Sublist.refl _⟩
    · exact candidate_parent (pick_ready found).1

theorem step_length (d : Nat) (f : CNF Nat) : (step d f).length ≤ f.length := by
  cases found : pick d f with
  | none => simp [step,found]
  | some r => exact (step_drops found).le

theorem rounds_parent (d n : Nat) {f : CNF Nat} {r : Clause Nat} (used : r ∈ (step d)^[n] f) :
    ∃ c ∈ f,r.Sublist c := by
  induction n generalizing f with
  | zero => exact ⟨r,used,List.Sublist.refl _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at used
    obtain ⟨c,hc,sub⟩ := ih used
    obtain ⟨old,ho,parent⟩ := step_parent d hc
    exact ⟨old,ho,sub.trans parent⟩

theorem rounds_length (d n : Nat) (f : CNF Nat) : ((step d)^[n] f).length ≤ f.length := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (step d f)).trans (step_length d f)

theorem rounds_var (d n : Nat) (f : CNF Nat) {v : Nat} (used : v ∈ ((step d)^[n] f).vars) :
    v ∈ f.vars := by
  obtain ⟨r,hr,b,l⟩ := CNF.mem_vars.mp used
  obtain ⟨c,hc,sub⟩ := rounds_parent d n hr
  exact CNF.mem_vars.mpr ⟨c,hc,b,sub.subset l⟩

theorem rounds_exact (d n : Nat) (f : CNF Nat) (a : Nat → Bool) :
    ((step d)^[n] f).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v ∈ ((step d)^[n] f).vars,b v = a v := by
  induction n generalizing f a with
  | zero =>
    refine ⟨fun h => ⟨a,h,fun _ _ => rfl⟩,?_⟩
    rintro ⟨b,h,same⟩
    exact (CNF.eval_congr same).symm.trans h
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    constructor
    · rintro ⟨b,model,agree⟩
      obtain ⟨c,old,keep⟩ := (step_exact d f b).mp model
      exact ⟨c,old,fun v hv => (keep v (rounds_var d n (step d f) hv)).trans (agree v hv)⟩
    · rintro ⟨b,model,agree⟩
      exact ⟨b,(step_exact d f b).mpr ⟨b,model,fun _ _ => rfl⟩,agree⟩

def close (d : Nat) (f : CNF Nat) : CNF Nat := (step d)^[f.length] f

theorem close_sat (d : Nat) (f : CNF Nat) : (close d f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,valid,_⟩ := (rounds_exact d f.length f a).mp yes
    exact ⟨b,valid⟩
  · rintro ⟨a,valid⟩
    exact ⟨a,(rounds_exact d f.length f a).mpr ⟨a,valid,fun _ _ => rfl⟩⟩

theorem close_stable (d : Nat) (f : CNF Nat) : pick d (close d f) = none := by
  have stops (n : Nat) (f : CNF Nat) (enough : f.length ≤ n) : pick d ((step d)^[n] f) = none := by
    induction n generalizing f with
    | zero =>
      change pick d f = none
      cases found : pick d f with
      | none => rfl
      | some r => have h := step_drops found; omega
    | succ n ih =>
      cases found : pick d f with
      | none =>
        have same : step d f = f := by simp [step,found]
        simpa only [Function.iterate_fixed same] using found
      | some r =>
        have h := step_drops found
        rw [Function.iterate_succ_apply]
        exact ih (step d f) (by omega)
  exact stops f.length f le_rfl

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow

private theorem bounded_encoding (f : CNF Nat) (cap : Nat)
    (fits : ∀ r ∈ f,(R r).length ≤ cap) : (C f).length ≤ 1 + f.length * (2*cap+1) := by
  change ((encList R) f).length ≤ _
  induction f with
  | nil => simp [encList_nil]
  | cons r f ih =>
    simp only [encList_cons,List.length_append,length_frame,List.length_cons,Nat.add_mul,Nat.one_mul]
    have h₁ := fits r (by simp)
    have h₂ := ih (fun c hc => fits c (List.mem_cons_of_mem _ hc))
    omega

theorem rounds_encoding (d n : Nat) (f : CNF Nat) :
    (C ((step d)^[n] f)).length ≤ 1 + (C f).length * (2*(C f).length+1) := by
  have bits := bounded_encoding ((step d)^[n] f) (C f).length (fun r hr => by
    obtain ⟨c,used,sub⟩ := rounds_parent d n hr
    exact (length_encList_sublist BatchBinary.encLit sub).trans (length_le_encList_of_mem R used))
  have count := (rounds_length d n f).trans (length_le_length_encList R f)
  exact bits.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 1)

theorem close_poly (d : Nat) : ComputableInPolyTime (close d) C C :=
  iterate (length_list R) id' (step_poly d)
    ((PolyBounded.const 1).add (PolyBounded.self.mul (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1))))
    (fun f i _ => rounds_encoding d i f)

end CanonicalResidual.PairRowSummary
