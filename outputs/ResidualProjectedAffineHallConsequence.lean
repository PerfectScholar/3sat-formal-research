import ResidualProjectedAffineHallCore

namespace CanonicalResidual.CNFPinHall.AffineHallCore

open Cslib.Logic.PL

set_option maxHeartbeats 2500000

private theorem flip_models {f : CNF Nat} {v : Nat} (matched : Matching f (some v)) :
    ∃ a, f.eval (Function.update a v false) = true ∧ f.eval (Function.update a v true) = true := by
  classical
  obtain ⟨pick,inj,used⟩ := matched
  have sign (i : Index f) : ∃ bit : Bool, (pick i,bit) ∈ f[i.val] := by
    obtain ⟨⟨x,b⟩,here,he⟩ := List.mem_map.mp (used i).1
    exact ⟨b,he ▸ here⟩
  let a (x : Nat) := if h : ∃ i, pick i = x then (sign h.choose).choose else false
  refine ⟨a,?_⟩
  have holds (bit : Bool) : f.eval (Function.update a v bit) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hc
    let i : Index f := ⟨k,hk⟩
    have use : ∃ j, pick j = pick i := ⟨i,rfl⟩
    have owner : use.choose = i := inj use.choose_spec
    have apart : pick i ≠ v := fun he => (used i).2 (congrArg some he)
    have value : Function.update a v bit (pick i) = (sign i).choose := by
      simp only [Function.update_of_ne apart,a,dite_eq_left use,owner]
    exact (Clause.eval_eq_true_iff ..).mpr ⟨_,(sign i).choose_spec,value⟩
  exact ⟨holds false,holds true⟩

def Implies (f : CNF Nat) (e : AffineEquation Nat) : Prop := ∀ a, f.eval a = true → e.Holds a

theorem update_avoidable {f : CNF Nat} {e : AffineEquation Nat} {v : Nat} {a : Nat → Bool}
    (consequence : Implies f e) (avoid : Matching f (some v)) (holds : e.Holds a) (bit : Bool) :
    e.Holds (Function.update a v bit) := by
  by_cases same : a v = bit
  · rwa [← same,Function.update_eq_self]
  obtain ⟨x,off,on⟩ := flip_models avoid
  have closed := (isPolymorphism_parity_iff.mp e.isPolymorphism_parity) a holds
    (Function.update x v false) (consequence _ off) (Function.update x v true) (consequence _ on)
  change e.Holds (a + Function.update x v false + Function.update x v true) at closed
  have eq : a + Function.update x v false + Function.update x v true = Function.update a v bit := by
    funext w
    by_cases hit : w = v
    · subst w
      cases ha : a v <;> cases bit <;> simp_all [Bool.add_eq_xor]
    · simp [Function.update_of_ne hit,add_assoc,BooleanRing.add_self]
  rwa [← eq]

/-- Even equations mentioning discarded variables have the same entailment on the tight core. -/
theorem core_affine_exact {f : CNF Nat} (matched : Matching f none) (e : AffineEquation Nat) :
    Implies (core f) e ↔ Implies f e := by
  constructor
  · intro consequence a model
    exact consequence a ((core_projection_exact matched a).mpr ⟨a,model,fun _ _ => rfl⟩)
  · intro consequence a model
    obtain ⟨b,extension,agrees⟩ := (core_projection_exact matched a).mp model
    have patch (xs : List Nat) : ∃ d, e.Holds d ∧ (∀ v ∈ xs,d v = a v) ∧
        (∀ v, unavoidable f v = true → d v = a v) := by
      induction xs with
      | nil => exact ⟨b,consequence b extension,by simp,agrees⟩
      | cons v vs ih =>
        obtain ⟨d,valid,tail,agreesOnCore⟩ := ih
        refine ⟨Function.update d v (a v),?_,?_,?_⟩
        · by_cases essential : unavoidable f v = true
          · rwa [← agreesOnCore v essential,Function.update_eq_self]
          · have avoid : Matching f (some v) := by
              by_contra no
              exact essential ((unavoidable_exact f v).mpr no)
            exact update_avoidable consequence avoid valid _
        · intro w hw
          by_cases eq : w = v
          · subst w
            simp
          · rw [Function.update_of_ne eq]
            exact tail w ((List.mem_cons.mp hw).resolve_left eq)
        · intro w hw
          by_cases eq : w = v
          · subst w
            simp
          · rw [Function.update_of_ne eq]
            exact agreesOnCore w hw
    obtain ⟨d,valid,same,_⟩ := patch e.vars
    have maps : e.vars.map d = e.vars.map a := List.map_congr_left same
    simpa only [AffineEquation.Holds,maps] using valid

theorem strict_no_affine {f : CNF Nat}
    (strict : ∀ s : Finset (Index f), s.Nonempty → s.card < (neighbors f s).card)
    (e : AffineEquation Nat) (consequence : Implies f e) (a : Nat → Bool) : e.Holds a := by
  classical
  have matched : Matching f none := by
    apply (hall_plain f).mpr
    intro s
    by_cases nz : s.Nonempty
    · exact (strict s nz).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp nz]
      exact Nat.zero_le _
  have drop : core f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨live,retain⟩ := List.mem_filter.mp hc
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem live
    let i : Index f := ⟨k,hk⟩
    obtain ⟨pick,_,used⟩ := id matched
    have fixed := List.all_eq_true.mp retain _ (used i).1
    obtain ⟨s,tight,mem⟩ := (unavoidable_iff_tight matched _).mp fixed
    obtain ⟨j,hj,_⟩ := Finset.mem_biUnion.mp mem
    exact (Nat.ne_of_lt (strict s ⟨j,hj⟩)) tight.symm
  have reduced := (core_affine_exact matched e).mpr consequence
  exact reduced a (by rw [drop]; rfl)

#print axioms update_avoidable
#print axioms core_affine_exact
#print axioms strict_no_affine

end CanonicalResidual.CNFPinHall.AffineHallCore
