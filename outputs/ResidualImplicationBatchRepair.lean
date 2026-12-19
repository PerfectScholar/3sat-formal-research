import ResidualImplicationWitnessRepair

/-! Compatible pins share a single minimum-change repair. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch

open Cslib.Logic.PL Cslib.Complexity
open GuardImplicationTable (Oracle build precedes)
open GuardedPrivateEnvelope (pins_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 850000
set_option maxRecDepth 4800

attribute [local irreducible] build precedes ProjectedPins.Shared.check

def PinnedAll (p : CNF Nat) (pins : Clause Nat) (a : Nat → Bool) : Prop :=
  p.eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2

def reaches (o : Oracle) (pins : Clause Nat) (t : Literal Nat) : Bool :=
  pins.any (fun l => precedes o l t)

def reviseAll (o : Oracle) (pins : Clause Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if reaches o pins (v,true) then true else
    if reaches o pins (v,false) then false else a v

private def touches (o : Oracle) (l : Literal Nat) (v : Nat) : Bool :=
  precedes o l (v,true) || precedes o l (v,false)

private theorem single_on_model {p : CNF Nat} (thin : Thin p) {l : Literal Nat}
    {b : Nat → Bool} (model : Pinned p l b) (a : Nat → Bool) (v : Nat) :
    revise (build p) l a v = if touches (build p) l v then b v else a v := by
  by_cases hi : precedes (build p) l (v,true) = true
  · have value := (forced_exact thin l (v,true)).mp hi b model
    simp only [revise,touches,hi,ite_true,Bool.true_or,value]
  · by_cases lo : precedes (build p) l (v,false) = true
    · have value := (forced_exact thin l (v,false)).mp lo b model
      simp only [revise,touches,Bool.eq_false_of_not_eq_true hi,lo,Bool.false_eq_true,ite_false,
        Bool.false_or,ite_true,value]
    · simp only [revise,touches,Bool.eq_false_of_not_eq_true hi,Bool.eq_false_of_not_eq_true lo,
        Bool.false_eq_true,ite_false,Bool.or_self]

private theorem reaches_value {p : CNF Nat} (thin : Thin p) {pins : Clause Nat}
    {b : Nat → Bool} (model : PinnedAll p pins b) {t : Literal Nat}
    (seen : reaches (build p) pins t = true) : b t.1 = t.2 := by
  obtain ⟨l,hl,force⟩ := List.any_eq_true.mp seen
  exact (forced_exact thin l t).mp force b ⟨model.1,model.2 l hl⟩

private theorem touches_any (o : Oracle) (pins : Clause Nat) (v : Nat) :
    pins.any (fun l => touches o l v) = (reaches o pins (v,true) || reaches o pins (v,false)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.or_eq_true, touches,reaches]
  exact ⟨fun ⟨l,used,hit⟩ => hit.elim (fun yes => .inl ⟨l,used,yes⟩) (fun yes => .inr ⟨l,used,yes⟩),
    fun hit => hit.elim (fun ⟨l,used,yes⟩ => ⟨l,used,.inl yes⟩) (fun ⟨l,used,yes⟩ => ⟨l,used,.inr yes⟩)⟩

private theorem all_on_model {p : CNF Nat} (thin : Thin p) {pins : Clause Nat}
    {b : Nat → Bool} (model : PinnedAll p pins b) (a : Nat → Bool) (v : Nat) :
    reviseAll (build p) pins a v = if pins.any (fun l => touches (build p) l v) then b v else a v := by
  rw [touches_any]
  by_cases hi : reaches (build p) pins (v,true) = true
  · have value := reaches_value thin model hi
    simp only [reviseAll,hi,ite_true,Bool.true_or,value]
  · by_cases lo : reaches (build p) pins (v,false) = true
    · have value := reaches_value thin model lo
      simp only [reviseAll,Bool.eq_false_of_not_eq_true hi,lo,Bool.false_eq_true,ite_false,
        Bool.false_or,ite_true,value]
    · simp only [reviseAll,Bool.eq_false_of_not_eq_true hi,Bool.eq_false_of_not_eq_true lo,
        Bool.false_eq_true,ite_false,Bool.or_self]

theorem reviseAll_cons {p : CNF Nat} (thin : Thin p) {l : Literal Nat} {pins : Clause Nat}
    {b : Nat → Bool} (model : PinnedAll p (l :: pins) b) (a : Nat → Bool) :
    reviseAll (build p) (l :: pins) a = reviseAll (build p) pins (revise (build p) l a) := by
  funext v
  have tail : PinnedAll p pins b := ⟨model.1,fun t ht => model.2 t (List.mem_cons_of_mem _ ht)⟩
  have head : Pinned p l b := ⟨model.1,model.2 l List.mem_cons_self⟩
  rw [all_on_model thin model,all_on_model thin tail,single_on_model thin head,List.any_cons]
  cases touches (build p) l v <;> cases pins.any (fun t => touches (build p) t v) <;> rfl

theorem reviseAll_fold {p : CNF Nat} (thin : Thin p) {pins : Clause Nat}
    {b : Nat → Bool} (model : PinnedAll p pins b) (a : Nat → Bool) :
    reviseAll (build p) pins a = pins.foldl (fun w l => revise (build p) l w) a := by
  induction pins generalizing a with
  | nil => funext v; rfl
  | cons l pins ih =>
    rw [reviseAll_cons thin model,List.foldl_cons]
    exact ih ⟨model.1,fun t ht => model.2 t (List.mem_cons_of_mem _ ht)⟩ _

theorem reviseAll_perm (o : Oracle) {ps qs : Clause Nat} (perm : ps.Perm qs) (a : Nat → Bool) :
    reviseAll o ps a = reviseAll o qs a := by
  have same (t : Literal Nat) : reaches o ps t = reaches o qs t := by
    apply Bool.eq_iff_iff.mpr
    simp only [reaches,List.any_eq_true,perm.mem_iff]
  funext v
  simp only [reviseAll,same]

theorem reviseAll_pinned {p : CNF Nat} (thin : Thin p) {pins : Clause Nat} {a b : Nat → Bool}
    (start : p.eval a = true) (model : PinnedAll p pins b) :
    PinnedAll p pins (reviseAll (build p) pins a) := by
  constructor
  · rw [reviseAll_fold thin model]
    induction pins generalizing a with
    | nil => exact start
    | cons l pins ih =>
      have head := revise_pinned thin start ⟨b,model.1,model.2 l List.mem_cons_self⟩
      exact ih head.1 ⟨model.1,fun t ht => model.2 t (List.mem_cons_of_mem _ ht)⟩
  · intro l used
    rw [all_on_model thin model]
    have sees : touches (build p) l l.1 = true := by
      rcases l with ⟨v,bit⟩
      cases bit
      · have selfForce : precedes (build p) (v,false) (v,false) = true :=
          (forced_exact thin ..).mpr (fun _ h => h.2)
        simp [touches,selfForce]
      · have selfForce : precedes (build p) (v,true) (v,true) = true :=
          (forced_exact thin ..).mpr (fun _ h => h.2)
        simp [touches,selfForce]
    rw [ite_eq_left (List.any_eq_true.mpr ⟨l,used,sees⟩)]
    exact model.2 l used

theorem changes_union {p : CNF Nat} (thin : Thin p) {pins : Clause Nat}
    {b : Nat → Bool} (model : PinnedAll p pins b) (a : Nat → Bool) (v : Nat) :
    reviseAll (build p) pins a v ≠ a v ↔ ∃ l ∈ pins, revise (build p) l a v ≠ a v := by
  rw [all_on_model thin model]
  constructor
  · intro changed
    have seen : pins.any (fun l => touches (build p) l v) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro absent
      exact changed (ite_eq_right (by simp [absent]))
    obtain ⟨l,used,hit⟩ := List.any_eq_true.mp seen
    have single := single_on_model thin (show Pinned p l b from ⟨model.1,model.2 l used⟩) a v
    refine ⟨l,used,?_⟩
    rw [ite_eq_left hit] at single
    have differs : b v ≠ a v := by simpa only [ite_eq_left seen] using changed
    exact fun eq => differs (single.symm.trans eq)
  · rintro ⟨l,used,changed⟩
    have single := single_on_model thin (show Pinned p l b from ⟨model.1,model.2 l used⟩) a v
    have hit : touches (build p) l v = true := by
      apply Bool.eq_true_of_not_eq_false
      intro absent
      exact changed (single.trans (ite_eq_right (by simp [absent])))
    rw [ite_eq_left hit] at single
    rwa [ite_eq_left (List.any_eq_true.mpr ⟨l,used,hit⟩),← single]

theorem changed_iff_required {p : CNF Nat} (thin : Thin p) {pins : Clause Nat} {a : Nat → Bool}
    (start : p.eval a = true) (feasible : ∃ b, PinnedAll p pins b) (v : Nat) :
    reviseAll (build p) pins a v ≠ a v ↔ ∀ b, PinnedAll p pins b → b v ≠ a v := by
  constructor
  · intro diff w model equal
    obtain ⟨l,used,changeL⟩ := (changes_union thin model a v).mp diff
    exact changeL ((needs_change thin a changeL ⟨model.1,model.2 l used⟩).trans equal)
  · intro forced
    obtain ⟨b,model⟩ := feasible
    exact forced _ (reviseAll_pinned thin start model)

theorem restored_clause_requires_seed {p : CNF Nat} (thin : Thin p) {l s : Literal Nat}
    {a b : Nat → Bool} (model : PinnedAll p [l,s] b) {r : Clause Nat}
    (lost : r.eval (revise (build p) l a) = false)
    (restored : r.eval (reviseAll (build p) [l,s] a) = true) :
    ∃ t ∈ r, precedes (build p) s t = true := by
  obtain ⟨t,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp restored
  have notBefore : revise (build p) l a t.1 ≠ t.2 := by
    intro prior
    have yes := (Clause.eval_eq_true_iff ..).mpr ⟨t,used,prior⟩
    exact Bool.false_ne_true (lost.symm.trans yes)
  have sequential : reviseAll (build p) [l,s] a =
      revise (build p) s (revise (build p) l a) := by
    simp only [reviseAll_fold thin model,List.foldl_cons,List.foldl_nil]
  rw [sequential] at bit
  have changed : revise (build p) s (revise (build p) l a) t.1 ≠ revise (build p) l a t.1 :=
    fun equal => notBefore (equal.symm.trans bit)
  refine ⟨t,used,(forced_exact thin s t).mpr ?_⟩
  intro w fits
  exact (needs_change thin _ changed fits).symm.trans bit

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch
