import ResidualBinaryPairBarrier

/-! A fixed background can protect pending rows throughout binary saturation. -/
namespace CanonicalResidual.LocalBinary

open Cslib.Logic.PL

/-- The background realizes every assignment on the names of this row. -/
def FreeOn (background : (Nat → Bool) → Prop) (r : Clause Nat) : Prop :=
  ∀ x : Nat → Bool, ∃ a, background a ∧ ∀ l ∈ r, a l.1 = x l.1

theorem tryRow_none_of_free {background : (Nat → Bool) → Prop} {base : CNF Nat} {r : Clause Nat}
    (width : Binary base) (implies : ∀ a, background a → base.eval a = true)
    (ternary : r.length = 3) (names : (DistinctSupports.support r).card = 3)
    (free : FreeOn background r) : tryRow base r = none := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp at ternary
  have obstr := BinaryPairScan.no_binary_of_extendible_row (base := base) (todo := [[a,b,c]])
    width List.mem_cons_self names
  have missing : ¬ BoundaryStates.MajorityClosed
      (fun x => (base ++ [[a,b,c]] : CNF Nat).eval x = true) := by
    apply obstr
    intro x yes
    obtain ⟨y,prior,agree⟩ := free x
    have same : Clause.eval y [a,b,c] = true := by
      obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp yes
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(agree l used).trans hit⟩
    exact ⟨y,by simp [CNF.eval_append,CNF.eval_cons,implies _ prior,same],
      fun l hl => by simp only [Literal.eval,agree l hl]⟩
  cases found : shorten base a b c with
  | none => exact found
  | some short =>
    exact (missing ((succeeds_iff_majority width ..).mp (by simp [found]))).elim

private structure BackgroundState (source : CNF Nat) (background : (Nat → Bool) → Prop)
    (s : State) : Prop where
  width : Binary s.1
  implied : ∀ a, background a → s.1.eval a = true
  pending : s.2 ⊆ source

/-- A ternary row on three distinct names with a full view of the background. -/
def FreeTernary (background : (Nat → Bool) → Prop) (r : Clause Nat) : Prop :=
  r.length = 3 ∧ (DistinctSupports.support r).card = 3 ∧ FreeOn background r

private theorem fold_background {source : CNF Nat} {background : (Nat → Bool) → Prop}
    (classified : ∀ r ∈ source, (∀ a, background a → r.eval a = true) ∨ FreeTernary background r)
    (todo : CNF Nat) (s : State) (incoming : todo ⊆ source)
    (ready : BackgroundState source background s) :
    BackgroundState source background (todo.foldl insertRow s) ∧
      (∀ r ∈ todo ++ s.2, FreeTernary background r → r ∈ (todo.foldl insertRow s).2) := by
  induction todo generalizing s with
  | nil => exact ⟨ready,fun _ found _ => found⟩
  | cons r todo ih =>
    have initial : r ∈ source := incoming List.mem_cons_self
    have later : todo ⊆ source := fun _ mem => incoming (List.mem_cons_of_mem _ mem)
    simp only [List.foldl_cons]
    cases tested : tryRow s.1 r with
    | none =>
      have result := ih (s.1,r :: s.2) later
        ⟨ready.width,ready.implied,fun t ht =>
          (List.mem_cons.mp ht).elim (fun eq => eq ▸ initial) (fun used => ready.pending used)⟩
      refine ⟨by simpa only [insertRow,tested] using result.1,?_⟩
      intro d hd free
      have stored : d ∈ todo ++ r :: s.2 := by
        rcases List.mem_append.mp hd with before | after
        · rcases List.mem_cons.mp before with eq | rest
          · exact List.mem_append_right _ (List.mem_cons.mpr (.inl eq))
          · exact List.mem_append_left _ rest
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
      simpa only [insertRow,tested] using result.2 d stored free
    | some q =>
      have notFree : ¬ FreeTernary background r := fun free => by
        have bad := tryRow_none_of_free ready.width ready.implied free.1 free.2.1 free.2.2
        rw [tested] at bad
        contradiction
      have trueRow := (classified r initial).resolve_right notFree
      obtain ⟨widthQ,equivalent⟩ := tryRow_spec ready.width tested
      have next : BackgroundState source background (q :: s.1,s.2) := by
        refine ⟨?_,?_,ready.pending⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | prior
          · exact widthQ.le
          · exact ready.width _ prior
        · intro a has
          have before := ready.implied a has
          have new := (equivalent a before).symm.trans (trueRow a has)
          simp [CNF.eval_cons,new,before]
      have result := ih (q :: s.1,s.2) later next
      refine ⟨by simpa only [insertRow,tested] using result.1,?_⟩
      intro d hd free
      have stored : d ∈ todo ++ s.2 := by
        rcases List.mem_append.mp hd with before | after
        · rcases List.mem_cons.mp before with rfl | rest
          · exact (notFree free).elim
          · exact List.mem_append_left _ rest
        · exact List.mem_append_right _ after
      simpa only [insertRow,tested] using result.2 d stored free

theorem saturation_background {f : CNF Nat} {background : (Nat → Bool) → Prop}
    (baseImplied : ∀ a, background a → (start f).1.eval a = true)
    (classified : ∀ r ∈ (start f).2, (∀ a, background a → r.eval a = true) ∨ FreeTernary background r) :
    Binary (saturate f).1 ∧ (∀ a, background a → (saturate f).1.eval a = true) ∧
      (saturate f).2 ⊆ (start f).2 ∧
      ∀ r ∈ (start f).2, FreeTernary background r → r ∈ (saturate f).2 := by
  let source := (start f).2
  have rounds (i : Nat) :
      let current := sweep^[i] (start f)
      BackgroundState source background current ∧
        ∀ r ∈ source, FreeTernary background r → r ∈ current.2 := by
    induction i with
    | zero => exact ⟨⟨start_binary f,baseImplied,fun _ h => h⟩,fun _ h _ => h⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨old,stay⟩ := ih
      let s := sweep^[i] (start f)
      have fold := fold_background classified s.2 (s.1,[]) old.pending
        ⟨old.width,old.implied,List.nil_subset _⟩
      exact ⟨⟨fold.1.width,fold.1.implied,fun _ h => fold.1.pending (List.mem_reverse.mp h)⟩,
        fun r hr free => List.mem_reverse.mpr (fold.2 r (List.mem_append_left _ (stay r hr free)) free)⟩
  obtain ⟨inv,stay⟩ := rounds (f.length+1)
  exact ⟨inv.width,inv.implied,inv.pending,stay⟩

theorem saturation_keeps_free {f source : CNF Nat} {base : CNF Nat}
    {background : (Nat → Bool) → Prop} {r : Clause Nat}
    (partition : start f = (base,source)) (_baseWidth : Binary base)
    (baseImplied : ∀ a, background a → base.eval a = true)
    (shape : ∀ row ∈ source, row.length = 3 ∧ (DistinctSupports.support row).card = 3)
    (classified : ∀ row ∈ source, (∀ a, background a → row.eval a = true) ∨ FreeOn background row)
    (present : r ∈ source) (free : FreeOn background r) : r ∈ (saturate f).2 := by
  have implies : ∀ a, background a → (start f).1.eval a = true := by
    simpa only [partition] using baseImplied
  have classify : ∀ row ∈ (start f).2,
      (∀ a, background a → row.eval a = true) ∨ FreeTernary background row := by
    rw [partition]
    intro row hr
    exact (classified row hr).imp id (fun h => ⟨(shape row hr).1,(shape row hr).2,h⟩)
  have valid : r ∈ (start f).2 := by simpa only [partition] using present
  exact (saturation_background implies classify).2.2.2 r valid
    ⟨(shape r present).1,(shape r present).2,free⟩

end CanonicalResidual.LocalBinary

#print axioms CanonicalResidual.LocalBinary.tryRow_none_of_free
#print axioms CanonicalResidual.LocalBinary.saturation_background
#print axioms CanonicalResidual.LocalBinary.saturation_keeps_free
