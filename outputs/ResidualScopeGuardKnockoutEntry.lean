import ResidualScopeGuardKnockout

/-! Emit the exact visible clauses and decide their conjunction without a width bound. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout

open Cslib.Logic.PL
open GuardComponents (Block Query keys guards splitRows accepts keys_iff)
open GuardComparable (narrow)

theorem classify_shape {b : Block} {cs : Conflicts} (found : classify b = some cs) :
    narrow b = true ∧ cs.length ≤ 2 ∧ ∀ c ∈ cs, c ⊆ keys b := by
  unfold classify at found
  split at found
  · rename_i width
    refine ⟨width,?_⟩
    simp only at found
    split at found
    · obtain rfl := Option.some.inj found
      simp
    · unfold finish at found
      simp only at found
      split at found
      · cases h : (records b (keys b)).find? (crosses (records b (keys b))) with
        | none => simp [h] at found
        | some p =>
          simp only [h,Option.elim_some] at found
          unfold recover at found
          simp only at found
          split at found
          · obtain rfl := Option.some.inj found
            simp only [List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil,or_false]
            exact ⟨le_rfl,fun c h => h.elim
              (fun eq => eq.symm ▸ List.filter_sublist.subset)
              (fun eq => eq.symm ▸ List.filter_sublist.subset)⟩
          · contradiction
      · obtain rfl := Option.some.inj found
        simp only [List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil,or_false]
        exact ⟨by decide,fun _ h => h.symm ▸ List.filter_sublist.subset⟩
  · contradiction

private def active (b : Block) (x : Nat → Bool) : CNF Nat :=
  (keys b).filter fun k => !(k.eval x)

private theorem guards_active (b : Block) (x a : Nat → Bool) :
    (guards b (active b x)).eval a = true ↔ accepts b x a := by
  constructor
  · intro good r covered
    by_cases yes : r.1.eval x = true
    · exact Or.inl yes
    · apply Or.inr
      have keep : r.1.isEmpty = true ∨ r.1 ∈ active b x := by
        by_cases empty : r.1 = []
        · simp [empty]
        · exact Or.inr (List.mem_filter.mpr ⟨keys_iff.mpr ⟨empty,r,covered,rfl⟩,by simpa using yes⟩)
      exact (CNF.eval_eq_true_iff ..).mp good r.2 (List.mem_map.mpr
        ⟨r,List.mem_filter.mpr ⟨covered,by simpa using keep⟩,rfl⟩)
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r included
    obtain ⟨p,marked,rfl⟩ := List.mem_map.mp included
    obtain ⟨listed,when_⟩ := List.mem_filter.mp marked
    have condition : p.1.isEmpty = true ∨ p.1 ∈ active b x := by simpa using when_
    have off : p.1.eval x ≠ true := by
      rcases condition with empty | seen
      · simp [List.isEmpty_iff.mp empty]
      · simpa using (List.mem_filter.mp seen).2
    exact (model p listed).resolve_left off

def emit (cs : Conflicts) : CNF Nat := cs.map List.flatten

theorem emit_exact {b : Block} {cs : Conflicts} (found : classify b = some cs) (x : Nat → Bool) :
    (emit cs).eval x = true ↔ ∃ a, accepts b x a := by
  have structure_ := classify_shape found
  let s := active b x
  have clause_exact (c : CNF Nat) (hc : c ∈ cs) :
      Clause.eval x c.flatten = true ↔ ¬ c ⊆ s := by
    classical
    have simple : (∃ k ∈ c, (k : Clause Nat).eval x = true) ↔ ¬ c ⊆ s := by
      constructor
      · rintro ⟨k,used,yes⟩ sub
        have off := (List.mem_filter.mp (sub used)).2
        simp [yes] at off
      · intro no
        by_contra! absent
        exact no (fun k used => List.mem_filter.mpr ⟨structure_.2.2 c hc used,by simpa using absent k used⟩)
    refine Iff.trans ?_ simple
    constructor
    · intro yes
      obtain ⟨l,used,signed⟩ := (Clause.eval_eq_true_iff ..).mp yes
      obtain ⟨k,found,letter⟩ := List.mem_flatten.mp used
      exact ⟨k,found,(Clause.eval_eq_true_iff ..).mpr ⟨l,letter,signed⟩⟩
    · rintro ⟨k,found,yes⟩
      obtain ⟨l,used,signed⟩ := (Clause.eval_eq_true_iff ..).mp yes
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_flatten.mpr ⟨k,found,used⟩,signed⟩
  have ok : good b s = true ↔ ∃ a, accepts b x a :=
    (good_exact structure_.1 s).trans (exists_congr (guards_active b x))
  have bad := classify_exact found s List.filter_sublist.subset
  unfold emit
  rw [CNF.eval_map_eq_true_iff,← ok]
  constructor
  · intro rows
    apply Bool.eq_true_of_not_eq_false
    intro rejected
    obtain ⟨c,hc,sub⟩ := bad.mp rejected
    exact (clause_exact c hc).mp (rows c hc) sub
  · intro yes c hc
    apply (clause_exact c hc).mpr
    intro sub
    have no := bad.mpr ⟨c,hc,sub⟩
    simp [yes] at no

def compile (q : Query) : Option (CNF Nat) := (classify (splitRows q)).map emit

theorem compile_exact {q : Query} {g : CNF Nat} (found : compile q = some g) (x : Nat → Bool) :
    g.eval x = true ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  cases h : classify (splitRows q) with
  | none => simp [compile,h] at found
  | some cs =>
    have eq : emit cs = g := by simpa [compile,h] using found
    rw [← eq,emit_exact h]
    apply exists_congr
    intro a
    constructor
    · intro model
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      rw [eval_blend,Bool.or_eq_true]
      exact model _ (List.mem_map_of_mem used)
    · intro model r used
      obtain ⟨c,seen,rfl⟩ := List.mem_map.mp used
      have row := (CNF.eval_eq_true_iff ..).mp model c seen
      rwa [eval_blend,Bool.or_eq_true] at row

theorem compile_length {q : Query} {g : CNF Nat} (found : compile q = some g) : g.length ≤ 2 := by
  cases h : classify (splitRows q) with
  | none => simp [compile,h] at found
  | some cs =>
    have eq : emit cs = g := by simpa [compile,h] using found
    rw [← eq,emit,List.length_map]
    exact (classify_shape h).2.1

def fitsPair (a c : Clause Nat) : Bool :=
  a.any fun l => c.any fun r => (l.1 != r.1) || (l.2 == r.2)

def smallSolve (f : CNF Nat) : Bool :=
  if f.isEmpty then true else
  if f.tail.isEmpty then !(f.getD 0 []).isEmpty else fitsPair (f.getD 0 []) (f.getD 1 [])

private theorem fits_exact (a c : Clause Nat) : fitsPair a c = true ↔ CNF.Satisfiable [a,c] := by
  simp only [fitsPair,List.any_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · rintro ⟨l,hl,r,hr,ok⟩
    let x (v : Nat) := if v = l.1 then l.2 else r.2
    have lb : x l.1 = l.2 := by simp [x]
    have rb : x r.1 = r.2 := by
      rcases ok with ne | same
      · exact ite_eq_right (Ne.symm ne)
      · simp [x,same]
    have first := (Clause.eval_eq_true_iff x a).mpr ⟨l,hl,lb⟩
    have second := (Clause.eval_eq_true_iff x c).mpr ⟨r,hr,rb⟩
    exact ⟨x,by simp [CNF.eval_cons,first,second]⟩
  · rintro ⟨x,yes⟩
    have first := (CNF.eval_eq_true_iff ..).mp yes a (by simp)
    have second := (CNF.eval_eq_true_iff ..).mp yes c (by simp)
    obtain ⟨l,hl,lb⟩ := (Clause.eval_eq_true_iff ..).mp first
    obtain ⟨r,hr,rb⟩ := (Clause.eval_eq_true_iff ..).mp second
    refine ⟨l,hl,r,hr,?_⟩
    by_cases same : l.1 = r.1
    · exact Or.inr (lb.symm.trans (same ▸ rb))
    · exact Or.inl same

theorem smallSolve_exact {f : CNF Nat} (length : f.length ≤ 2) :
    smallSolve f = true ↔ f.Satisfiable := by
  rcases f with _ | ⟨a,_ | ⟨c,tail⟩⟩
  · exact ⟨fun _ => ⟨fun _ => false,rfl⟩,fun _ => rfl⟩
  · cases a with
    | nil =>
      simp [smallSolve,CNF.Satisfiable,CNF.eval_cons]
    | cons l ls =>
      refine ⟨fun _ => ⟨fun _ => l.2,?_⟩,fun _ => rfl⟩
      have hit := (Clause.eval_eq_true_iff (fun _ : Nat => l.2) (l::ls)).mpr ⟨l,by simp,rfl⟩
      simp [CNF.eval_cons,hit]
  · have empty : tail = [] := by cases tail <;> simp_all
    subst tail
    exact fits_exact a c

def attempt (q : Query) : Option Bool := (compile q).map smallSolve

def run (q : Query) : Option Bool := (attempt q).orElse (fun _ => GuardComparable.run q)

theorem attempt_exact {q : Query} {b : Bool} (got : attempt q = some b) :
    b = true ↔ q.1.Satisfiable := by
  cases h : compile q with
  | none => simp [attempt,h] at got
  | some g =>
    have same : smallSolve g = b := by simpa [attempt,h] using got
    rw [← same,smallSolve_exact (compile_length h)]
    constructor
    · rintro ⟨x,yes⟩
      obtain ⟨a,full⟩ := (compile_exact h x).mp yes
      exact ⟨_,full⟩
    · rintro ⟨x,yes⟩
      have equals : blend q.2 x x = x := by funext p; simp [blend]
      exact ⟨x,(compile_exact h x).mpr ⟨x,equals.symm ▸ yes⟩⟩

theorem run_exact {q : Query} {b : Bool} (got : run q = some b) :
    b = true ↔ q.1.Satisfiable := by
  cases h : attempt q with
  | none => exact GuardComparable.run_exact (by simpa [run,h] using got)
  | some answer =>
    have same : answer = b := by simpa [run,h] using got
    exact attempt_exact (same ▸ h)

end CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout
