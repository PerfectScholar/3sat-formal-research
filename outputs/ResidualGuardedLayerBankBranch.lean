import ResidualGuardedLayerBankHornNative

/-! Deleting held names for the polarity test gives one orientation for
every actual cofactor. The cofactors retain the meaning of the fixed values. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch

open Cslib.Logic.PL Cslib.Complexity

abbrev Names := List Nat

def opposite (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def eraseRow (xs : Names) (r : Clause Nat) : Clause Nat := r.filter fun l => !xs.contains l.1

def erase (q : Query) (xs : Names) : Query := (q.1.map (eraseRow xs),q.2.map (List.map (eraseRow xs)))

def retain (rows : CNF Nat) (bad : Literal Nat) : CNF Nat :=
  (rows.filter fun r => !r.contains bad).map (eraseRow [bad.1])

def cut (q : Query) (pin : Literal Nat) : Query :=
  (retain q.1 pin,q.2.map (fun p => retain p (opposite pin)))

def patched (a : Assignment) (pin : Literal Nat) : Assignment := Function.update a pin.1 pin.2

private theorem eraseRow_mem {xs : Names} {r : Clause Nat} {l : Literal Nat} :
    l ∈ eraseRow xs r ↔ l ∈ r ∧ l.1 ∉ xs := by
  simp [eraseRow,List.mem_filter]

private theorem retain_mem {f : CNF Nat} {bad : Literal Nat} {r : Clause Nat} :
    r ∈ retain f bad ↔ ∃ raw ∈ f, bad ∉ raw ∧ r = eraseRow [bad.1] raw := by
  constructor
  · intro hit
    obtain ⟨raw,used,eq⟩ := List.mem_map.mp hit
    exact ⟨raw,(List.mem_filter.mp used).1,by simpa using (List.mem_filter.mp used).2,eq.symm⟩
  · rintro ⟨raw,used,absent,rfl⟩
    exact List.mem_map.mpr ⟨raw,List.mem_filter.mpr ⟨used,by simpa using absent⟩,rfl⟩

private theorem patched_here (a : Assignment) (pin : Literal Nat) : patched a pin pin.1 = pin.2 := by
  simp [patched]

private theorem patched_away (a : Assignment) (pin : Literal Nat) {v : Nat} (away : v ≠ pin.1) :
    patched a pin v = a v := Function.update_of_ne away ..

private theorem pinned_eval {pin l : Literal Nat} {a : Assignment} (same : l.1 = pin.1) :
    l.eval (patched a pin) = true ↔ l = pin := by
  simp only [Literal.eval,beq_iff_eq,same,patched_here]
  constructor
  · exact fun bit => Prod.ext same bit.symm
  · exact fun eq => (congrArg Prod.snd eq).symm

private theorem guard_eval {pin l : Literal Nat} {a : Assignment} (diff : l ≠ opposite pin)
    (same : l.1 = pin.1) : l.eval (patched a pin) = true := by
  apply (pinned_eval same).mpr
  by_contra apart
  have value : l.2 ≠ pin.2 := fun equal => apart (Prod.ext same equal)
  have flip : l.2 = !pin.2 := by cases hl : l.2 <;> cases hp : pin.2 <;> simp_all
  exact diff (Prod.ext same flip)

theorem fixed_exterior (f : CNF Nat) (a : Assignment) (pin : Literal Nat) :
    (retain f pin).eval a = true ↔ f.eval (patched a pin) = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro model r used
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases present : pin ∈ r
    · exact ⟨pin,present,patched_here a pin⟩
    · obtain ⟨l,mem,live⟩ := (Clause.eval_eq_true_iff ..).mp (model _ (retain_mem.mpr ⟨r,used,present,rfl⟩))
      obtain ⟨hit,away⟩ := eraseRow_mem.mp mem
      have apart : l.1 ≠ pin.1 := fun eq => away (List.mem_singleton.mpr eq)
      exact ⟨l,hit,by rw [patched_away a pin apart]; exact live⟩
  · intro model r used
    obtain ⟨raw,here,absent,rfl⟩ := retain_mem.mp used
    obtain ⟨l,hit,live⟩ := (Clause.eval_eq_true_iff ..).mp (model raw here)
    have apart : l.1 ≠ pin.1 := by
      intro eq
      have equal := (pinned_eval (a := a) eq).mp (by simpa [Literal.eval] using live)
      exact absent (equal ▸ hit)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,eraseRow_mem.mpr ⟨hit,by simpa using apart⟩,
      by simpa only [patched_away a pin apart] using live⟩

theorem fixed_plan (p : Plan) (a : Assignment) (pin : Literal Nat) :
    Cut (retain p (opposite pin)) a ↔ Cut p (patched a pin) := by
  constructor
  · rintro ⟨r,used,good⟩
    obtain ⟨raw,here,absent,rfl⟩ := retain_mem.mp used
    refine ⟨raw,here,?_⟩
    intro l hit
    by_cases same : l.1 = pin.1
    · exact guard_eval (fun eq => absent (eq ▸ hit)) same
    · have remains : l ∈ eraseRow [(opposite pin).1] raw := eraseRow_mem.mpr ⟨hit,by simpa [opposite] using same⟩
      simpa only [Literal.eval,patched_away a pin same] using good l remains
  · rintro ⟨r,used,good⟩
    have absent : opposite pin ∉ r := by
      intro hit
      have agrees := good _ hit
      cases bit : pin.2 <;> simp [opposite,Literal.eval,patched_here,bit] at agrees
    refine ⟨eraseRow [(opposite pin).1] r,retain_mem.mpr ⟨r,used,absent,rfl⟩,?_⟩
    intro l hit
    obtain ⟨here,away⟩ := eraseRow_mem.mp hit
    have apart : l.1 ≠ pin.1 := by simpa [opposite] using away
    simpa only [Literal.eval,patched_away a pin apart] using good l here

theorem cut_exact (q : Query) (a : Assignment) (pin : Literal Nat) : Holds (cut q pin) a ↔ Holds q (patched a pin) := by
  simp only [cut,Holds,fixed_exterior,List.forall_mem_map,fixed_plan]

theorem branch_exact (q : Query) (v : Nat) :
    (∃ a, Holds (cut q (v,false)) a) ∨ (∃ a, Holds (cut q (v,true)) a) ↔ ∃ a, Holds q a := by
  constructor
  · rintro (⟨a,here⟩ | ⟨a,here⟩)
    · exact ⟨_,(cut_exact ..).mp here⟩
    · exact ⟨_,(cut_exact ..).mp here⟩
  · rintro ⟨a,model⟩
    have same : patched a (v,a v) = a := Function.update_eq_self ..
    have hit := (cut_exact q a (v,a v)).mpr (same.symm ▸ model)
    cases bit : a v
    · exact .inl ⟨a,by simpa only [bit] using hit⟩
    · exact .inr ⟨a,by simpa only [bit] using hit⟩

theorem erase_nil (q : Query) : erase q [] = q := by
  have each (r : Clause Nat) : eraseRow [] r = r := by simp [eraseRow]
  simp [erase,show eraseRow [] = id from funext each]

private theorem erase_retain (xs : Names) (r : Clause Nat) (v : Nat) :
    eraseRow xs (eraseRow [v] r) = eraseRow (v::xs) r := by
  simp [eraseRow,List.filter_filter,Bool.and_comm]

theorem erased_rows {f : CNF Nat} {bad : Literal Nat} {xs : Names} :
    (retain f bad).map (eraseRow xs) ⊆ f.map (eraseRow (bad.1::xs)) := by
  intro r used
  obtain ⟨short,hit,rfl⟩ := List.mem_map.mp used
  obtain ⟨orig,origMem,_,rfl⟩ := retain_mem.mp hit
  rw [erase_retain]
  exact List.mem_map_of_mem origMem

theorem shared_mask {q : Query} {v : Nat} {b : Bool} {xs : Names} {m : Assignment}
    (ok : Compatible (erase q (v::xs)) m) : Compatible (erase (cut q (v,b)) xs) m := by
  constructor
  · intro r used
    obtain ⟨old,here,rfl⟩ := List.mem_map.mp used
    exact ok.1 _ (List.mem_map_of_mem (erased_rows here))
  · intro l used
    obtain ⟨p,inside,hit⟩ := List.mem_flatMap.mp used
    obtain ⟨old,here,rfl⟩ := List.mem_map.mp inside
    obtain ⟨orig,slot,rfl⟩ := List.mem_map.mp here
    obtain ⟨r,hr,literal⟩ := List.mem_flatten.mp hit
    have kept : r ∈ orig.map (eraseRow (v::xs)) := erased_rows hr
    exact ok.2 l (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem slot,List.mem_flatten.mpr ⟨r,kept,literal⟩⟩)

def impossible (q : Query) : Bool := q.1.any List.isEmpty || q.2.any List.isEmpty

theorem impossible_sound {q : Query} (bad : impossible q = true) (a : Assignment) : ¬ Holds q a := by
  rintro ⟨model,all⟩
  have either : q.1.any List.isEmpty = true ∨ q.2.any List.isEmpty = true := by
    simpa only [impossible,Bool.or_eq_true] using bad
  rcases either with cl | layer
  · obtain ⟨r,used,empty⟩ := List.any_eq_true.mp cl
    have yes := (CNF.eval_eq_true_iff ..).mp model r used
    rw [List.isEmpty_iff.mp empty] at yes
    exact Bool.false_ne_true yes
  · obtain ⟨p,used,empty⟩ := List.any_eq_true.mp layer
    obtain ⟨_,hit,_⟩ := all p used
    rw [List.isEmpty_iff.mp empty] at hit
    exact List.not_mem_nil hit

def search : Nat → Query → Names → List Nat → Bool
  | fuel,q,xs,ms =>
    if impossible q then false else
    match fuel,xs with
    | _,[] => test q ms
    | 0,_::_ => false
    | k+1,v::rest =>
      if search k (cut q (v,false)) rest ms then true else search k (cut q (v,true)) rest ms

theorem search_dead {k : Nat} {q : Query} {xs : Names} {ms : List Nat} (bad : impossible q = true) :
    search k q xs ms = false := by
  cases k <;> cases xs <;> simp [search,bad]

theorem search_exact {k : Nat} {q : Query} {xs : Names} {ms : List Nat} (few : xs.length ≤ k)
    (shape : Compatible (erase q xs) ms.contains) : search k q xs ms = true ↔ ∃ a, Holds q a := by
  induction k generalizing q xs with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero few)
    subst xs
    rw [erase_nil] at shape
    by_cases no : impossible q = true
    · simp [search_dead no,show ¬ ∃ a, Holds q a from fun ⟨a,yes⟩ => impossible_sound no a yes]
    · simpa [search,no] using (test_exact shape)
  | succ k ih =>
    by_cases no : impossible q = true
    · simp [search_dead no,show ¬ ∃ a, Holds q a from fun ⟨a,yes⟩ => impossible_sound no a yes]
    · cases xs with
      | nil =>
        rw [erase_nil] at shape
        simpa [search,no] using (test_exact shape)
      | cons v rest =>
        have smaller : rest.length ≤ k := by simpa using few
        have left := ih smaller (shared_mask (b := false) shape)
        have right := ih smaller (shared_mask (b := true) shape)
        have live := Bool.eq_false_iff.mpr no
        simp only [search,live,Bool.false_eq_true,ite_false]
        rw [← branch_exact q v,← left,← right]
        by_cases passes : search k (cut q (v,false)) rest ms = true <;> simp [passes]

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch
