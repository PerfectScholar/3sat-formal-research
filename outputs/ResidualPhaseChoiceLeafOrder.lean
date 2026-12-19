import ResidualPhaseChoiceLeaf

namespace CanonicalResidual.ProjectionWidth.ChoiceLeaf

open Cslib.Logic.PL
open ChoicePath (across ordered)

def Local (table : CNF Nat) : CNF Nat → Prop
  | [] => True
  | p::ps => (∀ s ∈ ps.tail, across table p s = true) ∧ Local table ps

theorem local_of_ordered {table : CNF Nat} {rows : CNF Nat} (ok : ordered table rows = true) : Local table rows := by
  induction rows with
  | nil => trivial
  | cons r rest ih =>
    refine ⟨?_,ih (ChoicePath.ordered_tail ok)⟩
    cases rest with
    | nil => simp
    | cons s tail => exact fun _ h => ChoicePath.ordered_far ok h

theorem local_sublist {table : CNF Nat} {small large : CNF Nat}
    (h : small.Sublist large) (ok : Local table large) : Local table small := by
  induction h with
  | slnil => trivial
  | cons _ _ ih => exact ih ok.2
  | cons_cons _ sub ih =>
    exact ⟨fun s hs => ok.1 s (sub.tail.subset hs),ih ok.2⟩

private theorem across_subset {table : CNF Nat} {p p' s s' : Clause Nat}
    (left : p' ⊆ p) (right : s' ⊆ s) (h : across table p s = true) : across table p' s' = true :=
  List.all_eq_true.mpr (fun l hl => List.all_eq_true.mpr
    (fun k hk => List.all_eq_true.mp (List.all_eq_true.mp h l (left hl)) k (right hk)))

theorem local_map {table : CNF Nat} {rows : CNF Nat} {f : Clause Nat → Clause Nat}
    (shrinks : ∀ s, f s ⊆ s) (ok : Local table rows) : Local table (rows.map f) := by
  induction rows with
  | nil => trivial
  | cons r tail ih =>
    change (∀ s ∈ (tail.map f).tail, across table (f r) s = true) ∧ Local table (tail.map f)
    refine ⟨?_,ih ok.2⟩
    intro s hs
    have eq : (tail.map f).tail = tail.tail.map f := by cases tail <;> rfl
    rw [eq] at hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact across_subset (shrinks r) (shrinks p) (ok.1 p hp)

private theorem head_eligible {table : CNF Nat} {r : Clause Nat} {rs : CNF Nat}
    (ok : Local table (r::rs)) : eligible table (r::rs) r = true := by
  apply decide_eq_true
  unfold neighbors others
  simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,ite_false,List.filter_filter]
  cases rs with
  | nil => simp
  | cons s tail =>
    have none : tail.filter (fun z => !across table r z && (z != r)) = [] :=
      List.filter_eq_nil_iff.mpr (fun z hz => by simp [ok.1 z hz])
    rw [List.filter_cons,none]
    split <;> simp

def HasOrder (table : CNF Nat) (rows : CNF Nat) : Prop := ∃ rs, rs.Perm rows ∧ Local table rs

theorem has_order_of_permutation {table : CNF Nat} {rows rs : CNF Nat}
    (perm : rs.Perm rows) (ok : ordered table rs = true) : HasOrder table rows := ⟨rs,perm,local_of_ordered ok⟩

theorem no_pick_empty {table : CNF Nat} {rows : CNF Nat} (known : HasOrder table rows)
    (miss : pick table rows = none) : rows = [] := by
  obtain ⟨rs,perm,ok⟩ := known
  cases rs with
  | nil => exact perm.nil_eq.symm
  | cons r tail =>
    have rIn : r ∈ rows := perm.mem_iff.mp List.mem_cons_self
    have preserved : (neighbors table r (others r (r::tail))).Perm (neighbors table r (others r rows)) :=
      (perm.filter (· != r)).filter (fun s => !across table r s)
    have ready : eligible table rows r = true := decide_eq_true
      (preserved.length_eq ▸ of_decide_eq_true (head_eligible ok))
    exact (List.find?_eq_none.mp miss r rIn ready).elim

theorem trim_has_order {table : CNF Nat} {rows : CNF Nat} (known : HasOrder table rows) :
    HasOrder table (trim table rows) := by
  obtain ⟨rs,perm,ok⟩ := known
  exact ⟨trim table rs,perm.map _,local_map (fun _ => List.filter_sublist.subset) ok⟩

theorem advance_has_order {table : CNF Nat} {rows : CNF Nat} (known : HasOrder table rows) :
    HasOrder table (advance table rows) := by
  unfold advance
  split
  · exact known
  · cases found : pick table rows with
    | none => exact known
    | some r =>
      obtain ⟨rs,perm,ok⟩ := known
      exact ⟨contract table rs r,(perm.filter (· != r)).map _,
        local_map (fun s => (restrict_sublist table r s).subset) (local_sublist List.filter_sublist ok)⟩

theorem run_decides_has_order {table : CNF Nat} {rows : CNF Nat} (known : HasOrder table rows) :
    (run table rows).isSome = true := by
  have loop (n : Nat) : HasOrder table ((advance table)^[n] (trim table rows)) := by
    induction n with
    | zero => exact trim_has_order known
    | succ n ih => rw [Function.iterate_succ_apply']; exact advance_has_order ih
  let out := sweep table (trim table rows)
  have preserved : HasOrder table out := loop _
  have settled := sweep_terminal table (trim table rows)
  unfold run
  split
  · rfl
  · change (decideResidual out).isSome = true
    rcases settled with hasEmpty | noPick
    · change out.contains [] = true at hasEmpty
      simp only [decideResidual,hasEmpty,ite_true,Option.isSome_some]
    · rw [no_pick_empty preserved noPick]
      rfl

theorem attempt_decides_any_path_order {f : CNF Nat} {rs : CNF Nat}
    (perm : rs.Perm (ChoicePath.remaining f)) (ok : ordered (BinaryAffine.setup f).2 rs = true) :
    (attempt f).isSome = true := run_decides_has_order (has_order_of_permutation perm ok)

end CanonicalResidual.ProjectionWidth.ChoiceLeaf

#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.attempt_decides_any_path_order
