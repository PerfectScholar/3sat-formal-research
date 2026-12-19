import ResidualConditionalHornFactoredBlockers

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored

open Cslib.Logic.PL

set_option maxRecDepth 19500
set_option maxHeartbeats 2700000

private theorem tail_negative {r : Row} (horn : r.IsHorn) {l : Lit} (used : l ∈ (path r).tail) :
    l.2 = false := by
  have inNeg : l ∈ (r.filter (fun l => !l.2)).reverse := by
    have size : (r.filter Prod.snd).length ≤ 1 := horn
    cases pos : r.filter Prod.snd with
    | nil =>
      have inTail : l ∈ ((r.filter (fun l => !l.2)).reverse).tail := by simpa [path,pos] using used
      exact (List.tail_sublist _).subset inTail
    | cons a rest =>
      have empty : rest = [] := by
        rw [pos] at size
        exact List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
      simpa [path,pos,empty] using used
  have sign := (List.mem_filter.mp (List.mem_reverse.mp inNeg)).2
  exact Bool.eq_false_iff.mpr (fun h => by simp [h] at sign)

private theorem negative_key {f : Rows} (horn : f.IsHorn) {q : Row} (used : q ∈ table f) :
    ∀ l ∈ q,l.2 = false := by
  obtain ⟨r,hr,_,present⟩ := table_entries.mp used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
  intro l hl
  have shifted : (path r).drop (i+1) = (path r).tail.drop i := by
    rw [← List.drop_one, List.drop_drop,Nat.add_comm]
  exact tail_negative (horn r hr) ((List.drop_sublist i _).subset (shifted ▸ hl))

private theorem relabel_horn {r : Row} (horn : r.IsHorn) : (r.relabel external).IsHorn := by
  simpa [Clause.IsHorn,Clause.relabel,List.filter_map,Function.comp_def] using horn

private theorem rule_horn {f : Rows} (horn : f.IsHorn) {q : Row} (used : q ∈ table f) :
    (rule (table f) q).IsHorn := by
  have neg := negative_key horn used
  by_cases small : q.length ≤ 2
  · have empty : q.filter Prod.snd = [] := List.filter_eq_nil_iff.mpr (by
      intro l hl
      simp [neg l hl])
    simp [rule,small,Clause.IsHorn,Clause.relabel,List.filter_map,Function.comp_def,empty]
  · cases q with
    | nil => simp at small
    | cons x rest =>
      have sign := neg x List.mem_cons_self
      rw [rule,ite_eq_right small]
      simp [Clause.IsHorn,extLit,sign]

private theorem top_horn (t : List Row) {r : Row} (horn : r.IsHorn) : (top t r).IsHorn := by
  by_cases wide : 3 < r.length
  · rw [top,ite_eq_left wide]
    generalize (path r).headD (0,false) = l
    rcases l with ⟨v,b⟩
    cases b <;> simp [Clause.IsHorn,extLit]
  · simpa [top,wide] using relabel_horn horn

theorem pack_horn {f : Rows} (horn : f.IsHorn) : (pack f).IsHorn := by
  intro r used
  rcases List.mem_append.mp used with gateRow | terminal
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp gateRow
    exact rule_horn horn hq
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp terminal
    exact top_horn _ (horn q hq)

#print axioms pack_horn

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored
