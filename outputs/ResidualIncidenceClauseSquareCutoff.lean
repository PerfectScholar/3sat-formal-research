import ResidualIncidenceClauseSquareObstruction

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

private theorem short_slot : ∀ a : Choice, (choiceIndex a).val < 2 → a.1 = false := by decide +kernel

theorem short_read {r : Clause Nat} {a : Choice} (small : r.length ≤ 2)
    (live : (slot r a).isSome = true) : a.1 = false := by
  cases h : slot r a with
  | none => simp [h] at live
  | some l => exact short_slot a ((List.getElem?_eq_some_iff.mp h).1.trans_le small)

private theorem tiny_merge : ∀ (p q : Mode) (a b c x y z : Bool),
    (median p (false,a) (false,b) (false,c),median q (false,x) (false,y) (false,z)) ∈
      [((false,a),(false,x)),((false,b),(false,y)),((false,c),(false,z))] := by decide +kernel

theorem tiny_relation (r : Relation) (p q : Mode)
    (limit : ∀ a b, (a,b) ∈ r → a.1 = false ∧ b.1 = false) :
    Compatible (fun a b => (a,b) ∈ r) p q := by
  rintro ⟨a₁,a⟩ ⟨b₁,b⟩ ⟨c₁,c⟩ ⟨x₁,x⟩ ⟨y₁,y⟩ ⟨z₁,z⟩ fa fb fc
  obtain ⟨rfl,rfl⟩ := limit _ _ fa
  obtain ⟨rfl,rfl⟩ := limit _ _ fb
  obtain ⟨rfl,rfl⟩ := limit _ _ fc
  rcases List.mem_cons.mp (tiny_merge p q a b c x y z) with first | tail
  · exact first ▸ fa
  · rcases List.mem_cons.mp tail with second | last
    · exact second ▸ fb
    · exact (List.mem_singleton.mp last) ▸ fc

private theorem entry_short {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    {e : Constraint} (seen : e ∈ (build f).2) {a b : Choice} (chosen : (a,b) ∈ e.2) :
    a.1 = false ∧ b.1 = false := by
  rcases List.mem_append.mp seen with bits | clauses
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp bits
    simp only [bitDomain,List.mem_cons,List.not_mem_nil,or_false] at chosen
    rcases chosen with h | h
    all_goals
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨rfl,rfl⟩
  · obtain ⟨q,hq,atQ⟩ := List.mem_flatMap.mp clauses
    have row : q.1 ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq)
    have small := width q.1 row
    rcases List.mem_cons.mp atQ with rfl | spokeEdge
    · obtain ⟨z,hz,same⟩ := List.mem_map.mp chosen
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      have low := short_read small (List.mem_filter.mp hz).2
      exact ⟨low,low⟩
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp spokeEdge
      have holds := (List.mem_filter.mp chosen).2
      have allowed := Bool.and_eq_true_iff.mp holds
      cases read : slot q.1 a with
      | none => simp [Incidence.allowed,read] at holds
      | some l =>
        exact ⟨short_read small (by simp [read]),by simpa using allowed.1⟩

theorem all_modes_for_width_two {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (w : Nat → Mode) :
    IsRecoding (build f) w := by
  intro i _ j _ a b c x y z fa fb fc
  apply relation_condition.mpr
  intro e he same
  have compat := tiny_relation e.2 (w i) (w j) (fun _ _ h => entry_short width he h)
  exact compat a b c x y z (relation_condition.mp fa e he same)
    (relation_condition.mp fb e he same) (relation_condition.mp fc e he same)

theorem clean_recoding_iff_width_two {f : CNF Nat}
    (width : ∀ r ∈ f, r.length ≤ 3)
    (clean : ∀ r ∈ f, r.length = 3 → (r.map Prod.fst).Nodup) :
    (∃ w, IsRecoding (build f) w) ↔ ∀ r ∈ f, r.length ≤ 2 := by
  constructor
  · intro modes r hr
    have cap := width r hr
    by_contra exceed
    have three : r.length = 3 := by omega
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hr
    have row : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr read
    exact no_recoding_at_ternary row three (clean r hr three) modes
  · intro bounded
    exact ⟨fun _ => 0,all_modes_for_width_two bounded _⟩

theorem clean_decision_iff_width_two {f : CNF Nat}
    (width : ∀ r ∈ f, r.length ≤ 3)
    (clean : ∀ r ∈ f, r.length = 3 → (r.map Prod.fst).Nodup) :
    (solveSquareInput (build f)).isSome = true ↔ ∀ r ∈ f, r.length ≤ 2 :=
  (solve_squared_defined _).trans (clean_recoding_iff_width_two width clean)

private theorem local_entry_count {q : Clause Nat × Nat} (width : q.1.length ≤ 3) :
    (constraints q).length ≤ 4 := by
  have sub := (List.dedup_sublist (q.1.map Prod.fst)).length_le
  have limit : (localVars q.1).length ≤ 3 :=
    sub.trans (by simpa only [List.length_map] using width)
  simp only [constraints,List.length_cons,List.length_map]
  omega

theorem entry_count (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    (build f).2.length ≤ f.vars.dedup.length + 4*f.length := by
  have count (rs : List (Clause Nat × Nat)) (small : ∀ q ∈ rs, q.1.length ≤ 3) :
      (rs.flatMap constraints).length ≤ 4*rs.length := by
    induction rs with
    | nil => simp
    | cons q tail ih =>
      have head := local_entry_count (small q List.mem_cons_self)
      have next := ih (fun r hr => small r (List.mem_cons_of_mem _ hr))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  have ready : ∀ q ∈ f.zipIdx, q.1.length ≤ 3 := fun q h =>
    width q.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h))
  simpa only [build,List.length_append,List.length_map,List.length_zipIdx] using
    Nat.add_le_add_left (count _ ready) f.vars.dedup.length

#print axioms all_modes_for_width_two
#print axioms clean_recoding_iff_width_two
#print axioms clean_decision_iff_width_two
#print axioms entry_count

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence
