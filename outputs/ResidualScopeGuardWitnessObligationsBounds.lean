import ResidualScopeGuardWitnessObligations

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations

open Cslib.Logic.PL
open CanonicalResidual.PairProjection (disjoin disjoin_length)
open GuardImplicationTable (vertices vertices_size)

set_option maxHeartbeats 1000000

def quota (p : Input) : Nat := 2 * p.1.numVars + 1

private theorem menu_bound (p : Input) (l : Literal Nat) : (menu (context p) l).length ≤ quota p := by
  unfold menu
  split
  · split
    · simp [quota]
    · simp only [List.length_map]
      have bounded := (List.length_filter_le (reach (context p) l.1) (exterior p)).trans
        (List.length_filter_le (fun l : Literal Nat => !p.2.contains l.1) (vertices p.1))
      rw [vertices_size] at bounded
      change ((exterior p).filter (reach (context p) l.1)).length ≤ 2 * p.1.numVars + 1
      omega
  · simp [quota]

private theorem menu_shape {p : Input} {l : Literal Nat} {d : Clause Nat}
    (hd : d ∈ menu (context p) l) : d.length ≤ 1 ∧ ∀ u ∈ d, u.1 ∉ p.2 := by
  unfold menu at hd
  by_cases inside : l.1 ∈ p.2
  · have yes : (context p).1.1.contains l.1 = true := List.contains_iff_mem.mpr inside
    rw [ite_eq_left yes] at hd
    split at hd
    · obtain rfl := List.mem_singleton.mp hd
      simp
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      exact ⟨by simp,fun v hv => (List.mem_singleton.mp hv).symm ▸ ((exits_iff p l.1 u).mp hu).2.1⟩
  · have no : (context p).1.1.contains l.1 ≠ true := fun yes => inside (List.contains_iff_mem.mp yes)
    rw [ite_eq_right no] at hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨by simp,fun u hu => (List.mem_singleton.mp hu).symm ▸ inside⟩

private theorem disjoin_shape {hs : List Nat} {f g : CNF Nat} {u v : Nat}
    (left : ∀ d ∈ f, d.length ≤ u ∧ ∀ x ∈ d, x.1 ∉ hs)
    (right : ∀ d ∈ g, d.length ≤ v ∧ ∀ x ∈ d, x.1 ∉ hs) {d : Clause Nat} (used : d ∈ disjoin f g) :
    d.length ≤ u + v ∧ ∀ x ∈ d, x.1 ∉ hs := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp used
  obtain ⟨s,hs',rfl⟩ := List.mem_map.mp h
  refine ⟨by simpa only [List.length_append] using Nat.add_le_add (left r hr).1 (right s hs').1,?_⟩
  intro x hx
  exact (List.mem_append.mp hx).elim ((left r hr).2 x) ((right s hs').2 x)

theorem expand_shape {p : Input} {r d : Clause Nat} (hr : d ∈ expand (context p) r) :
    d.length ≤ r.length ∧ ∀ l ∈ d, l.1 ∉ p.2 := by
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨n,tail⟩⟩⟩
  · have h : d ∈ ([[]] : CNF Nat) := hr
    obtain rfl := List.mem_singleton.mp h
    simp
  · exact menu_shape hr
  · exact disjoin_shape (fun _ => menu_shape) (fun _ => menu_shape) hr
  · have hit : d ∈ disjoin (menu (context p) l) (disjoin (menu (context p) m) (menu (context p) n)) := hr
    obtain ⟨len,off⟩ := disjoin_shape (fun _ => menu_shape) (fun _ => disjoin_shape
      (fun _ => menu_shape) (fun _ => menu_shape)) hit
    refine ⟨?_,off⟩
    simp only [List.length_cons]
    omega

theorem expand_bound (p : Input) (r : Clause Nat) : (expand (context p) r).length ≤ (quota p)^3 := by
  have one : 1 ≤ quota p := by simp [quota]
  have more (x : Literal Nat) := menu_bound p x
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨n,tail⟩⟩⟩
  · exact Nat.one_le_pow _ _ one
  · exact (more l).trans (Nat.le_self_pow (by decide) _)
  · change (disjoin (menu (context p) l) (menu (context p) m)).length ≤ _
    rw [disjoin_length]
    calc
      _ ≤ quota p * quota p := Nat.mul_le_mul (more l) (more m)
      _ = quota p ^ 2 := (pow_two _).symm
      _ ≤ quota p ^ 3 := by
        rw [show quota p ^ 3 = quota p ^ 2 * quota p from pow_succ _ 2]
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((quota p)^2) one
  · change (disjoin (menu (context p) l) (disjoin (menu (context p) m) (menu (context p) n))).length ≤ _
    rw [disjoin_length,disjoin_length]
    simpa [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul (more l) (Nat.mul_le_mul (more m) (more n))

theorem emit_bound (p : Input) : (emit (context p,p.1)).length ≤ p.1.length * (quota p)^3 := by
  have count (f : CNF Nat) : (f.flatMap (expand (context p))).length ≤ f.length * (quota p)^3 := by
    induction f with
    | nil => simp
    | cons r rest ih =>
      simpa [List.flatMap_cons,Nat.add_mul,Nat.add_comm] using Nat.add_le_add (expand_bound p r) ih
  exact (count _).trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))

theorem project_shape {p : Input} {g : CNF Nat} (answer : project p = some g) :
    (∀ d ∈ g, d.length ≤ 3) ∧ (∀ v ∈ g.vars, v ∉ p.2) ∧ g.length ≤ p.1.length * (quota p)^3 := by
  unfold project finish at answer
  split at answer
  · rename_i good
    cases answer
    have narrow := (Bool.and_eq_true_iff.mp good).1
    have shape (d : Clause Nat) (hd : d ∈ emit (context p,p.1)) : d.length ≤ 3 ∧ ∀ l ∈ d, l.1 ∉ p.2 := by
      obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hd
      have bound : r.length ≤ 3 := of_decide_eq_true (List.all_eq_true.mp narrow _ (List.mem_filter.mp hr).1)
      obtain ⟨len,off⟩ := expand_shape used
      exact ⟨len.trans bound,off⟩
    exact ⟨fun d hd => (shape d hd).1,fun v seen => by
      obtain ⟨d,hd,b,lit⟩ := CNF.mem_vars.mp seen
      exact (shape d hd).2 (v,b) lit,emit_bound p⟩
  · simp at answer

theorem binary_path {p : Input} {v : Nat} {l : Literal Nat}
    (row : [(v,false),l] ∈ p.1) : reach (context p) v l = true := by
  apply (reachable_iff p v l).mpr
  refine Relation.ReflTransGen.single ⟨_,List.mem_filter.mpr ⟨row,by simp⟩,?_,by simp,?_⟩
  · exact List.mem_cons_self
  intro other seen
  simpa [Std.Sat.Literal.negate] using seen

theorem check_of_link {p : Input} {v : Nat} {l : Literal Nat} {r : Clause Nat}
    (binary : [(v,false),l] ∈ p.1) (inside : v ∈ p.2) (usable : l.1 ∉ p.2 ∨ l.2 = true)
    (first : (v,false) ∈ r) (second : l ∈ r) : check (context p) r = true := by
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.any_eq_true.mpr
  refine ⟨(v,false),first,Bool.and_eq_true_iff.mpr ⟨by simp [backward,context,inside],Bool.or_eq_true_iff.mpr (.inr ?_)⟩⟩
  apply List.any_eq_true.mpr
  refine ⟨l,second,Bool.and_eq_true_iff.mpr ⟨?_,binary_path binary⟩⟩
  rcases usable with off | yes
  · simp [backward,context,off]
  · simp [backward,yes]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations
