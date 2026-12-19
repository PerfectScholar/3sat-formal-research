import ResidualSemanticSupportPrivateWitnessLargeExact

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large.Controls

open Cslib.Logic.PL
open TwoTerminal (Names localRows)
open PairProjectionSupport (masks)

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

private theorem guarded_keys_binary {req : TableInput}
    (rows : ∀ r ∈ req.1,r.length ≤ 2 ∨
      ∃ (l : Literal Nat) (tail : Clause Nat), r = l :: tail ∧ l.1 ∉ req.2.2 ∧ tail.length ≤ 2)
    {g : CNF Nat} (used : g ∈ keys req) : binary g = true := by
  obtain ⟨word,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  apply List.all_eq_true.mpr
  intro r hr
  apply decide_eq_true
  obtain ⟨row,listed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  rcases rows row (List.mem_filter.mp listed).1 with few | ⟨head,tail,rfl,off,small⟩
  · exact (List.length_filter_le _ _).trans few
  · have h : req.2.2.contains head.1 = false := by simpa using off
    rw [List.filter_cons,h]
    exact (List.length_filter_le _ _).trans small

def links (n : Nat) : CNF Nat :=
  (List.range n).flatMap (fun i => [[(2,false),(i+3,true)],[(2,true),(i+3,false)]])

def switched (n : Nat) : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(0,false),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,false),(2,false)]] ++ links n

def core (n : Nat) : Names := 1 :: 2 :: (List.range n).map (· + 3)
def region (n : Nat) : Region := ([0],core n)

theorem core_size (n : Nat) : (core n).length = n + 2 := by simp [core]

theorem arbitrarily_large_cache (n : Nat) :
    (make 0 (localRows (switched n) (core n),region n)).isSome = true := by
  apply make_total_for_keys
  intro g used
  exact Or.inl (guarded_keys_binary (req := (localRows (switched n) (core n),region n)) (fun r hr => by
    have live : r ∈ switched n := (List.mem_filter.mp hr).1
    rcases List.mem_append.mp live with h | h
    · have off : 0 ∉ core n := by
        intro hm
        have later : 0 ∈ (List.range n).map (· + 3) := by simp [core] at hm
        obtain ⟨i,_,hi⟩ := List.mem_map.mp later
        omega
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      all_goals exact Or.inr ⟨_,_,rfl,off,by decide⟩
    · obtain ⟨_,_,seen⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with rfl | rfl <;> exact Or.inl (by simp)) used)

def common (n : Nat) : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(0,true),(1,true),(2,true)]] ++ links n

theorem same_phase_key :
    (keys (localRows (common 4) (core 4),region 4)).length = 1 ∧
    (orient (keys (localRows (common 4) (core 4),region 4)).flatten).isSome = true := by
  decide +kernel

def wideCommon (n : Nat) : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(0,false),(1,false),(2,true)],[(0,true),(1,true),(2,false)]] ++ links n

theorem shared_mask_for_wide_keys :
    let req : TableInput := (localRows (wideCommon 2) (core 2),region 2)
    (keys req).length = 2 ∧ (keys req).all (fun g => !binary g) = true ∧
      (orient (keys req).flatten).isSome = true ∧ (make 0 req).isSome = true := by
  decide +kernel

theorem incompatible_masks :
    (keys (localRows (switched 4) (core 4),region 4)).length = 2 ∧
    orient (keys (localRows (switched 4) (core 4),region 4)).flatten = none := by
  decide +kernel

def frustrated : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,false),(2,true),(3,true)],
   [(1,true),(2,false),(3,true)],[(1,false),(2,false),(3,true)]]

theorem unknown_separate_from_unsat :
    localQuery 0 frustrated = none ∧ frustrated.eval ([3] : Names).contains = true ∧
    localQuery 0 [[(3,true)],[(3,false)]] = some none := by
  decide +kernel

theorem prior_cap_zero_has_no_region (f : CNF Nat) : first 0 f = none := by
  cases h : first 0 f with
  | none => rfl
  | some q =>
    obtain ⟨live,cap,_,_⟩ := layout_exact.mp (first_exact h).2.2.2
    exact (live (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero cap))).elim

theorem source_scan_from_cnf :
    ((reduce 0 (switched 4)).map (fun p => (p.2.1.2.1,p.2.1.2.2.length,p.1))) =
      some ([0],6,[]) := by decide +kernel

theorem lifted_original :
    ((explore 0 (switched 4)).bind (fun p => lift p [])).any
      (fun a => (switched 4).eval a.contains) = true := by decide +kernel

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large.Controls
