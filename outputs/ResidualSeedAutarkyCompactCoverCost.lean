import ResidualSeedAutarkyCompactCoverSearch

namespace CanonicalResidual.SeedAutarky.Compact.Paired.CoverSearch

open Cslib.Logic.PL

set_option maxHeartbeats 2300000

/-- Count a visited alternative once and stop at the first successful alternative. -/
def untilFound (next : Nat → Option (List Nat)) (cost : Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => cost v + if (next v).isSome then 0 else untilFound next cost vs

private theorem untilFound_le_sum (next : Nat → Option (List Nat)) (cost : Nat → Nat) (vs : List Nat) :
    untilFound next cost vs ≤ (vs.map cost).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [untilFound,List.map_cons,List.sum_cons]
    split
    · exact Nat.le_add_right _ _
    · exact Nat.add_le_add_left ih _

/-- Number of search nodes visited, including failed and terminal nodes. -/
def searchWork (g : CNF Nat) : Nat → CNF Nat → Nat
  | _, [] => 1
  | 0, _ :: _ => 1
  | k+1, r :: rs => 1 + untilFound
      (fun v => search g k (remaining v (r :: rs)))
      (fun v => searchWork g k (remaining v (r :: rs))) (choices g r)

def treeBound : Nat → Nat
  | 0 => 1
  | k+1 => 1 + 3 * treeBound k

theorem treeBound_exact (k : Nat) : 2 * treeBound k + 1 = 3^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [treeBound,pow_succ]
    omega

private theorem treeBound_positive (k : Nat) : 0 < treeBound k := by
  cases k with
  | zero => decide
  | succ k => simp [treeBound]

theorem searchWork_le (g p : CNF Nat) (k : Nat) (width : ∀ r ∈ p, r.length ≤ 3) :
    searchWork g k p ≤ treeBound k := by
  induction k generalizing p with
  | zero => cases p <;> rfl
  | succ k ih =>
    cases p with
    | nil => exact treeBound_positive _
    | cons r rs =>
      let tried := choices g r
      let next (v : Nat) := search g k (remaining v (r :: rs))
      let cost (v : Nat) := searchWork g k (remaining v (r :: rs))
      have each (v : Nat) : cost v ≤ treeBound k :=
        ih _ (fun q hq => width q (List.mem_filter.mp hq).1)
      have sum : (tried.map cost).sum ≤ (tried.map (fun _ => treeBound k)).sum :=
        List.sum_le_sum (fun v _ => each v)
      rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul] at sum
      have size : tried.length ≤ 3 := choices_le.trans (width r List.mem_cons_self)
      have visits := ((untilFound_le_sum next cost tried).trans sum).trans
        (Nat.mul_le_mul_right (treeBound k) size)
      exact Nat.add_le_add_left visits 1

def leastWork (g p : CNF Nat) : Nat → Nat
  | 0 => searchWork g 0 p
  | k+1 => leastWork g p k + if (least g p k).isSome then 0 else searchWork g (k+1) p

def deepBound : Nat → Nat
  | 0 => 1
  | k+1 => deepBound k + treeBound (k+1)

theorem leastWork_le (g p : CNF Nat) (k : Nat) (width : ∀ r ∈ p, r.length ≤ 3) :
    leastWork g p k ≤ deepBound k := by
  induction k with
  | zero => exact searchWork_le g p 0 width
  | succ k ih =>
    rw [leastWork,deepBound]
    split
    · exact ih.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add ih (searchWork_le g p (k+1) width)

theorem deepBound_lt (k : Nat) : deepBound k < 3^(k+1) := by
  have ratio (n : Nat) : 2 * deepBound n ≤ 3 * treeBound n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [deepBound,treeBound]
      omega
  have exactCount := treeBound_exact k
  have relative := ratio k
  omega

theorem leastWork_nodes (g p : CNF Nat) (k : Nat) (width : ∀ r ∈ p, r.length ≤ 3) :
    leastWork g p k < 3^(k+1) :=
  (leastWork_le g p k width).trans_lt (deepBound_lt k)

theorem capTwo_recognition (g : CNF Nat) (width : widthThree g = true) :
    leastWork g (wideRows g) 2 ≤ 18 := by
  have shape : ∀ r ∈ g, r.length ≤ 3 := by simpa [widthThree,List.all_eq_true] using width
  exact leastWork_le g (wideRows g) 2 (fun r hr => shape r (List.mem_filter.mp hr).1)

/-- Rows with pairwise disjoint hit sets require separate names in any cut. -/
theorem disjointRows_lower {rows : CNF Nat} {cut : List Nat}
    (disjoint : rows.Pairwise fun r q => ∀ v, hits v r = true → hits v q = false)
    (covered : ∀ r ∈ rows, ∃ v ∈ cut, hits v r = true) :
    rows.length ≤ cut.length := by
  induction rows generalizing cut with
  | nil => simp
  | cons r rest ih =>
    obtain ⟨v,used,hit⟩ := covered r List.mem_cons_self
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp disjoint
    have remainingCover : ∀ q ∈ rest, ∃ w ∈ cut.erase v, hits w q = true := by
      intro q hq
      obtain ⟨w,picked,yes⟩ := covered q (List.mem_cons_of_mem _ hq)
      have unequal : w ≠ v := by
        intro eq
        subst w
        have miss := apart q hq v hit
        simp [miss] at yes
      exact ⟨w,(List.mem_erase_of_ne unequal).mpr picked,yes⟩
    have fewer := ih tail remainingCover
    rw [List.length_erase_of_mem used] at fewer
    have positive : 0 < cut.length := List.length_pos_of_mem used
    simp only [List.length_cons]
    omega

/-- The lower bound applies to this kind of cut, including its exact slice count if it is used. -/
theorem disjointRows_slice_lower {g p rows : CNF Nat} {cap : Nat} {cut : List Nat}
    (subset : rows ⊆ p)
    (disjoint : rows.Pairwise fun r q => ∀ v, hits v r = true → hits v q = false)
    (found : least g p cap = some cut) :
    rows.length ≤ cut.length ∧ 3^rows.length ≤ (coverSlices g cut).length := by
  have lower := disjointRows_lower disjoint (fun r hr => (least_sound found).1.2 r (subset hr))
  exact ⟨lower,by rw [coverSlices_length]; exact Nat.pow_le_pow_right (by decide) lower⟩

#print axioms capTwo_recognition
#print axioms disjointRows_slice_lower
#print axioms treeBound_exact
#print axioms searchWork_le
#print axioms leastWork_nodes

end CanonicalResidual.SeedAutarky.Compact.Paired.CoverSearch
