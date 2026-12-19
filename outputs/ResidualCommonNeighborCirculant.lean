import ResidualCommonNeighborBinary

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL

set_option maxRecDepth 23000
set_option maxHeartbeats 14000000

private def indices : Finset Nat := {0,1,2,4,5,6}

private def around (n u d : Nat) : Nat := (u+(n-3)+d)%n

private theorem index_cases {d : Nat} (used : d ∈ indices) :
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by simp [indices] at used ⊢; exact used

private theorem index_le {d : Nat} (used : d ∈ indices) : d ≤ 6 := by
  have h := index_cases used
  omega

private theorem around_inj {n u a b : Nat} (ha : a < n) (hb : b < n)
    (eq : around n u a = around n u b) : a = b := by
  have rel : u+(n-3)+a ≡ u+(n-3)+b [MOD n] := eq
  have cancel := Nat.ModEq.add_left_cancel' (u+(n-3)) rel
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using cancel

private theorem around_forward {n u k : Nat} (wide : 14 ≤ n) :
    around n u (3+k) = (u+k)%n := by
  unfold around
  rw [show u+(n-3)+(3+k) = (u+k)+n by omega,Nat.add_mod_right]

private theorem around_add (n u k d : Nat) :
    around n ((u+k)%n) d = around n u (k+d) := by
  unfold around
  rw [Nat.add_assoc ((u+k)%n),Nat.mod_add_mod]
  congr 1
  omega

private theorem around_add_back {n u d : Nat} (wide : 14 ≤ n) (hu : u < n) (hd : d ≤ 3) :
    (around n u d+(3-d))%n = u := by
  unfold around
  rw [Nat.mod_add_mod,show u+(n-3)+d+(3-d) = u+n by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt hu]

private theorem root_has_span {n i : Nat} (hi : i < n) :
    signed true (span n i) ∈ circulant n := by
  simpa [circulant,trim] using (positive_row (pins := []) hi)

private theorem forward_adjacent {n u k : Nat} (wide : 14 ≤ n) (hu : u < n)
    (lo : 1 ≤ k) (cap : k ≤ 3) : adjacent (circulant n) u ((u+k)%n) = true := by
  have distinct : u ≠ (u+k)%n := by
    intro eq
    have h : around n u 3 = around n u (3+k) := by
      have start : around n u 3 = u := by
        simpa [Nat.mod_eq_of_lt hu] using (around_forward (u := u) (k := 0) wide)
      exact start.trans (eq.trans (around_forward wide).symm)
    have same := around_inj (by omega : 3<n) (by omega : 3+k<n) h
    omega
  apply adjacent_iff.mpr
  refine ⟨distinct,?_⟩
  have options : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases options with rfl | rfl | rfl
  · exact ⟨_,root_has_span hu,⟨true,mem_signed.mpr ⟨span_seed hu,rfl⟩⟩,
      ⟨true,mem_signed.mpr ⟨mem_span.mpr ⟨1,by decide,rfl⟩,rfl⟩⟩⟩
  · let i := back n u 1
    have h : (i+1)%n = u := back_position (by omega) hu (by decide)
    have modEq : i+1 ≡ u [MOD n] := h.trans (Nat.mod_eq_of_lt hu).symm
    have other := modEq.add_right 2
    change (i+1+2)%n = (u+2)%n at other
    rw [Nat.add_assoc] at other
    exact ⟨_,root_has_span (Nat.mod_lt _ (by omega : 0<n)),
      ⟨true,mem_signed.mpr ⟨mem_span.mpr ⟨1,by decide,h⟩,rfl⟩⟩,
      ⟨true,mem_signed.mpr ⟨mem_span.mpr ⟨3,by decide,other⟩,rfl⟩⟩⟩
  · exact ⟨_,root_has_span hu,⟨true,mem_signed.mpr ⟨span_seed hu,rfl⟩⟩,
      ⟨true,mem_signed.mpr ⟨mem_span.mpr ⟨3,by decide,rfl⟩,rfl⟩⟩⟩

private theorem circular_neighbor_iff {n u v : Nat} (wide : 14 ≤ n) (hu : u < n) :
    adjacent (circulant n) u v = true ↔ v ∈ indices.image (around n u) := by
  constructor
  · intro edge
    obtain ⟨different,r,hr,⟨b,ub⟩,⟨c,vc⟩⟩ := adjacent_iff.mp edge
    have together : ∃ i < n, u ∈ span n i ∧ v ∈ span n i := by
      rcases cofactor_rows hr with ⟨i,hi,rfl⟩ | ⟨i,hi,_,rfl⟩
      · exact ⟨i,hi,(mem_trim.mp (mem_signed.mp ub).1).1,(mem_trim.mp (mem_signed.mp vc).1).1⟩
      · exact ⟨i,hi,(mem_signed.mp ub).1,(mem_signed.mp vc).1⟩
    obtain ⟨i,_,first,second⟩ := together
    obtain ⟨p,hp,mp⟩ := mem_span.mp first
    obtain ⟨q,hq,mq⟩ := mem_span.mp second
    have hp3 := offset_le hp
    have hq3 := offset_le hq
    have ne : p ≠ q := fun eq => different (mp.symm.trans (eq ▸ mq))
    by_cases forward : p < q
    · have diff : 3+(q-p) ∈ indices := by
        have a : q-p = 1 ∨ q-p = 2 ∨ q-p = 3 := by omega
        rcases a with a | a | a <;> rw [a] <;> decide
      refine Finset.mem_image.mpr ⟨3+(q-p),diff,?_⟩
      rw [around_forward wide,← mp,Nat.mod_add_mod,show i+p+(q-p)=i+q by omega,mq]
    · have diff : 3-(p-q) ∈ indices := by
        have a : p-q = 1 ∨ p-q = 2 ∨ p-q = 3 := by omega
        rcases a with a | a | a <;> rw [a] <;> decide
      refine Finset.mem_image.mpr ⟨3-(p-q),diff,?_⟩
      rw [← mp,← mq]
      unfold around
      rw [Nat.add_assoc ((i+p)%n),Nat.mod_add_mod,show i+p+(n-3+(3-(p-q))) = (i+q)+n by omega,
        Nat.add_mod_right]
  · rintro member
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp member
    by_cases b : d ≤ 2
    · have small : around n u d < n := Nat.mod_lt _ (by omega)
      rw [adjacent_symmetric]
      have back := forward_adjacent wide small (k := 3-d) (by omega) (by omega)
      rwa [around_add_back wide hu (by omega)] at back
    · have notThree : d ≠ 3 := by
        intro eq
        subst d
        simp [indices] at hd
      rw [show d = 3+(d-3) by omega,around_forward wide]
      exact forward_adjacent wide hu (by omega) (by have le := index_le hd; omega)

private theorem intersection_shift_card {n u k : Nat} (wide : 14 ≤ n) (cap : k ≤ 3) :
    ((indices.image (around n u)) ∩ (indices.image (around n ((u+k)%n)))).card =
      (indices ∩ indices.image (k+·)).card := by
  have shifted : indices.image (around n ((u+k)%n)) =
      (indices.image (k+·)).image (around n u) := by
    rw [Finset.image_image]
    congr 1
    funext d
    exact around_add n u k d
  have same : (indices.image (around n u)) ∩ (indices.image (k+·)).image (around n u) =
      (indices ∩ indices.image (k+·)).image (around n u) := by
    ext v
    simp only [Finset.mem_inter,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,hi,eq⟩,⟨j,⟨d,hd,rfl⟩,eq'⟩⟩
      have siz := index_le hi
      have siz' := index_le hd
      have ij := around_inj (by omega : i < n) (by omega : k+d < n) (eq.trans eq'.symm)
      exact ⟨i,⟨hi,d,hd,ij.symm⟩,eq⟩
    · rintro ⟨i,⟨hi,source⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,⟨i,source,rfl⟩⟩
  rw [shifted,same]
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  have il := index_le (Finset.mem_inter.mp hi).1
  have jl := index_le (Finset.mem_inter.mp hj).1
  exact around_inj (by omega) (by omega) eq

theorem circular_forward_score {n u k : Nat} (wide : 14 ≤ n) (hu : u < n)
    (lo : 1 ≤ k) (cap : k ≤ 3) : score (circulant n) u ((u+k)%n) = 5-k := by
  let v := (u+k)%n
  have hv : v < n := Nat.mod_lt _ (by omega)
  have nd : (common (circulant n) u v).Nodup := (CNF.nodup_distinctVars (circulant n)).filter (fun w =>
    adjacent (circulant n) u w && adjacent (circulant n) v w)
  have setEq : (common (circulant n) u v).toFinset =
      indices.image (around n u) ∩ indices.image (around n v) := by
    ext w
    simp only [List.mem_toFinset,common,List.mem_filter,Bool.and_eq_true,Finset.mem_inter,
      circular_neighbor_iff wide hu,circular_neighbor_iff wide hv]
    constructor
    · exact fun h => h.2
    · intro h
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h.1
      exact ⟨cofactor_vars.mpr ⟨Nat.mod_lt _ (by omega),List.not_mem_nil⟩,h⟩
  change (common (circulant n) u v).length = _
  rw [← List.toFinset_card_of_nodup nd,setEq,
    show (indices.image (around n u) ∩ indices.image (around n v)).card =
      (indices ∩ indices.image (k+·)).card from intersection_shift_card wide cap]
  interval_cases k <;> decide

#print axioms circular_forward_score

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
