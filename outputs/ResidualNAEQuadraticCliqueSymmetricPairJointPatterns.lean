import ResidualNAEQuadraticCliqueSymmetricPairJointAlgebra

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint

open TernaryProfile (Spin)

set_option maxHeartbeats 850000

def patterns : Nat → List (List Spin)
  | 0 => [[]]
  | k+1 =>
    let ts := patterns k
    ts.map (0::·) ++ ts.map (1::·) ++ ts.map (2::·)

/-- The first nonzero sign is positive, or all signs are zero. -/
def representatives : Nat → List (List Spin)
  | 0 => [[]]
  | k+1 => (representatives k).map (0::·) ++ (patterns k).map (1::·)

theorem patterns_membership (k : Nat) (zs : List Spin) : zs ∈ patterns k ↔ zs.length = k := by
  induction k generalizing zs with
  | zero => simp [patterns]
  | succ k ih =>
    cases zs with
    | nil => simp [patterns]
    | cons s zs =>
      constructor
      · intro h
        simp only [patterns,List.mem_append,List.mem_map] at h
        rcases h with (⟨ts,h,eq⟩ | ⟨ts,h,eq⟩) | ⟨ts,h,eq⟩ <;>
          cases (List.cons.inj eq).2 <;> simp [(ih _).mp h]
      · intro h
        have seen : zs ∈ patterns k := (ih zs).mpr (by simpa using h)
        fin_cases s
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem seen))
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem seen))
        · exact List.mem_append_right _ (List.mem_map_of_mem seen)

theorem representatives_fit {k : Nat} {zs : List Spin} (h : zs ∈ representatives k) : zs.length = k := by
  induction k generalizing zs with
  | zero => simpa [representatives] using h
  | succ k ih =>
    simp only [representatives,List.mem_append,List.mem_map] at h
    rcases h with ⟨ts,h,rfl⟩ | ⟨ts,h,rfl⟩
    · simp [ih h]
    · simp [(patterns_membership ..).mp h]

theorem representatives_cover (zs : List Spin) :
    zs ∈ representatives zs.length ∨ zs.map TernaryProfile.flip ∈ representatives zs.length := by
  induction zs with
  | nil => exact .inl (by simp [representatives])
  | cons s zs ih =>
    fin_cases s
    · rcases ih with yes | flipped
      · exact .inl (List.mem_append_left _ (List.mem_map_of_mem yes))
      · exact .inr (List.mem_append_left _ (List.mem_map_of_mem flipped))
    · exact .inl (List.mem_append_right _ (List.mem_map_of_mem ((patterns_membership ..).mpr rfl)))
    · exact .inr (List.mem_append_right _ (List.mem_map_of_mem ((patterns_membership ..).mpr (List.length_map ..))))

theorem patterns_size (k : Nat) : (patterns k).length = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [patterns,ih,pow_succ]; omega

theorem representatives_size (k : Nat) : 2*(representatives k).length = 3^k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [representatives,List.length_append,List.length_map,patterns_size,pow_succ]
    omega

def configurations (maxPins n : Nat) : List (List Spin) :=
  ((List.range (maxPins+1)).map representatives).getD n []

theorem configurations_exact {maxPins n : Nat} (h : n ≤ maxPins) :
    configurations maxPins n = representatives n := by
  simp [configurations,List.getD_eq_getElem?_getD,Nat.lt_succ_of_le h]

theorem read_flip (a : Nat → Bool) (p : Key) : read (fun k => !a k) p = TernaryProfile.flip (read a p) := by
  cases h : a p.1 <;> cases j : a p.2 <;> norm_num [read,difference,TernaryProfile.flip,TernaryProfile.toSpin,h,j]

private theorem difference_flip (a : Nat → Bool) (p : Key) :
    difference (fun k => !a k) p = -difference a p := by
  cases h : a p.1 <;> cases j : a p.2 <;> norm_num [difference,h,j]

theorem defect_flip (es : List Coupling) (ps : List Key) (a : Nat → Bool) :
    defectEnergy es ps (fun k => !a k) = defectEnergy es ps a := by
  unfold defectEnergy
  congr 2
  · exact List.map_congr_left (fun p _ => by rw [difference_flip]; ring)
  · exact List.map_congr_left (fun p _ => by rw [difference_flip,difference_flip]; ring)

#print axioms representatives_cover
#print axioms representatives_size
#print axioms configurations_exact
#print axioms defect_flip

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint
