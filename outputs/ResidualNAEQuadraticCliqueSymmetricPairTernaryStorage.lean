import ResidualNAEQuadraticCliqueSymmetricPairTernaryWidth

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile

open Cslib Turing.MultiTapeTM

set_option maxHeartbeats 230000

abbrev encTable := encPair encIntBin
  (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin)))
abbrev encFactor := encPair encKey encTable
abbrev encState := encPair encIntBin (encList encFactor)

def storageCap (n : Nat) : Nat := 2*(12*n+3)+1 + (3*n)*(2*(1000*n+250)+1)

private def tableMass (t : Table) : Nat :=
  t.1.natAbs+t.2.1.natAbs+t.2.2.1.natAbs+t.2.2.2.1.natAbs+t.2.2.2.2.natAbs

private def rowsMass (rs : List Factor) : Nat := (rs.map fun r => tableMass r.2).sum
private def mass (s : State) : Nat := s.1.natAbs + rowsMass s.2

private theorem cost_mass (r : Factor) (a : Assignment) : (cost a r).natAbs ≤ tableMass r.2 := by
  unfold cost value tableMass
  split_ifs <;> omega

private theorem total_mass (rs : List Factor) (a : Assignment) : (total rs a).natAbs ≤ rowsMass rs := by
  induction rs with
  | nil => simp [total,rowsMass]
  | cons r rs ih =>
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (cost_mass r a) ih)

private theorem local_mass (rs : List Factor) (p x y : Nat) (u v : Spin) :
    (localMinimum rs p x y u v).natAbs ≤ rowsMass rs := by
  obtain ⟨z,h⟩ := minimum_attained (fun z => total rs (pinned p x y z u v))
  have h' : total rs (pinned p x y z u v) = localMinimum rs p x y u v := h
  rw [← h']
  exact total_mass ..

private theorem profile_mass (rs : List Factor) (p x y : Nat) :
    tableMass (profile rs p x y) ≤ 5*rowsMass rs := by
  have h00 := local_mass rs p x y 0 0
  have h01 := local_mass rs p x y 0 1
  have h10 := local_mass rs p x y 1 0
  have h11 := local_mass rs p x y 1 1
  have h12 := local_mass rs p x y 1 2
  dsimp [tableMass,profile,sample]
  omega

private theorem mass_split (rs : List Factor) (p : Nat) :
    rowsMass rs = rowsMass (incident rs p) + rowsMass (outside rs p) := by
  simpa only [rowsMass,incident,outside,List.map_append,List.sum_append] using
    (((List.filter_append_perm (touches p) rs).map (fun r => tableMass r.2)).sum_eq).symm

private theorem eliminate_mass {s r : State} {p : Nat} (h : eliminate s p = some r) :
    mass r ≤ 8*mass s := by
  have eq := mass_split s.2 p
  rcases eliminate_shape h with ⟨_,rfl⟩ | ⟨x,y,_,_,rfl⟩
  · have w := (Int.natAbs_add_le s.1 _).trans
      (Nat.add_le_add_left (local_mass (incident s.2 p) p p p 0 0) s.1.natAbs)
    dsimp [mass]
    omega
  · have w := profile_mass (incident s.2 p) p x y
    change s.1.natAbs + (tableMass (profile (incident s.2 p) p x y) + rowsMass (outside s.2 p))
      ≤ 8*(s.1.natAbs + rowsMass s.2)
    omega

private theorem eliminate_count {s r : State} {p : Nat} (h : eliminate s p = some r) :
    r.2.length ≤ s.2.length+1 := by
  have base : (outside s.2 p).length ≤ s.2.length := List.filter_sublist.length_le
  rcases eliminate_shape h with ⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩
  · exact base.trans (Nat.le_succ _)
  · exact Nat.add_le_add_right base 1

private theorem iterate_bounds (s : State) (i : Nat) :
    let r := step^[i] s
    (live r.2 ⊆ live s.2) ∧ r.2.length ≤ s.2.length+i ∧ mass r ≤ 8^i*mass s := by
  induction i with
  | zero => exact ⟨fun _ h => h,le_rfl,by simp⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    obtain ⟨names,count,massBound⟩ := ih
    cases found : next (step^[i] s) with
    | none =>
      simp only [step,found,Option.getD_none]
      refine ⟨names,count.trans (by omega),massBound.trans ?_⟩
      rw [pow_succ,mul_assoc]
      apply Nat.mul_le_mul_left
      omega
    | some r =>
      obtain ⟨p,_,h⟩ := next_spec found
      simp only [step,found,Option.getD_some]
      refine ⟨fun _ hv => names (eliminate_live h hv).1,(eliminate_count h).trans (by omega),?_⟩
      apply (eliminate_mass h).trans
      rw [pow_succ,mul_comm (8^i) 8,mul_assoc]
      exact Nat.mul_le_mul_left 8 massBound

private theorem row_encoding (s : State) {r : Factor} (hr : r ∈ s.2) :
    (encFactor r).length ≤ (encState s).length :=
  (length_le_encList_of_mem encFactor hr).trans (length_le_encPair_right ..)

private theorem key_encoding (s : State) {v : Nat} (hv : v ∈ live s.2) :
    (encNat v).length ≤ (encState s).length := by
  obtain ⟨r,hr,h⟩ := live_iff.mp hv
  have key := (length_le_encPair_left encKey encTable r).trans (row_encoding s hr)
  rcases h with rfl | rfl
  · exact (length_le_encPair_left encNat encNat r.1).trans key
  · exact (length_le_encPair_right encNat encNat r.1).trans key

private theorem small_abs {n : Nat} (k : Int) (h : (encIntBin k).length ≤ n) :
    k.natAbs ≤ 2^n := by
  rw [length_encIntBin] at h
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem table_mass_input (t : Table) (n : Nat) (h : (encTable t).length ≤ n) :
    tableMass t ≤ 5*2^n := by
  let two := encPair encIntBin encIntBin
  let three := encPair encIntBin two
  let four := encPair encIntBin three
  have next := (length_le_encPair_right encIntBin four t).trans h
  have next₂ := (length_le_encPair_right encIntBin three t.2).trans next
  have next₃ := (length_le_encPair_right encIntBin two t.2.2).trans next₂
  have w₁ := small_abs t.1 ((length_le_encPair_left encIntBin four t).trans h)
  have w₂ := small_abs t.2.1 ((length_le_encPair_left encIntBin three t.2).trans next)
  have w₃ := small_abs t.2.2.1 ((length_le_encPair_left encIntBin two t.2.2).trans next₂)
  have w₄ := small_abs t.2.2.2.1 ((length_le_encPair_left encIntBin encIntBin t.2.2.2).trans next₃)
  have w₅ := small_abs t.2.2.2.2 ((length_le_encPair_right encIntBin encIntBin t.2.2.2).trans next₃)
  unfold tableMass
  omega

private theorem rows_mass_bound (rs : List Factor) (b : Nat) (h : ∀ r ∈ rs, tableMass r.2 ≤ b) :
    rowsMass rs ≤ rs.length*b := by
  induction rs with
  | nil => simp [rowsMass]
  | cons r rs ih =>
    have a := h r List.mem_cons_self
    have t := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change tableMass r.2 + rowsMass rs ≤ (rs.length+1)*b
    rw [Nat.add_mul]
    omega

private theorem list_count (s : State) : s.2.length ≤ (encState s).length :=
  (SizedListEncoding.length_le (encA := encFactor) s.2).trans (length_le_encPair_right ..)

private theorem mass_input (s : State) : mass s ≤ 2^(6*(encState s).length+1) := by
  let n := (encState s).length
  have top := small_abs s.1 (length_le_encPair_left encIntBin (encList encFactor) s)
  have rs : rowsMass s.2 ≤ s.2.length*(5*2^n) :=
    rows_mass_bound s.2 _ (fun r hr =>
      table_mass_input r.2 n ((length_le_encPair_right encKey encTable r).trans (row_encoding s hr)))
  calc
    mass s ≤ 2^n + n*(5*2^n) := Nat.add_le_add top (rs.trans (Nat.mul_le_mul_right _ (list_count s)))
    _ = (5*n+1)*2^n := by ring
    _ ≤ 2^(5*n+1)*2^n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = _ := by rw [← pow_add]; congr 1; omega

private theorem row_mass (rs : List Factor) {r : Factor} (hr : r ∈ rs) :
    tableMass r.2 ≤ rowsMass rs := List.le_sum_of_mem (List.mem_map_of_mem hr)

private theorem int_width {k : Int} {n : Nat} (h : k.natAbs ≤ 2^(12*n+1)) :
    (encIntBin k).length ≤ 12*n+3 := by
  rw [length_encIntBin]
  have strict : k.natAbs < 2^(12*n+1+1) := by
    rw [pow_succ]
    have pos := Nat.two_pow_pos (12*n+1)
    omega
  have w := Nat.size_le.mpr strict
  omega

theorem storage_reachable (s : State) (i : Nat) (hi : i ≤ 2*s.2.length) :
    (encState (step^[i] s)).length ≤ storageCap (encState s).length := by
  let r := step^[i] s
  let n := (encState s).length
  obtain ⟨names,count,mags⟩ := iterate_bounds s i
  have rounds : i ≤ 2*n := hi.trans (Nat.mul_le_mul_left 2 (list_count s))
  have bits : mass r ≤ 2^(12*n+1) := by
    have exponent : 3*i+(6*n+1) ≤ 12*n+1 := by omega
    calc
      mass r ≤ 8^i*2^(6*n+1) := mags.trans (Nat.mul_le_mul_left _ (mass_input s))
      _ = (2^3)^i*2^(6*n+1) := by norm_num only [show (2:Nat)^3 = 8 by decide]
      _ = 2^(3*i+(6*n+1)) := by rw [pow_add (2:Nat) (3*i),pow_mul (2:Nat) 3 i]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) exponent
  have base : (encIntBin r.1).length ≤ 12*n+3 :=
    int_width (n := n) ((Nat.le_add_right _ _ : r.1.natAbs ≤ mass r).trans bits)
  have rowCount : r.2.length ≤ 3*n := count.trans (by have h : s.2.length ≤ n := list_count s; omega)
  have rowFits (f : Factor) (hf : f ∈ r.2) : (encFactor f).length ≤ 1000*n+250 := by
    have a := key_encoding s (names (live_iff.mpr ⟨f,hf,.inl rfl⟩))
    have b := key_encoding s (names (live_iff.mpr ⟨f,hf,.inr rfl⟩))
    have w : tableMass f.2 ≤ 2^(12*n+1) :=
      (row_mass r.2 hf).trans ((Nat.le_add_left _ _ : rowsMass r.2 ≤ mass r).trans bits)
    unfold tableMass at w
    have i₁ := int_width (k := f.2.1) (n := n) (by omega)
    have i₂ := int_width (k := f.2.2.1) (n := n) (by omega)
    have i₃ := int_width (k := f.2.2.2.1) (n := n) (by omega)
    have i₄ := int_width (k := f.2.2.2.2.1) (n := n) (by omega)
    have i₅ := int_width (k := f.2.2.2.2.2) (n := n) (by omega)
    simp only [encFactor,encKey,encTable,length_encPair]
    omega
  have rs := (length_encList_le encFactor r.2 rowFits).trans (Nat.mul_le_mul_right _ rowCount)
  change (encState r).length ≤ storageCap n
  rw [encState,length_encPair,storageCap]
  omega

#print axioms storage_reachable

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile
