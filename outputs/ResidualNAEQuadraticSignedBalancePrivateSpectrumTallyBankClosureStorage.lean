import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankClosureScope

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRow TallyRows TallyState encVector encTallyRow encTallyRows encTallyState)
open Gram (Weight)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev W := encPair N I
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev X := encPair U S
private abbrev G := XORSAT.encoding

def rowBits (n : Nat) : Nat := 2*(2*n*(6*n+5))+1+(n+1)*(2*n+3)
def stateBits (n : Nat) : Nat := 2*n+1+2*n*(2*rowBits n+1)

theorem input_rank (s : TallyState) : rank s.2≤2*(S s).length := by
  have each (r : TallyRow) : r.1.length≤(T r).length :=
    (SizedListEncoding.length_le (encA:=W) (encL:=V) r.1).trans (length_le_encPair_left ..)
  have sum : (s.2.map fun r:TallyRow=>r.1.length).sum≤(Ts s.2).length :=
    (List.sum_le_sum (fun r _=>each r)).trans (sum_length_le_length_encList T s.2)
  have len : s.2.length≤(Ts s.2).length := SizedListEncoding.length_le (encA:=T) (encL:=Ts) _
  have all : (Ts s.2).length≤(S s).length := length_le_encPair_right ..
  unfold rank
  rw [List.sum_map_add]
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one]
  change (s.2.map fun r:TallyRow=>r.1.length).sum+s.2.length≤2*(S s).length
  omega

theorem rank_count (rs : TallyRows) : rs.length≤rank rs := by
  induction rs with
  | nil => simp [rank]
  | cons r rs ih => simpa [rank] using (show rs.length+1≤r.1.length+1+rank rs by omega)

theorem rank_width (rs : TallyRows) (r : TallyRow) (rm : r∈rs) : r.1.length≤rank rs := by
  have h : r.1.length+1≤rank rs := List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem rm)
  omega

theorem weight_mass (v : Gram.Vector) (p : Weight) (pm : p∈v) : p.2.natAbs≤TallyProject.mass v :=
  List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem pm)

private theorem int_width (z : Int) (n : Nat) (bound : z.natAbs≤n) : (I z).length≤n+1 := by
  rw [length_encIntBin]
  exact Nat.add_le_add_right ((Nat.size_le_self _).trans bound) 1

private theorem domain_abs (z : Int) (cap : Nat) (h : |z|≤(cap:Int)) : z.natAbs≤cap := by
  by_cases pos : 0≤z
  · rw [abs_of_nonneg pos] at h
    exact_mod_cast (Int.ofNat_natAbs_of_nonneg pos).trans_le h
  · have neg : z≤0 := by omega
    rw [abs_of_nonpos neg] at h
    exact_mod_cast (Int.ofNat_natAbs_of_nonpos neg).trans_le h

theorem name_width (s : TallyState) (x : Nat) (xm : x∈labels s) : (N x).length≤(S s).length := by
  obtain ⟨r,rm,hit⟩ := List.mem_flatMap.mp xm
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp hit
  exact (length_le_encPair_left N I p).trans ((length_le_encList_of_mem W pm).trans
    ((length_le_encPair_left V Is r).trans ((length_le_encList_of_mem T rm).trans (length_le_encPair_right ..))))

theorem storage_bound (cap : Nat) (initial out : TallyState) (valid : ValidState cap out)
    (scope : labels out⊆labels initial) (size : rank out.2≤rank initial.2) (linear : out.1=initial.1)
    (domain : ∀ r∈out.2,DomainBound cap r) : (S out).length ≤ stateBits (X (cap,initial)).length := by
  let n := (X (cap,initial)).length
  have capLe : cap≤n := by
    change cap≤(X (cap,initial)).length
    simpa only [encUnary_apply,List.length_replicate] using (length_le_encPair_left U S (cap,initial))
  have baseLe : (S initial).length≤n := length_le_encPair_right U S (cap,initial)
  have rankLe : rank out.2≤2*n := size.trans ((input_rank initial).trans (Nat.mul_le_mul_left 2 baseLe))
  have count : out.2.length≤2*n := (rank_count out.2).trans rankLe
  have row (r : TallyRow) (rm : r∈out.2) : (T r).length≤rowBits n := by
    have width : r.1.length≤2*n := (rank_width out.2 r rm).trans rankLe
    have weight (p : Weight) (pm : p∈r.1) : (W p).length≤3*n+2 := by
      have hit : p.1∈labels out := List.mem_flatMap.mpr ⟨r,rm,List.mem_map_of_mem pm⟩
      have name := (name_width initial p.1 (scope hit)).trans baseLe
      have mag := (weight_mass r.1 p pm).trans ((valid r rm).2.trans capLe)
      have bits := int_width p.2 n mag
      rw [length_encPair]
      omega
    have left : (V r.1).length≤2*n*(6*n+5) := by
      have h := (length_encList_le W r.1 weight).trans (Nat.mul_le_mul_right _ width)
      have eq : 2*(3*n+2)+1=6*n+5 := by omega
      rwa [eq] at h
    have d := domain r rm
    have right : (Is r.2).length≤(n+1)*(2*n+3) := by
      have each (z : Int) (zm : z∈r.2) : (I z).length≤n+1 := int_width z n ((domain_abs z cap (d.2 z zm)).trans capLe)
      have h := (length_encList_le I r.2 each).trans (Nat.mul_le_mul_right _ (d.1.trans (Nat.add_le_add_right capLe 1)))
      have eq : 2*(n+1)+1=2*n+3 := by omega
      rwa [eq] at h
    rw [length_encPair]
    change 2*(V r.1).length+1+(Is r.2).length≤rowBits n
    unfold rowBits
    omega
  have bank : (Ts out.2).length≤2*n*(2*rowBits n+1) :=
    (length_encList_le T out.2 row).trans (Nat.mul_le_mul_right _ count)
  have aff : (G out.1).length≤n := by rw [linear]; exact (length_le_encPair_left G Ts initial).trans baseLe
  change (S out).length ≤ stateBits n
  rw [length_encPair]
  change 2*(G out.1).length+1+(Ts out.2).length ≤ stateBits n
  unfold stateBits
  omega

theorem iterate_storage (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    (S ((tick cap)^[n] s)).length ≤ stateBits (X (cap,s)).length := by
  obtain ⟨scope,size,linear,domain⟩ := iterate_invariants cap n s valid
  rcases domain with same|bounded
  · rw [same]
    have baseLe : (S s).length≤(X (cap,s)).length := length_le_encPair_right U S (cap,s)
    unfold stateBits
    omega
  · exact storage_bound cap s _ (iterate_valid cap n s valid) scope size linear bounded

theorem stateBits_poly : PolyBounded (fun q : Nat×TallyState=>(X q).length) (fun q=>stateBits (X q).length) := by
  let n : PolyBounded (fun q : Nat×TallyState=>(X q).length) (fun q=>(X q).length) := PolyBounded.self
  let twoN := (PolyBounded.const 2).mul n
  let left := twoN.mul (((PolyBounded.const 6).mul n).add (.const 5))
  let right := (n.add (.const 1)).mul (twoN.add (.const 3))
  let row := (((PolyBounded.const 2).mul left).add (.const 1)).add right
  exact (twoN.add (.const 1)).add (twoN.mul (((PolyBounded.const 2).mul row).add (.const 1)))

#print axioms storage_bound
#print axioms iterate_storage
#print axioms stateBits_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure
