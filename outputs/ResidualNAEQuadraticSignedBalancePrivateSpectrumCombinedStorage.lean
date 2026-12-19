import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedScope

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Combined

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRow TallyRows TallyState encVector encTallyRow encTallyRows encTallyState)
open Gram (Weight)
open TallyBank (ValidState)
open TallyBank.Closure (rank input_rank rank_count rank_width weight_mass name_width)
open TallyAffine (allNames)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev W := encPair N I
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev X := encPair U S
private abbrev E := encEqn
private abbrev G := XORSAT.encoding

def domainBits (n : Nat) : Nat := n+(2*n+1)*(2*n+3)
def rowBits (n : Nat) : Nat := 2*(4*n*(6*n+5))+1+domainBits n
def equationBits (n : Nat) : Nat := 2*(4*n*(2*n+1))+2
def stateBits (n : Nat) : Nat := n+2*(4*n*(2*equationBits n+1))+1+4*n*(2*rowBits n+1)

theorem affine_input_rank (s : TallyState) : affineRank s.1≤2*(S s).length := by
  have each (e : Eqn) : e.vars.length≤(E e).length := by
    have left : (Ns e.vars).length≤(E e).length := by
      simpa only [encEqn,encAffineEquation_apply] using length_le_encPair_left Ns B (e.vars,e.rhs)
    exact (SizedListEncoding.length_le (encA:=N) (encL:=Ns) e.vars).trans left
  have sum : (s.1.map fun e:Eqn=>e.vars.length).sum≤(G s.1).length :=
    (List.sum_le_sum (fun e _=>each e)).trans (sum_length_le_length_encList E s.1)
  have count : s.1.length≤(G s.1).length := SizedListEncoding.length_le (encA:=E) (encL:=encList E) _
  have whole : (G s.1).length≤(S s).length := length_le_encPair_left ..
  unfold affineRank
  rw [List.sum_map_add]
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one]
  change (s.1.map fun e:Eqn=>e.vars.length).sum+s.1.length≤2*(S s).length
  omega

theorem input_total (s : TallyState) : totalRank s≤4*(S s).length := by
  have a := affine_input_rank s
  have b := input_rank s
  change rank s.2≤2*(S s).length at b
  unfold totalRank
  omega

theorem all_name_width (s : TallyState) (x : Nat) (xm : x∈allNames s) : (N x).length≤(S s).length := by
  rcases List.mem_append.mp xm with linear|nonlinear
  · obtain ⟨e,em,xv⟩ := XORSAT.mem_labels.mp linear
    have lhs : (Ns e.vars).length≤(E e).length := by
      simpa only [encEqn,encAffineEquation_apply] using length_le_encPair_left Ns B (e.vars,e.rhs)
    exact (length_le_encList_of_mem N xv).trans (lhs.trans ((length_le_encList_of_mem E em).trans (length_le_encPair_left ..)))
  · exact TallyBank.Closure.name_width s x nonlinear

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

theorem storage_bound (cap : Nat) (initial out : TallyState) (valid : ValidState cap out)
    (scope : allNames out⊆allNames initial) (total : totalRank out≤totalRank initial)
    (domain : ∀ r∈out.2,r∈initial.2 ∨ DomainBound cap r) : (S out).length ≤ stateBits (X (cap,initial)).length := by
  let n := (X (cap,initial)).length
  have capLe : cap≤n := by
    change cap≤(X (cap,initial)).length
    simpa only [encUnary_apply,List.length_replicate] using (length_le_encPair_left U S (cap,initial))
  have baseLe : (S initial).length≤n := length_le_encPair_right U S (cap,initial)
  have combinedLe : totalRank out≤4*n := total.trans ((input_total initial).trans (Nat.mul_le_mul_left 4 baseLe))
  have nonlinearLe : rank out.2≤4*n := by unfold totalRank at combinedLe; omega
  have linearLe : affineRank out.1≤4*n := by unfold totalRank at combinedLe; omega
  have count : out.2.length≤4*n := (rank_count out.2).trans nonlinearLe
  have countEq : out.1.length≤4*n := (affine_count out.1).trans linearLe
  have eqBits (e : Eqn) (em : e∈out.1) : (E e).length≤equationBits n := by
    have width : e.vars.length≤4*n := (affine_width out.1 e em).trans linearLe
    have each (x : Nat) (xm : x∈e.vars) : (N x).length≤n :=
      (all_name_width initial x (scope (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,em,xm⟩)))).trans baseLe
    have varBits : (Ns e.vars).length≤4*n*(2*n+1) :=
      (length_encList_le N e.vars each).trans (Nat.mul_le_mul_right _ width)
    change (encAffineEquation N e).length≤equationBits n
    rw [encAffineEquation_apply,length_encPair,encBool_apply,List.length_singleton]
    change 2*(Ns e.vars).length+1+1≤equationBits n
    unfold equationBits
    omega
  have row (r : TallyRow) (rm : r∈out.2) : (T r).length≤rowBits n := by
    have width : r.1.length≤4*n := (rank_width out.2 r rm).trans nonlinearLe
    have entry (p : Weight) (pm : p∈r.1) : (W p).length≤3*n+2 := by
      have hit : p.1∈TallyBank.Closure.labels out := List.mem_flatMap.mpr ⟨r,rm,List.mem_map_of_mem pm⟩
      have name := (all_name_width initial p.1 (scope (List.mem_append_right _ hit))).trans baseLe
      have mag := (weight_mass r.1 p pm).trans ((valid r rm).2.trans capLe)
      have bits := int_width p.2 n mag
      rw [length_encPair]
      omega
    have left : (V r.1).length≤4*n*(6*n+5) := by
      have h := (length_encList_le W r.1 entry).trans (Nat.mul_le_mul_right _ width)
      have eq : 2*(3*n+2)+1=6*n+5 := by omega
      rwa [eq] at h
    have right : (Is r.2).length≤domainBits n := by
      rcases domain r rm with old|new
      · have h := (length_le_encPair_right V Is r).trans ((length_le_encList_of_mem T old).trans (length_le_encPair_right G Ts initial))
        have hn := h.trans baseLe
        unfold domainBits
        omega
      · have each (z : Int) (zm : z∈r.2) : (I z).length≤n+1 := int_width z n ((domain_abs z cap (new.2 z zm)).trans capLe)
        have length := new.1
        have len : r.2.length≤2*n+1 := by omega
        have h := (length_encList_le I r.2 each).trans (Nat.mul_le_mul_right _ len)
        have eq : 2*(n+1)+1=2*n+3 := by omega
        rw [eq] at h
        change (Is r.2).length≤(2*n+1)*(2*n+3) at h
        unfold domainBits
        omega
    rw [length_encPair]
    change 2*(V r.1).length+1+(Is r.2).length≤rowBits n
    unfold rowBits
    omega
  have bank : (Ts out.2).length≤4*n*(2*rowBits n+1) :=
    (length_encList_le T out.2 row).trans (Nat.mul_le_mul_right _ count)
  have aff : (G out.1).length≤4*n*(2*equationBits n+1) :=
    (length_encList_le E out.1 eqBits).trans (Nat.mul_le_mul_right _ countEq)
  change (S out).length ≤ stateBits n
  rw [length_encPair]
  change 2*(G out.1).length+1+(Ts out.2).length ≤ stateBits n
  unfold stateBits
  omega

theorem iterate_storage (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    (S ((step cap)^[n] s)).length ≤ stateBits (X (cap,s)).length := by
  obtain ⟨scope,total,_,domain⟩ := iterate_invariants cap n s valid
  exact storage_bound cap s _ (iterate_valid cap n s valid) scope total domain

theorem stateBits_poly : PolyBounded (fun q : Nat×TallyState=>(X q).length) (fun q=>stateBits (X q).length) := by
  let n : PolyBounded (fun q : Nat×TallyState=>(X q).length) (fun q=>(X q).length) := PolyBounded.self
  let twoN := (PolyBounded.const 2).mul n
  let fourN := (PolyBounded.const 4).mul n
  let dom := n.add ((twoN.add (.const 1)).mul (twoN.add (.const 3)))
  let left := fourN.mul (((PolyBounded.const 6).mul n).add (.const 5))
  let row := (((PolyBounded.const 2).mul left).add (.const 1)).add dom
  let eq := ((PolyBounded.const 2).mul (fourN.mul (twoN.add (.const 1)))).add (.const 2)
  let aff := (PolyBounded.const 2).mul (fourN.mul (((PolyBounded.const 2).mul eq).add (.const 1)))
  exact ((n.add aff).add (.const 1)).add (fourN.mul (((PolyBounded.const 2).mul row).add (.const 1)))

#print axioms input_total
#print axioms storage_bound
#print axioms stateBits_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Combined
