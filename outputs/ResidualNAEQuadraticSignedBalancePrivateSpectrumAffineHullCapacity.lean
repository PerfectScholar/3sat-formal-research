import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullPairBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Capacity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector)
open scoped BigOperators
set_option maxHeartbeats 1800000

def tallyIndex (v : Vector) (a : Nat→Bool) : Fin (TallyProject.mass v+1) :=
  ⟨(Reach.picked a v).sum,Nat.lt_succ_of_le
    (List.Sublist.sum_le_sum (List.filter_sublist.map _) (fun _ _=>Nat.zero_le _))⟩

theorem index_read (v : Vector) (a b : Nat→Bool) (same : tallyIndex v a=tallyIndex v b) :
    Gram.read a v=Gram.read b v := by
  have eq := congrArg Fin.val same
  change (Reach.picked a v).sum=(Reach.picked b v).sum at eq
  rw [Reach.read_picked,Reach.read_picked,eq]

theorem scalar_capacity (n : Nat) (v : Vector) (encode : (Fin n→Bool)→Nat→Bool)
    (distinguishes : Function.Injective (fun w=>Gram.read (encode w) v)) :
    2^n≤TallyProject.mass v+1 := by
  let f := fun w : Fin n→Bool=>tallyIndex v (encode w)
  have inj : Function.Injective f := fun a b eq=>distinguishes (index_read v (encode a) (encode b) eq)
  have bound := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using bound

theorem scalar_collision (n : Nat) (v : Vector) (encode : (Fin n→Bool)→Nat→Bool)
    (small : TallyProject.mass v+1<2^n) :
    ∃ a b : Fin n→Bool,a≠b ∧ Gram.read (encode a) v=Gram.read (encode b) v := by
  classical
  by_contra none
  apply (Nat.not_le_of_lt small)
  apply scalar_capacity n v encode
  intro a b eq
  by_contra ne
  exact none ⟨a,b,ne,eq⟩

theorem coordinate_capacity (n k : Nat) (vs : Fin k→Vector) (encode : (Fin n→Bool)→Nat→Bool)
    (distinguishes : Function.Injective (fun w i=>Gram.read (encode w) (vs i))) :
    2^n≤∏ i : Fin k,(TallyProject.mass (vs i)+1) := by
  let f := fun (w : Fin n→Bool) (i : Fin k)=>tallyIndex (vs i) (encode w)
  have inj : Function.Injective f := by
    intro a b eq
    apply distinguishes
    funext i
    exact index_read (vs i) (encode a) (encode b) (congrFun eq i)
  have bound := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_pi] using bound

theorem common_budget (n k cap : Nat) (vs : Fin k→Vector) (encode : (Fin n→Bool)→Nat→Bool)
    (bounded : ∀ i,TallyProject.mass (vs i)≤cap)
    (distinguishes : Function.Injective (fun w i=>Gram.read (encode w) (vs i))) :
    2^n≤(cap+1)^k := by
  apply (coordinate_capacity n k vs encode distinguishes).trans
  calc
    (∏ i : Fin k,(TallyProject.mass (vs i)+1))≤∏ _i : Fin k,(cap+1) :=
      Finset.prod_le_prod (fun i _=>Nat.add_le_add_right (bounded i) 1)
    _=(cap+1)^k := by simp

theorem scalar_unary_lower (n cap : Nat) (v : Vector) (encode : (Fin n→Bool)→Nat→Bool)
    (bounded : TallyProject.mass v≤cap)
    (distinguishes : Function.Injective (fun w=>Gram.read (encode w) v)) :
    2^n-1≤(encUnary cap).length := by
  have h := scalar_capacity n v encode distinguishes
  simp only [encUnary_apply,List.length_replicate]
  omega

theorem recover_capacity (n k cap : Nat) (vs : Fin k→Vector) (encode : (Fin n→Bool)→Nat→Bool)
    (recover : (Fin k→Int)→Fin n→Bool) (bounded : ∀ i,TallyProject.mass (vs i)≤cap)
    (exactness : ∀ w,recover (fun i=>Gram.read (encode w) (vs i))=w) :
    2^n≤(cap+1)^k := by
  apply common_budget n k cap vs encode bounded
  intro a b eq
  change (fun i=>Gram.read (encode a) (vs i))=(fun i=>Gram.read (encode b) (vs i)) at eq
  exact (exactness a).symm.trans ((congrArg recover eq).trans (exactness b))

theorem block_lower (n k cap m : Nat) (vs : Fin k→Vector) (encode : (Fin n→Bool)→Nat→Bool)
    (bounded : ∀ i,TallyProject.mass (vs i)≤cap) (positive : k≠0) (room : m*k≤n)
    (distinguishes : Function.Injective (fun w i=>Gram.read (encode w) (vs i))) :
    2^m-1≤cap := by
  have capacity := common_budget n k cap vs encode bounded distinguishes
  by_contra small
  have lt : cap+1<2^m := by omega
  have strict := Nat.pow_lt_pow_left lt positive
  rw [←pow_mul] at strict
  exact (Nat.not_le_of_lt strict) ((Nat.pow_le_pow_right (by decide : 0<2) room).trans capacity)

def binaryVector : Nat→Vector
  | 0=>[]
  | n+1=>binaryVector n++[(n,((2^n:Nat):Int))]

theorem binary_mass (n : Nat) : TallyProject.mass (binaryVector n)+1=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : TallyProject.mass (binaryVector (n+1))=TallyProject.mass (binaryVector n)+2^n := by
      simp [binaryVector,TallyProject.mass,Reach.magnitudes,List.map_append,List.sum_append]
    rw [step,pow_succ]
    omega

theorem binary_read_step (n : Nat) (a : Nat→Bool) :
    Gram.read a (binaryVector (n+1))=
      Gram.read a (binaryVector n)+((2^n:Nat):Int)*Gram.spinVal (a n) := by
  simp [binaryVector,Gram.read,Gram.entryValue,List.map_append,List.sum_append]

theorem binary_reads_distinct (n : Nat) (a b : Nat→Bool)
    (eq : Gram.read a (binaryVector n)=Gram.read b (binaryVector n)) :
    ∀ i<n,a i=b i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [binary_read_step,binary_read_step] at eq
    have mass := binary_mass n
    have massInt : (TallyProject.mass (binaryVector n):Int)+1=(2:Int)^n := by exact_mod_cast mass
    have ba := abs_le.mp (TallyProject.read_bound (binaryVector n) a)
    have bb := abs_le.mp (TallyProject.read_bound (binaryVector n) b)
    have top : a n=b n := by
      cases ha : a n <;> cases hb : b n <;> simp [ha,hb,Gram.spinVal] at eq ⊢ <;> omega
    rw [top] at eq
    have prior : Gram.read a (binaryVector n)=Gram.read b (binaryVector n) := by omega
    intro i hi
    by_cases same : i=n
    · exact same ▸ top
    · exact ih prior i (by omega)

def extend (n : Nat) (w : Fin n→Bool) (i : Nat) : Bool :=
  if h : i<n then w ⟨i,h⟩ else false

theorem binary_injective (n : Nat) :
    Function.Injective (fun w : Fin n→Bool=>Gram.read (extend n w) (binaryVector n)) := by
  intro a b eq
  funext i
  have same := binary_reads_distinct n (extend n a) (extend n b) eq i.val i.isLt
  simpa only [extend,dite_eq_left i.isLt,Fin.eta] using same

#print axioms index_read
#print axioms scalar_capacity
#print axioms scalar_collision
#print axioms coordinate_capacity
#print axioms common_budget
#print axioms scalar_unary_lower
#print axioms recover_capacity
#print axioms block_lower
#print axioms binary_mass
#print axioms binary_injective

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Capacity
