import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWeightedChainProjection

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def cliqueChainDefault : Literal Nat := (0,true)

def cliqueChainAt (hs : List Nat) (r : Clause Nat) (i : Nat) : Clause Nat :=
  [if i=0 then r.getD 0 cliqueChainDefault else (hs.getD (i-1) 0,false),
   r.getD (i+1) cliqueChainDefault,
   if i+3=r.length then r.getD (i+2) cliqueChainDefault else (hs.getD i 0,true)]

def cliqueChainRows (hs : List Nat) (r : Clause Nat) : CNF Nat :=
  (List.range (r.length-2)).map (cliqueChainAt hs r)

private theorem clique_chain_at_succ (h : Nat) (hs : List Nat) (x y z : Literal Nat)
    (rs : Clause Nat) (i : Nat) :
    cliqueChainAt (h::hs) (x::y::z::rs) (i+1)=cliqueChainAt hs ((h,false)::z::rs) i := by
  have last : i+1+3=(x::y::z::rs).length↔i+3=((h,false)::z::rs).length := by
    simp only [List.length_cons]
    omega
  simp only [cliqueChainAt,last,Nat.succ_ne_zero,ite_false,List.getD_cons_succ,
    Nat.add_sub_cancel]
  cases i <;> rfl

theorem clique_chain_rows_eq (hs : List Nat) (r : Clause Nat) (size : r.length=hs.length+3) :
    cliqueChainRows hs r=cliqueChainRowsRec hs r := by
  induction hs generalizing r with
  | nil =>
    obtain ⟨x,y,z,rs,rfl⟩ := NAEChain.three_prefix r (by omega)
    have empty : rs=[] := List.length_eq_zero_iff.mp (by
      simp only [List.length_cons,List.length_nil] at size
      omega)
    subst rs
    rfl
  | cons h hs ih =>
    obtain ⟨x,y,z,rs,rfl⟩ := NAEChain.three_prefix r (by omega)
    have tailSize : ((h,false)::z::rs).length=hs.length+3 := by
      simp only [List.length_cons] at size ⊢
      omega
    have front : cliqueChainAt (h::hs) (x::y::z::rs) 0=[x,y,(h,true)] := by
      have restNonempty : rs≠[] := by
        intro eq
        subst rs
        simp only [List.length_cons,List.length_nil] at size
        omega
      simp [cliqueChainAt,restNonempty]
    have fullLen : (x::y::z::rs).length-2=((h,false)::z::rs).length-2+1 := by
      simp only [List.length_cons]
      omega
    rw [cliqueChainRowsRec,← ih _ tailSize]
    simp only [cliqueChainRows,fullLen,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,front]
    congr 1
    apply List.map_congr_left
    intro i _
    exact clique_chain_at_succ h hs x y z rs i

def cliqueChainPair (w : Int) (l r : Literal Nat) : Coupling :=
  (edge l.1 r.1,if l.2==r.2 then w else -w)

def cliqueChainTriangle (w : Int) (r : Clause Nat) : List Coupling :=
  let x := r.getD 0 cliqueChainDefault
  let y := r.getD 1 cliqueChainDefault
  let z := r.getD 2 cliqueChainDefault
  [cliqueChainPair w x y,cliqueChainPair w x z,cliqueChainPair w y z]

def cliqueChainEnergyRows (w : Int) (hs : List Nat) (r : Clause Nat) : List Coupling :=
  (cliqueChainRows hs r).flatMap (cliqueChainTriangle w)

private theorem clique_chain_pair_cost (w : Int) (a : Nat→Bool) (l r : Literal Nat) :
    couplingCost a (cliqueChainPair w l r)=(w:ℚ)*spin (l.eval a)*spin (r.eval a) := by
  obtain ⟨u,p⟩ := l
  obtain ⟨v,q⟩ := r
  unfold couplingCost cliqueChainPair
  rw [edge_value]
  cases p <;> cases q <;> cases hu : a u <;> cases hv : a v <;> norm_num [spin,Literal.eval,hu,hv]

theorem clique_chain_triangle_cost (w : Int) (a : Nat→Bool) (r : Clause Nat) (size : r.length=3) :
    energyCost a (cliqueChainTriangle w r)=4*(w:ℚ)*(cliqueLiteralBad r a:ℚ)-(w:ℚ) := by
  obtain ⟨x,y,z,rs,rfl⟩ := NAEChain.three_prefix r (by omega)
  have empty : rs=[] := List.length_eq_zero_iff.mp (by
    simp only [List.length_cons] at size
    omega)
  subst rs
  simp only [cliqueChainTriangle,energyCost,List.getD_cons_zero,List.getD_cons_succ,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,clique_chain_pair_cost,cliqueLiteralBad]
  cases hx : x.eval a <;> cases hy : y.eval a <;> cases hz : z.eval a <;>
    norm_num [spin,cliqueNAEBad,hx,hy,hz] <;> ring

private theorem clique_chain_triangles_cost (w : Int) (a : Nat→Bool) (rows : CNF Nat)
    (width : ∀ q∈rows,q.length=3) :
    energyCost a (rows.flatMap (cliqueChainTriangle w))=
      4*(w:ℚ)*(((rows.map fun q=>cliqueLiteralBad q a).sum:Nat):ℚ)-(w:ℚ)*(rows.length:ℚ) := by
  induction rows with
  | nil => simp [energyCost]
  | cons r rs ih =>
    have head := clique_chain_triangle_cost w a r (width r List.mem_cons_self)
    have tail := ih (fun q hq=>width q (List.mem_cons_of_mem _ hq))
    simp only [List.flatMap_cons,energyCost,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      Nat.cast_add,List.length_cons,Nat.cast_one] at *
    rw [head,tail]
    ring

theorem clique_chain_energy_cost (w : Int) (hs : List Nat) (r : Clause Nat) (size : r.length=hs.length+3)
    (a : Nat→Bool) :
    energyCost a (cliqueChainEnergyRows w hs r)=
      4*(w:ℚ)*(cliqueChainBad hs r a:ℚ)-(w:ℚ)*((hs.length+1:Nat):ℚ) := by
  obtain ⟨count,width⟩ := clique_chain_shape hs r size
  rw [cliqueChainEnergyRows,clique_chain_rows_eq hs r size,clique_chain_triangles_cost w a _ width,count]
  rfl

theorem clique_chain_energy_lower (w : Int) (nn : 0≤w) (hs : List Nat) (r : Clause Nat)
    (size : r.length=hs.length+3) (a : Nat→Bool) :
    4*(w:ℚ)*(cliqueLiteralBad r a:ℚ)-(w:ℚ)*((hs.length+1:Nat):ℚ)≤
      energyCost a (cliqueChainEnergyRows w hs r) := by
  rw [clique_chain_energy_cost w hs r size a]
  have lower : (cliqueLiteralBad r a:ℚ)≤(cliqueChainBad hs r a:ℚ) := by
    exact_mod_cast clique_chain_bad_lower hs r size a
  have nonnegative : 0≤4*(w:ℚ) := by
    have weight : (0:ℚ)≤w := by exact_mod_cast nn
    positivity
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left lower nonnegative) _

theorem clique_chain_energy_attained (w : Int) (hs : List Nat) (r : Clause Nat)
    (size : r.length=hs.length+3) (nd : hs.Nodup)
    (apart : ∀ h∈hs,h∉r.map Prod.fst) (a : Nat→Bool) :
    ∃ c : Nat→Bool,(∀ v∉hs,c v=a v) ∧
      energyCost c (cliqueChainEnergyRows w hs r)=
        4*(w:ℚ)*(cliqueLiteralBad r a:ℚ)-(w:ℚ)*((hs.length+1:Nat):ℚ) := by
  obtain ⟨c,agree,bad⟩ := clique_chain_bad_attained hs r size nd apart a
  exact ⟨c,agree,by rw [clique_chain_energy_cost w hs r size c,bad]⟩

theorem clique_chain_energy_congr (w : Int) (hs : List Nat) (r : Clause Nat)
    (size : r.length=hs.length+3) (a c : Nat→Bool)
    (same : ∀ v,v∈r.map Prod.fst∨v∈hs → c v=a v) :
    energyCost c (cliqueChainEnergyRows w hs r)=energyCost a (cliqueChainEnergyRows w hs r) := by
  have eq : cliqueChainBad hs r c=cliqueChainBad hs r a := by
    unfold cliqueChainBad
    congr 1
    apply List.map_congr_left
    intro q qm
    unfold cliqueLiteralBad
    congr 1
    apply List.map_congr_left
    intro l lm
    have used := clique_chain_support hs r size q qm l lm
    simp [Literal.eval,same l.1 used]
  rw [clique_chain_energy_cost w hs r size c,clique_chain_energy_cost w hs r size a,eq]

theorem clique_chain_energy_rows_count (w : Int) (hs : List Nat) (r : Clause Nat)
    (size : r.length=hs.length+3) :
    (cliqueChainEnergyRows w hs r).length=3*(hs.length+1) := by
  obtain ⟨count,_⟩ := clique_chain_shape hs r size
  rw [cliqueChainEnergyRows,clique_chain_rows_eq hs r size]
  have all (rows : CNF Nat) : (rows.flatMap (cliqueChainTriangle w)).length=3*rows.length := by
    induction rows with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,cliqueChainTriangle,List.length_nil,ih]
      omega
  rw [all,count]

#print axioms clique_chain_rows_eq
#print axioms clique_chain_triangle_cost
#print axioms clique_chain_energy_lower
#print axioms clique_chain_energy_attained
#print axioms clique_chain_energy_congr
#print axioms clique_chain_energy_rows_count

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

