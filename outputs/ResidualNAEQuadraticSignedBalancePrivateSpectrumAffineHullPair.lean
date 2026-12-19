import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSharedNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow)
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach (Column Columns Point)
set_option maxHeartbeats 2200000

def radix (cap : Nat) : Nat := cap+1
def budget (cap : Nat) : Nat := cap+radix cap*cap

def code (cap : Nat) (p : Point) : Int := p.1+(radix cap:Int)*p.2

def flatten (cap : Nat) (cs : Columns) : Vector := cs.map fun c=>(c.1,code cap c.2)

def vector (cap : Nat) (r q : TallyRow) : Vector :=
  flatten cap (JointReach.align r.1 q.1)

def allowed (cap : Nat) (r : TallyRow) : List Int :=
  (TallyProject.reachable cap r.1).filter r.2.contains

def domain (cap : Nat) (r q : TallyRow) : List Int :=
  (allowed cap r).flatMap fun x=>(allowed cap q).map fun y=>code cap (x,y)

def pack (cap : Nat) (r q : TallyRow) : TallyRow := (vector cap r q,domain cap r q)

theorem read_even_diff (v : Vector) (a b : Nat→Bool) :
    ∃ t : Int,Gram.read a v-Gram.read b v=2*t := by
  induction v with
  | nil => exact ⟨0,rfl⟩
  | cons p ps ih =>
    obtain ⟨t,ht⟩ := ih
    cases aa : a p.1 <;> cases bb : b p.1
    · refine ⟨t,?_⟩
      simp only [Gram.read,List.map_cons,List.sum_cons,Gram.entryValue,Gram.spinVal,aa,bb]
      change p.2*(-1)+Gram.read a ps-(p.2*(-1)+Gram.read b ps)=2*t
      linarith
    · refine ⟨t-p.2,?_⟩
      simp only [Gram.read,List.map_cons,List.sum_cons,Gram.entryValue,Gram.spinVal,aa,bb,ite_true]
      change p.2*(-1)+Gram.read a ps-(p.2*1+Gram.read b ps)=2*(t-p.2)
      linarith
    · refine ⟨t+p.2,?_⟩
      simp only [Gram.read,List.map_cons,List.sum_cons,Gram.entryValue,Gram.spinVal,aa,bb,ite_true]
      change p.2*1+Gram.read a ps-(p.2*(-1)+Gram.read b ps)=2*(t+p.2)
      linarith
    · refine ⟨t,?_⟩
      simp only [Gram.read,List.map_cons,List.sum_cons,Gram.entryValue,Gram.spinVal,aa,bb,ite_true]
      change p.2*1+Gram.read a ps-(p.2*1+Gram.read b ps)=2*t
      linarith

theorem code_injective (cap : Nat) (u v : Int) (w : Vector) (a b : Nat→Bool)
    (ub : u.natAbs≤cap) (vb : v.natAbs≤cap)
    (eq : code cap (u,Gram.read a w)=code cap (v,Gram.read b w)) :
    u=v ∧ Gram.read a w=Gram.read b w := by
  obtain ⟨t,ht⟩ := read_even_diff w b a
  have delta : u-v=(radix cap:Int)*(2*t) := by
    unfold code at eq
    simp only at eq
    rw [←ht,mul_sub]
    linarith
  have bd : (u-v).natAbs≤cap+cap := (Int.natAbs_sub_le u v).trans (Nat.add_le_add ub vb)
  rw [delta,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at bd
  have bt : t=0 := by
    by_contra nz
    have positive : 1≤t.natAbs := by omega
    have lower := Nat.mul_le_mul_left 2 positive
    have big := Nat.mul_le_mul_left (radix cap) lower
    have impossible : 2*(radix cap)≤cap+cap := by
      exact (by simpa [Nat.mul_comm] using big : 2*radix cap≤radix cap*(2*t.natAbs)).trans bd
    unfold radix at impossible
    omega
  subst t
  constructor <;> linarith

theorem read_flatten (cap : Nat) (cs : Columns) (a : Nat→Bool) :
    Gram.read a (flatten cap cs)=code cap (JointReach.read a cs) := by
  induction cs with
  | nil => simp [flatten,Gram.read,JointReach.read,code]
  | cons c cs ih =>
    change Gram.entryValue a (c.1,code cap c.2)+Gram.read a (flatten cap cs)=
      code cap (JointReach.plus (JointReach.contribution (a c.1) c.2) (JointReach.read a cs))
    rw [ih]
    cases h : a c.1 <;> simp [code,Gram.entryValue,Gram.spinVal,JointReach.plus,JointReach.contribution,h] <;> ring

theorem read_vector (cap : Nat) (r q : TallyRow) (a : Nat→Bool) :
    Gram.read a (vector cap r q)=code cap (Gram.read a r.1,Gram.read a q.1) := by
  rw [vector,read_flatten,JointReach.align_read]

theorem mass_flatten (cap : Nat) (cs : Columns) :
    TallyProject.mass (flatten cap cs)≤JointReach.massFirst cs+radix cap*JointReach.massSecond cs := by
  induction cs with
  | nil => simp [flatten,TallyProject.mass,Reach.magnitudes,JointReach.massFirst,JointReach.massSecond]
  | cons c cs ih =>
    change (code cap c.2).natAbs+TallyProject.mass (flatten cap cs)≤
      c.2.1.natAbs+JointReach.massFirst cs+radix cap*(c.2.2.natAbs+JointReach.massSecond cs)
    have head : (code cap c.2).natAbs≤c.2.1.natAbs+radix cap*c.2.2.natAbs := by
      unfold code
      have tri := Int.natAbs_add_le c.2.1 ((radix cap:Int)*c.2.2)
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using tri
    rw [Nat.mul_add]
    omega

theorem pack_valid (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q) :
    TallyProject.Valid (budget cap) (pack cap r q) := by
  have valid := JointReach.align_valid cap r.1 q.1 rv.2 qv.2
  refine ⟨?_,?_⟩
  · change (TallyProject.names (flatten cap (JointReach.align r.1 q.1))).Nodup
    simpa [TallyProject.names,flatten,List.map_map,Function.comp_def,JointReach.names] using valid.1
  · exact (mass_flatten cap _).trans (Nat.add_le_add valid.2.1 (Nat.mul_le_mul_left _ valid.2.2))

theorem allowed_exact (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (z : Int) :
    z∈allowed cap r↔z∈r.2 ∧ ∃ a : Nat→Bool,Gram.read a r.1=z := by
  rw [allowed,List.mem_filter,TallyProject.reachable_exact cap r.1 valid.1 valid.2,List.contains_iff_mem,and_comm]

theorem read_nat_bound (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (a : Nat→Bool) :
    (Gram.read a r.1).natAbs≤cap := by
  have bd := TallyProject.read_bound r.1 a
  rw [Int.abs_eq_natAbs] at bd
  exact (by exact_mod_cast bd : (Gram.read a r.1).natAbs≤TallyProject.mass r.1).trans valid.2

theorem pack_exact (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (a : Nat→Bool) : Direction.Holds a (pack cap r q)↔Direction.Holds a r ∧ Direction.Holds a q := by
  change Gram.read a (vector cap r q)∈domain cap r q↔_
  rw [read_vector]
  constructor
  · intro hit
    obtain ⟨x,xm,hm⟩ := List.mem_flatMap.mp hit
    obtain ⟨y,ym,eq⟩ := List.mem_map.mp hm
    obtain ⟨hx,b,eqx⟩ := (allowed_exact cap r rv x).mp xm
    obtain ⟨hy,c,eqy⟩ := (allowed_exact cap q qv y).mp ym
    rw [←eqx,←eqy] at eq
    obtain ⟨one,two⟩ := code_injective cap (Gram.read b r.1) (Gram.read a r.1) q.1 c a
      (read_nat_bound cap r rv b) (read_nat_bound cap r rv a) eq
    constructor
    · change Gram.read a r.1∈r.2
      rwa [←one,eqx]
    · change Gram.read a q.1∈q.2
      rwa [←two,eqy]
  · rintro ⟨hr,hq⟩
    have xm := (allowed_exact cap r rv (Gram.read a r.1)).mpr ⟨hr,a,rfl⟩
    have ym := (allowed_exact cap q qv (Gram.read a q.1)).mpr ⟨hq,a,rfl⟩
    exact List.mem_flatMap.mpr ⟨_,xm,List.mem_map_of_mem ym⟩

#print axioms read_even_diff
#print axioms code_injective
#print axioms read_vector
#print axioms mass_flatten
#print axioms pack_valid
#print axioms pack_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair
