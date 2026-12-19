import ResidualNAEQuadraticSignedBalancePrivateSpectrumGlobalNative
import ResidualNAEQuadraticSignedBalancePrimitiveModFourNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Direction

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Global (MaskRow MaskRows MaskState MaskModels)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

abbrev TallyRow := Vector×List Int
abbrev TallyRows := List TallyRow
abbrev TallyState := Equations×TallyRows

def Holds (a : Nat→Bool) (r : TallyRow) : Prop := Gram.read a r.1∈r.2
def Models (s : TallyState) (a : Nat→Bool) : Prop := s.1.Holds a ∧ ∀ r∈s.2,Holds a r

def sorted (v : Vector) : Vector := v.insertionSort fun x y=>x.1≤y.1
def negate (v : Vector) : Vector := v.map fun p=>(p.1,-p.2)
def prepared (v : Vector) : Vector := sorted (PrimitiveModFour.primitive v)
def reverseSign (v : Vector) : Bool := decide (((prepared v).headD (0,0)).2<0)

def direction (v : Vector) : Vector := if reverseSign v then negate (prepared v) else prepared v
def factor (v : Vector) : Int := if reverseSign v then -(PrimitiveModFour.scale v:Int) else PrimitiveModFour.scale v

theorem sorted_read (v : Vector) (a : Nat→Bool) : Gram.read a (sorted v)=Gram.read a v := by
  exact ((List.perm_insertionSort .. : (sorted v).Perm v).map (Gram.entryValue a)).sum_eq

theorem negate_read (v : Vector) (a : Nat→Bool) : Gram.read a (negate v)= -Gram.read a v := by
  induction v with
  | nil => simp [negate,Gram.read]
  | cons p ps ih =>
    change Gram.entryValue a (p.1,-p.2)+Gram.read a (negate ps)=-(Gram.entryValue a p+Gram.read a ps)
    rw [ih]
    simp [Gram.entryValue]
    ring

theorem factor_nonzero (v : Vector) : factor v≠0 := by
  have positive : (0:Int)<PrimitiveModFour.scale v := by exact_mod_cast PrimitiveModFour.scale_positive v
  unfold factor
  split <;> omega

theorem read_factor (v : Vector) (a : Nat→Bool) : Gram.read a v=factor v*Gram.read a (direction v) := by
  have eq := PrimitiveModFour.read_scaled a v
  cases h : reverseSign v <;> simp only [direction,factor,h,Bool.false_eq_true,ite_false,ite_true,
    negate_read,prepared,sorted_read] <;> simpa using eq

def values (r : MaskRow) : List Int := r.2.map fun (c : Nat)=>2*(c:Int)-(r.1.length:Int)
def scaledDomain (ds : List Int) (d : Int) : List Int := (ds.filter fun z=>z%d==0).map fun z=>z/d

theorem scaled_domain_exact (ds : List Int) (d z : Int) (nz : d≠0) :
    z∈scaledDomain ds d↔d*z∈ds := by
  constructor
  · intro h
    obtain ⟨w,wm,rfl⟩ := List.mem_map.mp h
    obtain ⟨inDs,multiple⟩ := List.mem_filter.mp wm
    have dvd : d∣w := Int.dvd_iff_emod_eq_zero.mpr (beq_iff_eq.mp multiple)
    rw [mul_comm,Int.ediv_mul_cancel dvd]
    exact inDs
  · intro h
    refine List.mem_map.mpr ⟨d*z,List.mem_filter.mpr ⟨h,?_⟩,Int.mul_ediv_cancel_left z nz⟩
    exact beq_iff_eq.mpr (Int.emod_eq_zero_of_dvd ⟨z,rfl⟩)

theorem values_exact (r : MaskRow) (a : Nat→Bool) : tally a r.1∈values r↔Global.Holds a r := by
  unfold values Global.Holds
  constructor
  · intro h
    obtain ⟨c,cm,eq⟩ := (List.mem_map (f:=fun c : Nat=>2*(c:Int)-(r.1.length:Int))).mp h
    have count : c=r.1.countP (Literal.eval a) := by unfold tally at eq; omega
    exact count ▸ cm
  · intro h
    exact (List.mem_map (f:=fun c : Nat=>2*(c:Int)-(r.1.length:Int))).mpr
      ⟨r.1.countP (Literal.eval a),h,rfl⟩

def normalize (r : MaskRow) : TallyRow :=
  let v := Gram.vector r.1
  (direction v,scaledDomain (values r) (factor v))

theorem normalize_exact (r : MaskRow) (a : Nat→Bool) : Holds a (normalize r)↔Global.Holds a r := by
  change Gram.read a (direction (Gram.vector r.1))∈scaledDomain (values r) (factor (Gram.vector r.1))↔_
  rw [scaled_domain_exact _ _ _ (factor_nonzero _),←read_factor,Gram.vector_exact,values_exact]

def group (rs : TallyRows) (v : Vector) : TallyRows := rs.filter fun r=>r.1==v
def keys (rs : TallyRows) : List Vector := (rs.map Prod.fst).dedup
def intersection (rs : TallyRows) (v : Vector) : List Int :=
  let hits := group rs v
  (hits.flatMap Prod.snd).dedup.filter fun z=>hits.all fun r=>r.2.contains z

theorem intersection_exact (rs : TallyRows) (v : Vector) (z : Int) (vm : v∈keys rs) :
    z∈intersection rs v↔∀ r∈rs,r.1=v→z∈r.2 := by
  constructor
  · intro h r rm eq
    have all := (List.mem_filter.mp h).2
    have hit : r∈group rs v := List.mem_filter.mpr ⟨rm,beq_iff_eq.mpr eq⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all r hit)
  · intro h
    have ⟨r,rm,eq⟩ := List.mem_map.mp (List.mem_dedup.mp vm)
    have hit : r∈group rs v := List.mem_filter.mpr ⟨rm,beq_iff_eq.mpr eq⟩
    refine List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,hit,h r rm eq⟩),?_⟩
    apply List.all_eq_true.mpr
    intro q qm
    exact List.contains_iff_mem.mpr (h q (List.mem_filter.mp qm).1 (beq_iff_eq.mp (List.mem_filter.mp qm).2))

def fuse (rs : TallyRows) : TallyRows := (keys rs).map fun v=>(v,intersection rs v)

theorem fuse_exact (rs : TallyRows) (a : Nat→Bool) :
    (∀ r∈fuse rs,Holds a r)↔∀ r∈rs,Holds a r := by
  constructor
  · intro h r rm
    have key : r.1∈keys rs := List.mem_dedup.mpr (List.mem_map_of_mem rm)
    have fit := h (r.1,intersection rs r.1) (List.mem_map_of_mem key)
    exact (intersection_exact rs r.1 (Gram.read a r.1) key).mp fit r rm rfl
  · intro h r rm
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp rm
    apply (intersection_exact rs v (Gram.read a v) vm).mpr
    intro q qm eq
    have fit := h q qm
    unfold Holds at fit
    rwa [eq] at fit

theorem distinct_directions (rs : TallyRows) : ((fuse rs).map Prod.fst).Nodup := by
  simpa [fuse,keys,List.map_map,Function.comp_def] using List.nodup_dedup (rs.map Prod.fst)

def reduce (s : MaskState) : TallyState := (s.1,fuse (s.2.map normalize))

theorem reduce_exact (s : MaskState) (a : Nat→Bool) : Models (reduce s) a↔MaskModels s a := by
  constructor
  · rintro ⟨linear,rows⟩
    have known := (fuse_exact _ a).mp rows
    exact ⟨linear,fun r rm=>(normalize_exact r a).mp (known _ (List.mem_map_of_mem rm))⟩
  · rintro ⟨linear,rows⟩
    refine ⟨linear,(fuse_exact _ a).mpr ?_⟩
    intro r rm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
    exact (normalize_exact q a).mpr (rows q qm)

#print axioms read_factor
#print axioms normalize_exact
#print axioms intersection_exact
#print axioms fuse_exact
#print axioms distinct_directions
#print axioms reduce_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Direction
