import ResidualAffinePhaseMaskSignedParallelNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! A signed sum of affine indicators vanishes iff its squared mass vanishes.
Every term of the squared mass is an intersection of just two affine systems. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Bits Covered worlds mem_worlds extend)
open AffineRelativeBasis (holds_append)

def multiply (p : Entry × Entry) : Entry := (p.1.1 ++ p.2.1,p.1.2 * p.2.2)

def product (p : Table × Table) : Table := p.1.flatMap fun x => p.2.map (fun y => multiply (x,y))

theorem indicator_append (F G : Equations) (a : Assignment) :
    indicator (F ++ G) a = indicator F a * indicator G a := by
  classical
  simp only [indicator,holds_append]
  split_ifs <;> simp_all

theorem value_append (a : Assignment) (ts us : Table) :
    value a (ts ++ us) = value a ts + value a us := by simp [value]

@[simp] theorem value_single (a : Assignment) (t : Entry) : value a [t] = indicator t.1 a * t.2 := by
  simp [value]

theorem product_value (a : Assignment) (xs ys : Table) :
    value a (product (xs,ys)) = value a xs * value a ys := by
  have one (x : Entry) (fst : Table) :
      value a (fst.map (fun y => multiply (x,y))) = indicator x.1 a * x.2 * value a fst := by
    induction fst with
    | nil => simp [value]
    | cons y ys ih =>
      have mv : (indicator (multiply (x,y)).1 a) * (multiply (x,y)).2 =
          (indicator x.1 a * x.2) * (indicator y.1 a * y.2) := by
        change indicator (x.1 ++ y.1) a * (x.2 * y.2) = _
        rw [indicator_append]
        ring
      simp only [value,List.map_cons,List.sum_cons] at ih ⊢
      rw [mv,ih,mul_add]
  induction xs with
  | nil => simp [product,value]
  | cons x xs ih =>
    change value a (ys.map (fun y => multiply (x,y)) ++ product (xs,ys)) = _
    rw [value_append,one,ih]
    simp [value,add_mul]

def energy (ts : Table) : Int := total (product (ts,ts))

private theorem named (ts : Table) :
    ∀ e ∈ ts, Covered (XORSAT.labels (ts.flatMap Prod.fst)).toFinset e.1 := by
  intro t ht r hr v hv
  exact List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨r,List.mem_flatMap.mpr ⟨t,ht,hr⟩,hv⟩)

private theorem indicator_read {s : Finset Nat} {F : Equations} (scope : Covered s F) (a : Assignment) :
    indicator F (extend s (fun v : ↥s => a v)) = indicator F a := by
  classical
  have law := (mem_worlds (s := s) (F := F)).symm.trans (DenialRank.read_world scope a)
  simp only [indicator,law]

private theorem value_read {s : Finset Nat} {ts : Table} (scope : ∀ t ∈ ts, Covered s t.1) (a : Assignment) :
    value (extend s (fun v : ↥s => a v)) ts = value a ts := by
  unfold value
  congr 1
  exact List.map_congr_left (fun t h => by rw [indicator_read (scope t h)])

open scoped BigOperators

theorem energy_exact (ts : Table) : energy ts = 0 ↔ ∀ a, value a ts = 0 := by
  classical
  let s := (XORSAT.labels ((ts ++ product (ts,ts)).flatMap Prod.fst)).toFinset
  have scope (t : Entry) (ht : t ∈ ts ++ product (ts,ts)) : Covered s t.1 := named _ t ht
  have equation := total_exact (fun t ht => scope t (List.mem_append_right _ ht))
  simp_rw [product_value] at equation
  have eqEnergy : energy ts * ((worlds s []).card : Int) =
      (2 : Int)^sizeBudget (product (ts,ts)) * ∑ a : Bits s, value (extend s a) ts * value (extend s a) ts :=
    equation
  have ambient : ((worlds s []).card : Int) ≠ 0 := by
    have positive : 0 < (worlds s []).card :=
      Finset.card_pos.mpr ⟨fun _ => false,by simp [mem_worlds,AffineSystem.Holds]⟩
    exact_mod_cast positive.ne'
  constructor
  · intro zero a
    rw [zero,zero_mul] at eqEnergy
    have hz := (mul_eq_zero.mp eqEnergy.symm).resolve_left (pow_ne_zero _ (by decide))
    let u : Bits s := fun v => a v
    have term := Finset.single_le_sum (f := fun b : Bits s => value (extend s b) ts * value (extend s b) ts)
      (fun b _ => mul_self_nonneg (value (extend s b) ts)) (Finset.mem_univ u)
    rw [hz] at term
    have z : value (extend s u) ts = 0 := by nlinarith [mul_self_nonneg (value (extend s u) ts)]
    rwa [value_read (fun t ht => scope t (List.mem_append_left _ ht))] at z
  · intro zero
    simp only [zero,Finset.sum_const_zero,mul_zero] at eqEnergy
    exact (mul_eq_zero.mp eqEnergy).resolve_right ambient

theorem difference_exact (ts us : Table) :
    energy (ts ++ us.map (fun t => (t.1,-t.2))) = 0 ↔ ∀ a, value a ts = value a us := by
  rw [energy_exact]
  have neg (a : Assignment) (ps : Table) : value a (ps.map (fun t => (t.1,-t.2))) = -value a ps := by
    induction ps with
    | nil => simp [value]
    | cons t ps ih =>
      rw [List.map_cons]
      change indicator t.1 a * -t.2 + value a (List.map _ ps) = -(indicator t.1 a * t.2 + value a ps)
      rw [ih]
      ring
  simp_rw [value_append,neg,add_neg_eq_zero]

def scaledSum (p : Nat × Table) : Int := (p.2.map (fun t => weighted (p.1,t))).sum

theorem scaledSum_exact {s : Finset Nat} {k : Nat} {ts : Table}
    (scope : ∀ t ∈ ts, Covered s t.1) (bound : ∀ t ∈ ts, t.1.length ≤ k) :
    scaledSum (k,ts) * ((worlds s []).card : Int) =
      (2 : Int)^k * ∑ a : Bits s, value (extend s a) ts := by
  classical
  induction ts with
  | nil => simp [scaledSum,value]
  | cons t ps ih =>
    have h := SmallCoverage.mass_exact (F := []) (by simp [Covered]) (scope t List.mem_cons_self) (bound t List.mem_cons_self)
    have cast : (SmallCoverage.mass k ([],t.1) : Int) * ((worlds s []).card : Int) =
        (2 : Int)^k * ((worlds s t.1).card : Int) := by exact_mod_cast (by simpa using h)
    have count : ∑ a : Bits s, indicator t.1 (extend s a) = ((worlds s t.1).card : Int) := by
      rw [Finset.card_eq_sum_ones,Nat.cast_sum]
      simp only [indicator,← mem_worlds,Nat.cast_one]
      rw [← Finset.sum_filter]
      simp
    have head : weighted (k,t) * ((worlds s []).card : Int) =
        (2 : Int)^k * ∑ a : Bits s, value (extend s a) [t] := by
      simp_rw [value_single]
      rw [← Finset.sum_mul,count]
      unfold weighted
      rw [mul_assoc,cast]
      ring
    have split (a : Bits s) : value (extend s a) (t::ps) = value (extend s a) [t] + value (extend s a) ps :=
      value_append (extend s a) [t] ps
    unfold scaledSum at ih ⊢
    simp only [List.map_cons,List.sum_cons,add_mul,split,Finset.sum_add_distrib,mul_add]
    rw [head,ih (fun u hu => scope u (List.mem_cons_of_mem _ hu)) (fun u hu => bound u (List.mem_cons_of_mem _ hu))]

def quot (p : Int × Nat) : Int :=
  if p.1 < 0 then -(p.1.natAbs / p.2 : Nat) else (p.1.natAbs / p.2 : Nat)

theorem quot_exact {d : Nat} (hd : 0 < d) (w : Int) : quot ((d : Int)*w,d) = w := by
  unfold quot
  have magnitude : ((d : Int)*w).natAbs / d = w.natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_div_cancel_left _ hd]
  have sz : 0 < (d : Int) := by exact_mod_cast hd
  rw [magnitude]
  by_cases hw : w < 0
  · rw [ite_eq_left (mul_neg_of_pos_of_neg sz hw),Int.ofNat_natAbs_of_nonpos hw.le,neg_neg]
  · rw [ite_eq_right (not_lt.mpr (mul_nonneg sz.le (not_lt.mp hw))),Int.ofNat_natAbs_of_nonneg (not_lt.mp hw)]

def denomBudget (p : Equations × Table) : Nat := p.1.length + sizeBudget p.2

def anchorWeight (p : Equations × Table) : Int :=
  let k := denomBudget p
  quot (scaledSum (k,p.2),SmallCoverage.mass k ([],p.1))

theorem anchorWeight_exact {H : Equations} {ts : Table} {w : Int} (nonempty : XORSAT.solve H = true)
    (sameValue : ∀ a, value a ts = value a [(H,w)]) :
    anchorWeight (H,ts) = w := by
  let s := (XORSAT.labels ((ts ++ [(H,w)]).flatMap Prod.fst)).toFinset
  let k := denomBudget (H,ts)
  have sizes (t : Entry) (used : t ∈ ts) : t.1.length ≤ k := by
    obtain ⟨xs,ys,h⟩ := List.append_of_mem used
    dsimp [k,denomBudget,sizeBudget]
    rw [h]
    simp
    omega
  have hscope : Covered s H := named (ts ++ [(H,w)]) (H,w) (by simp)
  have hsize : H.length ≤ k := Nat.le_add_right .. 
  have left := scaledSum_exact (k := k) (fun t h => named _ t (List.mem_append_left [(H,w)] h)) sizes
  have right := scaledSum_exact (k := k) (ts := [(H,w)])
    (fun t ht => by obtain rfl := List.mem_singleton.mp ht; exact hscope)
    (fun t ht => by obtain rfl := List.mem_singleton.mp ht; exact hsize)
  simp_rw [sameValue] at left
  have ambient : ((worlds s []).card : Int) ≠ 0 := by
    have positive : 0 < (worlds s []).card :=
      Finset.card_pos.mpr ⟨fun _ => false,by simp [mem_worlds,AffineSystem.Holds]⟩
    exact_mod_cast positive.ne'
  have linear := mul_right_cancel₀ ambient (left.trans right.symm)
  have numerator : scaledSum (k,ts) = w * (SmallCoverage.mass k ([],H) : Int) := by
    simpa [scaledSum,weighted] using linear
  have positive : 0 < SmallCoverage.mass k ([],H) := by simp [SmallCoverage.mass,nonempty,SmallCoverage.scale]
  change quot (scaledSum (k,ts),SmallCoverage.mass k ([],H)) = w
  rw [numerator,mul_comm]
  exact quot_exact positive w

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram
