import ResidualAffinePrivateDenialPair
import ResidualAffineNonnegativeSupportNative

/-! Eliminate an affine direction rather than a single coordinate.
Two denials that both read the direction project to one denial. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations Board)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open DenialRank (value value_zero value_xor xorRow)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins read Local witness_exact witness_none)

set_option maxHeartbeats 3700000
set_option maxRecDepth 16000

def moved (a h : Assignment) : Assignment := fun v => a v + h v

def reading (h : Assignment) (e : Eqn) : Bool := (e.vars.map h).sum

def rowWith (b : Bool) (e : Eqn) : Eqn := ⟨e.vars,b⟩

def zeroRows (f : Equations) : Equations := f.map (rowWith false)

theorem reading_add (a h : Assignment) (e : Eqn) :
    reading (moved a h) e = reading a e + reading h e := by
  change (e.vars.map (fun v => a v + h v)).sum = (e.vars.map a).sum + (e.vars.map h).sum
  rw [List.sum_map_add]

theorem reading_move (a h : Assignment) (e : Eqn) :
    value e (moved a h) = value e a + reading h e := by
  change reading (moved a h) e + e.rhs = (reading a e + e.rhs) + reading h e
  rw [reading_add]
  ac_rfl

theorem moved_twice (a h : Assignment) : moved (moved a h) h = a := by
  funext v
  change a v+h v+h v = a v
  cases a v <;> cases h v <;> rfl

theorem zeroRows_exact (f : Equations) (h : Assignment) :
    (zeroRows f).Holds h ↔ ∀ e ∈ f,reading h e = false := by
  simp only [zeroRows,AffineSystem.Holds,List.forall_mem_map,rowWith,AffineEquation.Holds,reading]

theorem zeroRows_preserve {f : Equations} {h : Assignment} (quiet : (zeroRows f).Holds h)
    (a : Assignment) : f.Holds (moved a h) ↔ f.Holds a := by
  apply forall₂_congr
  intro e used
  rw [← value_zero e (moved a h),← value_zero e a,reading_move,(zeroRows_exact ..).mp quiet e used]
  cases value e a <;> rfl

def direction (fixed : Equations) (e : Eqn) : Bool :=
  XORSAT.solve (rowWith true e :: zeroRows fixed)

theorem direction_exact (fixed : Equations) (e : Eqn) :
    direction fixed e = true ↔ ∃ h : Assignment,(zeroRows fixed).Holds h ∧ reading h e = true := by
  rw [direction,XORSAT.solve_eq_true_iff]
  simp only [XORSAT.Satisfiable,PairHalf.holds_cons,AffineEquation.Holds,rowWith,reading,and_comm]

private theorem zeroRows_add {fixed : Equations} {a b : Assignment}
    (ha : (zeroRows fixed).Holds a) (hb : (zeroRows fixed).Holds b) :
    (zeroRows fixed).Holds (moved a b) := by
  refine (zeroRows_exact ..).mpr fun e he => ?_
  rw [reading_add,(zeroRows_exact ..).mp ha e he,(zeroRows_exact ..).mp hb e he]
  rfl

theorem joint_direction (fixed : Equations) (p q : Eqn) :
    XORSAT.Satisfiable (rowWith true p :: rowWith true q :: zeroRows fixed) ↔
      direction fixed p = true ∧ direction fixed q = true := by
  constructor
  · rintro ⟨h,model⟩
    obtain ⟨hp,hq,hrest⟩ := (PairHalf.holds_cons ..).mp model |>.imp_right ((PairHalf.holds_cons ..).mp)
    exact ⟨(direction_exact ..).mpr ⟨h,hrest,hp⟩,(direction_exact ..).mpr ⟨h,hrest,hq⟩⟩
  · rintro ⟨dp,dq⟩
    obtain ⟨a,ha,pa⟩ := (direction_exact ..).mp dp
    obtain ⟨b,hb,qb⟩ := (direction_exact ..).mp dq
    have mk (h : Assignment) (quiet : (zeroRows fixed).Holds h)
        (pYes : reading h p = true) (qYes : reading h q = true) :
        XORSAT.Satisfiable (rowWith true p :: rowWith true q :: zeroRows fixed) :=
      ⟨h,(PairHalf.holds_cons ..).mpr ⟨pYes,(PairHalf.holds_cons ..).mpr ⟨qYes,quiet⟩⟩⟩
    by_cases qa : reading a q = true
    · exact mk a ha pa qa
    · by_cases pb : reading b p = true
      · exact mk b hb pb qb
      · exact mk (moved a b) (zeroRows_add ha hb)
          (by rw [reading_add,pa,Bool.eq_false_iff.mpr pb]; rfl)
          (by rw [reading_add,Bool.eq_false_iff.mpr qa,qb]; rfl)

private theorem plus_xor (ns : List Nat) (e p : Eqn) :
    AffineRows.plus ns e p = AffineRows.canonical ns (xorRow e p) := by
  have coefficient : XORSAT.coefficient (e.vars ++ p.vars) =
      fun v => XORSAT.coefficient e.vars v + XORSAT.coefficient p.vars v := by
    funext v
    simp only [XORSAT.coefficient,List.map_append,List.sum_append]
  unfold AffineRows.plus AffineRows.canonical xorRow
  dsimp only
  rw [coefficient]

private theorem plus_value {ns : List Nat} (unique : ns.Nodup) {e p : Eqn}
    (es : e.vars ⊆ ns) (ps : p.vars ⊆ ns) (a : Assignment) :
    value (AffineRows.plus ns e p) a = value e a + value p a := by
  have inside : (xorRow e p).vars ⊆ ns := fun _ used => (List.mem_append.mp used).elim (fun h => es h) (fun h => ps h)
  have same := (AffineRows.canonical_eval (xorRow e p) unique inside a)
  rw [← value_zero,← value_zero, value_xor] at same
  rw [plus_xor]
  cases left : value (AffineRows.canonical ns (xorRow e p)) a <;>
    cases right : (value e a + value p a) <;> simp_all

def clear (ns : List Nat) (h : Assignment) (p e : Eqn) : Eqn :=
  if reading h e then AffineRows.plus ns e p else e

def projected (ns : List Nat) (h : Assignment) (p : Eqn) (d : Equations) : Equations :=
  AffineRows.trim (d.map (clear ns h p))

theorem projected_fibre {ns : List Nat} {d : Equations} {h : Assignment} {p : Eqn}
    (unique : ns.Nodup) (inside : Board ns d) (hp : p ∈ d) (pOn : reading h p = true)
    (a : Assignment) (b : Bool) :
    d.Holds (if b then moved a h else a) ↔ (projected ns h p d).Holds a ∧ value p a = b := by
  have measure (e : Eqn) :
      value e (if b then moved a h else a) = value e a + (b && reading h e) := by
    cases b
    · simp only [Bool.false_eq_true,ite_false,Bool.false_and]
      cases value e a <;> rfl
    · exact reading_move a h e
  have clearValue (e : Eqn) (used : e ∈ d) :
      value (clear ns h p e) a = value e a + (value p a && reading h e) := by
    cases toggle : reading h e
    · simp only [clear,toggle,Bool.false_eq_true,ite_false,Bool.and_false]
      cases value e a <;> rfl
    · simp only [clear,toggle,ite_true,Bool.and_true]
      exact plus_value unique (inside e used).subset (inside p hp).subset a
  have pivot : value p (if b then moved a h else a) = false ↔ value p a = b := by
    rw [measure,pOn,Bool.and_true]
    cases value p a <;> cases b <;> decide
  rw [projected,AffineRows.trim_eval]
  constructor
  · intro all
    have phase := pivot.mp ((value_zero ..).mpr (all p hp))
    refine ⟨?_,phase⟩
    intro e used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    apply (value_zero ..).mp
    rw [clearValue r hr,phase,← measure]
    exact (value_zero ..).mpr (all r hr)
  · rintro ⟨restricted,phase⟩ e used
    have rule := (value_zero ..).mpr (restricted _ (List.mem_map_of_mem used))
    rw [clearValue e used,phase,← measure] at rule
    exact (value_zero ..).mp rule

def merge (ns : List Nat) (h : Assignment) (d e : Equations) (p q : Eqn) : Equations :=
  AffinePrivateDenialPair.clash ns p q :: (projected ns h p d ++ projected ns h q e)

theorem merge_exact {ns : List Nat} {d e : Equations} {h : Assignment} {p q : Eqn}
    (unique : ns.Nodup) (dScope : Board ns d) (eScope : Board ns e)
    (pd : p ∈ d) (qe : q ∈ e) (ph : reading h p = true) (qh : reading h q = true)
    (a : Assignment) :
    ¬ (merge ns h d e p q).Holds a ↔
      ∃ b : Bool, ¬ d.Holds (if b then moved a h else a) ∧ ¬ e.Holds (if b then moved a h else a) := by
  have clash : (AffinePrivateDenialPair.clash ns p q).Holds a ↔ value p a ≠ value q a := by
    rw [AffinePrivateDenialPair.clash_as_plus,AffineWidthTwo.negate_exact,
      ← value_zero,plus_value unique (dScope p pd).subset (eScope q qe).subset]
    cases value p a <;> cases value q a <;> decide
  simp only [merge,PairHalf.holds_cons,holds_append,clash,
    projected_fibre unique dScope pd ph,projected_fibre unique eScope qe qh,Bool.exists_bool]
  cases value p a <;> cases value q a <;> simp <;> tauto

theorem merge_board {ns : List Nat} {d e : Equations} {h : Assignment} {p q : Eqn}
    (dScope : Board ns d) (eScope : Board ns e) : Board ns (merge ns h d e p q) := by
  have keep {f : Equations} (fits : Board ns f) (r : Eqn) : Board ns (projected ns h r f) := by
    intro x used
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp used)).1
    unfold clear
    split
    · exact List.filter_sublist
    · exact fits y hy
  intro r used
  rcases List.mem_cons.mp used with rfl | rest
  · exact AffinePrivateDenialPair.clash_scope .. 
  · exact (List.mem_append.mp rest).elim (keep dScope p r) (keep eScope q r)

private theorem projected_short {ns : List Nat} {d : Equations} {h : Assignment} {p : Eqn}
    (hp : p ∈ d) (ph : reading h p = true) : (projected ns h p d).length < d.length := by
  have clearSelf : clear ns h p p = ⟨[],false⟩ := by
    have zero (x : Nat) : XORSAT.coefficient p.vars x + XORSAT.coefficient p.vars x = false := by
      cases XORSAT.coefficient p.vars x <;> rfl
    simp only [clear,ph,ite_true,AffineRows.plus,zero,List.filter_false,BooleanRing.add_self]
    rfl
  let rs := d.map (clear ns h p)
  have trivial : ¬ AffineRows.nontrivial (clear ns h p p) = true := by simp [clearSelf,AffineRows.nontrivial]
  have small : (rs.filter AffineRows.nontrivial).length < rs.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨_,List.mem_map_of_mem hp,trivial⟩
  have le := (List.dedup_sublist (rs.filter AffineRows.nontrivial)).length_le
  exact le.trans_lt (by simpa [rs] using small)

theorem merge_short {ns : List Nat} {d e : Equations} {h : Assignment} {p q : Eqn}
    (pd : p ∈ d) (qe : q ∈ e) (ph : reading h p = true) (qh : reading h q = true) :
    (merge ns h d e p q).length < d.length+e.length := by
  have left := projected_short (ns := ns) pd ph
  have right := projected_short (ns := ns) qe qh
  simp only [merge,List.length_cons,List.length_append]
  omega

#print axioms zeroRows_exact
#print axioms zeroRows_preserve
#print axioms direction_exact
#print axioms joint_direction
#print axioms projected_fibre
#print axioms merge_exact
#print axioms merge_board
#print axioms merge_short

end CanonicalResidual.PhaseJoin.AffineDenialOrbit
