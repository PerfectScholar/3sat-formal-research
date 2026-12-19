import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathUnorderedClass
import ResidualAffineAdaptiveOrbitNative

/-! Choose parity witnesses jointly before deciding any shared exterior bits. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineDenialFusion.PhaseCover.Adaptive.Orbit (kernel)
open AffineTriangularPivots (xor_board)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def parity (e : Eqn) (a : Assignment) : Bool := (e.vars.map a).sum
def values (es : Equations) (a : Assignment) : List Bool := es.map (fun e => parity e a)
def targets (es : Equations) : List Bool := es.map (·.rhs)

def free (h es : Equations) (e : Eqn) : Bool :=
  XORSAT.solve (⟨e.vars,true⟩ :: kernel (h ++ es))

def Universal (h es : Equations) : Prop :=
  ∀ bits : List Bool,bits.length = es.length → ∃ a : Assignment,h.Holds a ∧ values es a = bits

theorem free_exact (h es : Equations) (e : Eqn) :
    free h es e = true ↔ ∃ d : Assignment,parity e d = true ∧
      (∀ r ∈ h,parity r d = false) ∧ ∀ r ∈ es,parity r d = false := by
  simp only [free,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,AffineSystem.Holds,List.forall_mem_cons,
    kernel,List.forall_mem_map,List.forall_mem_append,AffineEquation.Holds,parity]

theorem values_holds (es : Equations) (a : Assignment) : values es a = targets es ↔ es.Holds a := by
  induction es with
  | nil => simp [values,targets,AffineSystem.Holds]
  | cons e es ih =>
    simp only [values,targets,List.map_cons,List.cons.injEq,AffineSystem.Holds,List.forall_mem_cons]
    exact and_congr Iff.rfl ih

private theorem parity_xor (e : Eqn) (a d : Assignment) :
    parity e (FlipNormalization.xor a d) = parity e a + parity e d := by
  change (e.vars.map (fun v => a v + d v)).sum = _
  exact List.sum_map_add

private theorem values_equal {es : Equations} {a b : Assignment} (eq : values es a = values es b)
    {e : Eqn} (used : e ∈ es) : parity e a = parity e b := by
  induction es with
  | nil => exact (List.not_mem_nil used).elim
  | cons first rest ih =>
    obtain ⟨head,tail⟩ := List.cons.inj eq
    rcases List.mem_cons.mp used with rfl | more
    · exact head
    · exact ih tail more

theorem universal_nil (h : Equations) : Universal h [] ↔ XORSAT.Satisfiable h := by
  constructor
  · intro all
    obtain ⟨a,ha,_⟩ := all [] rfl
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩ bits n
    have nil := List.length_eq_zero_iff.mp n
    exact ⟨a,ha,nil.symm⟩

theorem universal_cons (h es : Equations) (e : Eqn) :
    Universal h (e::es) ↔ Universal h es ∧ free h es e = true := by
  constructor
  · intro all
    constructor
    · intro bits bound
      obtain ⟨a,ha,values⟩ := all (false::bits) (by simp [bound])
      exact ⟨a,ha,(List.cons.inj values).2⟩
    · let bits := List.replicate es.length false
      obtain ⟨a,ha,ca⟩ := all (false::bits) (by simp [bits])
      obtain ⟨b,hb,cb⟩ := all (true::bits) (by simp [bits])
      obtain ⟨ea,va⟩ := List.cons.inj ca
      obtain ⟨eb,vb⟩ := List.cons.inj cb
      apply (free_exact h es e).mpr
      refine ⟨FlipNormalization.xor a b,?_,?_,?_⟩
      · change parity e a = false at ea
        change parity e b = true at eb
        rw [parity_xor,ea,eb]
        rfl
      · intro r used
        have left := ha r used
        have right := hb r used
        change parity r a = r.rhs at left
        change parity r b = r.rhs at right
        rw [parity_xor,left,right]
        cases r.rhs <;> rfl
      · intro r used
        have same := values_equal (va.trans vb.symm) used
        rw [parity_xor,same]
        cases parity r b <;> rfl
  · rintro ⟨tail,yes⟩ bits count
    cases bits with
    | nil => simp at count
    | cons chosen rest =>
      obtain ⟨a,ha,haRest⟩ := tail rest (Nat.succ.inj count)
      by_cases fits : parity e a = chosen
      · exact ⟨a,ha,(List.cons.injEq ..).mpr ⟨fits,haRest⟩⟩
      · obtain ⟨d,pivot,ambient,unchanged⟩ := (free_exact h es e).mp yes
        refine ⟨FlipNormalization.xor a d,xor_board ha ambient,?_⟩
        apply (List.cons.injEq ..).mpr
        constructor
        · change parity e (FlipNormalization.xor a d) = chosen
          rw [parity_xor,pivot]
          cases h : parity e a <;> cases chosen <;> simp_all <;> decide
        · change values es (FlipNormalization.xor a d) = rest
          rw [← haRest,values,values]
          exact List.map_congr_left (fun r hr => by
            rw [parity_xor,unchanged r hr]
            exact add_zero (parity r a))

def independent (h es : Equations) : Bool :=
  es.zipIdx.all (fun p => free h (es.drop (p.2+1)) p.1)

theorem independent_at (h es : Equations) :
    independent h es = true ↔ ∀ i (hi : i < es.length),free h (es.drop (i+1)) (es[i]'hi) = true := by
  rw [independent,List.all_eq_true]
  constructor
  · intro all i hi
    exact all (es[i],i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))
  · rintro all ⟨e,i⟩ real
    have read : es[i]? = some e := List.mem_zipIdx_iff_getElem?.mp real
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp read
    exact all i hi

private theorem independent_cons (h es : Equations) (e : Eqn) :
    independent h (e::es) = true ↔ free h es e = true ∧ independent h es = true := by
  rw [independent_at,independent_at]
  constructor
  · intro all
    exact ⟨all 0 (by simp),fun i hi => all (i+1) (by simpa using hi)⟩
  · rintro ⟨first,tail⟩ i hi
    cases i
    · exact first
    · exact tail _ (by simpa using hi)

theorem independence_exact (h es : Equations) :
    Universal h es ↔ XORSAT.Satisfiable h ∧ independent h es = true := by
  induction es with
  | nil => simpa [independent] using universal_nil h
  | cons e es ih =>
    rw [universal_cons,ih,independent_cons]
    tauto

def offers (t : Track) : Equations := (denial t).map AffineWidthTwo.negate

theorem offers_exact (t : Track) (a : Assignment) :
    keeps a t = true ↔ ∃ e ∈ offers t,e.Holds a := by
  classical
  rw [keeps_exact]
  simp only [denial,AffineSystem.Holds,List.forall_mem_map]
  constructor
  · intro no
    push Not at no
    obtain ⟨p,present,denied⟩ := no
    exact ⟨AffineWidthTwo.negate (equality p),List.mem_map_of_mem (List.mem_map_of_mem present),
      (AffineWidthTwo.negate_exact _ _).mpr denied⟩
  · rintro ⟨e,used,works⟩ all
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact (AffineWidthTwo.negate_exact _ _).mp works (all p hp)

def covers (ts : Bank) (es : Equations) : Bool := ts.all (fun t => (offers t).any es.contains)

theorem covers_exact (ts : Bank) (es : Equations) :
    covers ts es = true ↔ ∀ t ∈ ts,∃ e ∈ offers t,e ∈ es := by
  simp only [covers,List.all_eq_true,List.any_eq_true,List.contains_iff_mem]

theorem witnessed {q : Query} {es : Equations}
    (ambient : XORSAT.Satisfiable q.1) (spans : independent q.1 es = true) (seen : covers q.2 es = true) :
    Satisfiable q := by
  have all := (independence_exact q.1 es).mpr ⟨ambient,spans⟩
  obtain ⟨a,ha,sig⟩ := all (targets es) (by simp [targets])
  have yes := (values_holds es a).mp sig
  refine ⟨a,ha,fun t ht => (offers_exact t a).mpr ?_⟩
  obtain ⟨e,inOffers,inSet⟩ := (covers_exact q.2 es).mp seen t ht
  exact ⟨e,inOffers,yes e inSet⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness
