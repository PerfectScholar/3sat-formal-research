import ResidualTernaryAffineRelativeUnitsNative
import Mathlib.Algebra.BigOperators.Ring.List

/-! A list of live affine alternatives has a common affine summary using homogeneous copies. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineWidthTwo (implies implies_exact)
open PhaseJoin.AffineClauseLearning (pin_exact)

abbrev Systems := List Equations

def reads (e : Eqn) (a : Assignment) : Bool := (e.vars.map a).sum

def visible (v : Nat) : Nat := 2*v

def marker (i : Nat) : Nat := 4*i+3

def copy (i v : Nat) : Nat := 4*Nat.pair i v+1

def liftRow (e : Eqn) : Eqn := ⟨e.vars.map visible,e.rhs⟩

def homogeneous (i : Nat) (e : Eqn) : Eqn :=
  let xs := e.vars.map (copy i)
  ⟨if e.rhs then marker i :: xs else xs,false⟩

def indices (fs : Systems) : List Nat := List.range fs.length

def oddRow (fs : Systems) : Eqn := ⟨(indices fs).map marker,true⟩

def wire (fs : Systems) (v : Nat) : Eqn :=
  ⟨visible v :: (indices fs).map (fun i => copy i v),false⟩

def packLive (ns : Names) (fs : Systems) : Equations :=
  oddRow fs :: (ns.map (wire fs) ++ fs.zipIdx.flatMap (fun p => p.1.map (homogeneous p.2)))

def liveSystems (fs : Systems) : Systems := fs.filter XORSAT.solve

def pack (ns : Names) (fs : Systems) : Equations := packLive ns (liveSystems fs)

private theorem sum_bits (a b : Bool) : a+b = false ↔ a = b := by cases a <;> cases b <;> decide

private theorem falseZero : (false : Bool) = 0 := rfl

private theorem scalar_bits (a b : Bool) : a+b = false ↔ b = a := by
  rw [sum_bits,eq_comm]

theorem homogeneous_exact (i : Nat) (e : Eqn) (b : Assignment) :
    (homogeneous i e).Holds b ↔ reads e (b ∘ copy i) = b (marker i) * e.rhs := by
  cases pol : e.rhs
  · simp [homogeneous,AffineEquation.Holds,reads,pol,List.map_map,falseZero]
  · simp only [homogeneous,AffineEquation.Holds,reads,pol,ite_true,List.map_cons,List.sum_cons,List.map_map]
    rw [scalar_bits,show (true : Bool) = 1 from rfl,mul_one]

theorem liftRow_exact (e : Eqn) (b : Assignment) : (liftRow e).Holds b ↔ e.Holds (b ∘ visible) := by
  simp [liftRow,AffineEquation.Holds,List.map_map]

theorem packLive_exact (ns : Names) (fs : Systems) (b : Assignment) :
    (packLive ns fs).Holds b ↔
      ((indices fs).map (b ∘ marker)).sum = true ∧
      (∀ v ∈ ns, b (visible v) = ((indices fs).map (fun i => b (copy i v))).sum) ∧
      ∀ p ∈ fs.zipIdx, ∀ e ∈ p.1, reads e (b ∘ copy p.2) = b (marker p.2) * e.rhs := by
  simp only [packLive,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_map,List.forall_mem_flatMap,homogeneous_exact]
  constructor <;> rintro ⟨h,read,each⟩
  · exact ⟨by simpa [oddRow,AffineEquation.Holds,List.map_map] using h,
    fun v hv => by
      have x := read v hv
      simpa [wire,AffineEquation.Holds,List.map_map,sum_bits,Function.comp_def] using x,each⟩
  · exact ⟨by simpa [oddRow,AffineEquation.Holds,List.map_map] using h,
    fun v hv => by simpa [wire,AffineEquation.Holds,List.map_map,sum_bits,Function.comp_def] using read v hv,each⟩

private theorem sum_pick (is : List Nat) (unique : is.Nodup) (j : Nat) (b : Bool) :
    (is.map (fun i => if i = j then b else false)).sum = if j ∈ is then b else false := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp unique
    rw [List.map_cons,List.sum_cons,ih tail]
    by_cases equal : i = j
    · subst i
      simp [away,falseZero]
    · simp [equal,Ne.symm equal,falseZero]

private def place (a : Assignment) (j : Nat) : Assignment := fun n =>
  if n % 2 = 0 then a (n/2)
  else if n % 4 = 1 then
    let p := Nat.unpair (n/4)
    if p.1 = j then a p.2 else false
  else decide (n/4 = j)

private theorem place_visible (a : Assignment) (j v : Nat) : place a j (visible v) = a v := by
  unfold place visible
  rw [ite_eq_left (by omega),show 2*v/2 = v by omega]

private theorem place_marker (a : Assignment) (j i : Nat) :
    place a j (marker i) = decide (i = j) := by
  unfold place marker
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show (4*i+3)/4 = i by omega]

private theorem place_copy (a : Assignment) (j i v : Nat) :
    place a j (copy i v) = if i = j then a v else false := by
  unfold place copy
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show (4*Nat.pair i v+1)/4 = Nat.pair i v by omega,Nat.unpair_pair]

theorem lift_model {fs : Systems} {s : Equations} (used : s ∈ fs) (ns : Names) {a : Assignment}
    (model : s.Holds a) :
    ∃ b : Assignment, (packLive ns fs).Holds b ∧ ∀ v, b (visible v) = a v := by
  obtain ⟨j,lt,atJ⟩ := List.mem_iff_getElem.mp used
  have found : fs[j]? = some s := by rw [List.getElem?_eq_getElem lt,atJ]
  have inside : j ∈ indices fs := List.mem_range.mpr lt
  let b := place a j
  refine ⟨b,(packLive_exact ..).mpr ⟨?_,?_,?_⟩,place_visible a j⟩
  · have row : (indices fs).map (b ∘ marker) =
        (indices fs).map (fun i => if i = j then true else false) := by
      apply List.map_congr_left
      intro i _
      change place a j (marker i) = _
      rw [place_marker]
      by_cases h : i = j <;> simp [h]
    rw [row,sum_pick (indices fs) List.nodup_range,ite_eq_left inside]
  · intro v _
    have row : (indices fs).map (fun i => b (copy i v)) =
        (indices fs).map (fun i => if i = j then a v else false) :=
      List.map_congr_left (fun i _ => place_copy a j i v)
    change place a j (visible v) = _
    rw [place_visible,row,sum_pick (indices fs) List.nodup_range,ite_eq_left inside]
  · rintro ⟨t,i⟩ index e he
    have other := List.mk_mem_zipIdx_iff_getElem?.mp index
    have read : b ∘ copy i = fun v => if i = j then a v else false := funext (place_copy a j i)
    rw [read,show b (marker i) = decide (i = j) from place_marker a j i]
    by_cases here : i = j
    · subst i
      have eq : t = s := Option.some.inj (other.symm.trans found)
      subst t
      have holds : reads e a = e.rhs := model e he
      simpa [← Bool.one_eq_true] using holds
    · simp [here,reads,falseZero]

private theorem reads_add (e : Eqn) (a b : Assignment) :
    reads e (fun v => a v+b v) = reads e a+reads e b := List.sum_map_add

theorem scalar_consequence {s : Equations} {e : Eqn} {a : Assignment} {bit : Bool}
    (live : XORSAT.Satisfiable s) (scaled : ∀ d ∈ s, reads d a = bit*d.rhs)
    (law : ∀ b : Assignment, s.Holds b → e.Holds b) :
    reads e a = bit*e.rhs := by
  cases bit
  · obtain ⟨b,hb⟩ := live
    have moved : s.Holds (fun v => b v + a v) := by
      intro d hd
      change reads d (fun v => b v + a v) = d.rhs
      have base : reads d b = d.rhs := hb d hd
      rw [reads_add,base,scaled d hd,show (false : Bool) = 0 from rfl,zero_mul,add_zero]
    have this : reads e (fun v => b v + a v) = e.rhs := law _ moved
    have base : reads e b = e.rhs := law b hb
    rw [reads_add,base] at this
    have gone := add_left_cancel (this.trans (add_zero e.rhs).symm)
    simpa only [falseZero,zero_mul] using gone
  · have h : s.Holds a := by
      intro d hd
      change reads d a = d.rhs
      simpa only [← Bool.one_eq_true,one_mul] using scaled d hd
    have law' : reads e a = e.rhs := law a h
    simpa only [← Bool.one_eq_true,one_mul] using law'

private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [List.sum_map_add,ih]

theorem packLive_consequence {fs : Systems} (satisfiable : ∀ s ∈ fs, XORSAT.Satisfiable s)
    {ns : Names} {e : Eqn} (scope : e.vars ⊆ ns)
    (law : ∀ s ∈ fs, ∀ a : Assignment, s.Holds a → e.Holds a)
    {b : Assignment} (model : (packLive ns fs).Holds b) :
    (liftRow e).Holds b := by
  obtain ⟨odd,wires,copies⟩ := (packLive_exact ..).mp model
  have scalars (i : Nat) (hi : i ∈ indices fs) :
      reads e (b ∘ copy i) = b (marker i) * e.rhs := by
    have idx := List.mem_range.mp hi
    have seen : (fs[i],i) ∈ fs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem idx)
    exact scalar_consequence (satisfiable _ (List.getElem_mem idx)) (copies _ seen)
      (law _ (List.getElem_mem idx))
  have mapWire : e.vars.map (b ∘ visible) =
      e.vars.map (fun v => ((indices fs).map (fun i => b (copy i v))).sum) :=
    List.map_congr_left (fun v hv => wires v (scope hv))
  have mapScale : (indices fs).map (fun i => reads e (b ∘ copy i)) =
      (indices fs).map (fun i => b (marker i) * e.rhs) :=
    List.map_congr_left scalars
  apply (liftRow_exact _ _).mpr
  change (e.vars.map (b ∘ visible)).sum = e.rhs
  rw [mapWire,sum_swap]
  change ((indices fs).map (fun i => reads e (b ∘ copy i))).sum = e.rhs
  rw [mapScale,List.sum_map_mul_right]
  change ((indices fs).map (b ∘ marker)).sum * e.rhs = e.rhs
  rw [odd,show (true : Bool) = 1 from rfl,one_mul]

theorem pack_consequence_iff (ns : Names) (fs : Systems) (e : Eqn) (scope : e.vars ⊆ ns) :
    (∀ b : Assignment, (pack ns fs).Holds b → (liftRow e).Holds b) ↔
      ∀ s ∈ fs, ∀ a : Assignment, s.Holds a → e.Holds a := by
  constructor
  · intro law s used a model
    have kept : s ∈ liveSystems fs :=
      List.mem_filter.mpr ⟨used,(XORSAT.solve_eq_true_iff s).mpr ⟨a,model⟩⟩
    obtain ⟨b,holds,visibleReads⟩ := lift_model kept ns model
    have eq : b ∘ visible = a := funext visibleReads
    simpa only [liftRow_exact,eq] using law b holds
  · intro law b model
    apply packLive_consequence (fs := liveSystems fs) (ns := ns) (fun s used =>
      (XORSAT.solve_eq_true_iff s).mp (List.mem_filter.mp used).2) scope _ model
    exact fun s used => law s (List.mem_filter.mp used).1

def ask (board : Equations) (e : Eqn) : Bool := implies (board,liftRow e)

theorem ask_exact (ns : Names) (fs : Systems) (e : Eqn) (scope : e.vars ⊆ ns) :
    ask (pack ns fs) e = true ↔ ∀ s ∈ fs, ∀ a : Assignment, s.Holds a → e.Holds a :=
  (implies_exact ..).trans (pack_consequence_iff ns fs e scope)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
