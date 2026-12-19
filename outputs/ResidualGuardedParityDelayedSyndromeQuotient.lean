import ResidualGuardedParityDelayedSyndromeRank
import ResidualGuardedParityDelayedSyndromeParallel

/-! The common homogeneous kernel lets one detect exact periods in a finite quotient. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Periods (linear linear_add)
open Cslib.Logic.PL

def basis (f : Factor) : Equations := GuardBasis.compact (Parallels.directions f.2.flatten)

def read (f : Factor) (a : Assignment) : Bits := signature f.1 (basis f) a

def shift (a b : Assignment) : Assignment := fun i => a i + b i

theorem linear_shift (vs : List Nat) (a b : Assignment) :
    linear vs (shift a b) = linear vs a + linear vs b := linear_add ..

theorem shift_twice (a b : Assignment) : shift (shift a b) b = a := by
  funext i
  change (a i + b i) + b i = a i
  cases a i <;> cases b i <;> rfl

theorem add_twice {s t : Bits} (size : s.length = t.length) : add (add s t) t = s := by
  induction s generalizing t with
  | nil => rfl
  | cons b s ih =>
    cases t with
    | nil => simp at size
    | cons c t =>
      have head : (b+c)+c=b := by cases b <;> cases c <;> decide
      simp only [add,List.zipWith_cons_cons,head]
      exact congrArg (b::·) (ih (Nat.succ.inj size))

theorem signature_shift (ns : List Nat) (G : Equations) (a d : Assignment) :
    signature ns G (shift a d) = add (signature ns G a) (signature ns G d) := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    simp only [signature,List.map_cons,add,List.zipWith_cons_cons] at ih ⊢
    exact congrArg₂ List.cons (linear_add (restrict ns e) a d) ih

theorem read_length (f : Factor) (a : Assignment) : (read f a).length = (basis f).length :=
  List.length_map _

theorem read_shift (f : Factor) (a d : Assignment) : read f (shift a d) = add (read f a) (read f d) :=
  signature_shift ..

theorem basis_scope {f : Factor} (valid : Scoped f) : Affine.scope f.1 (basis f) := by
  intro e he v hv
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp (GuardBasis.compact_sub _ he)
  obtain ⟨F,hF,hr⟩ := List.mem_flatten.mp used
  exact valid F hF r hr v hv

theorem row_value {f : Factor} (valid : Scoped f) {e : Eqn} (he : e ∈ basis f) (a : Assignment) :
    value f.1 e a = linear e.vars a := by
  unfold value restrict linear
  rw [List.filter_eq_self.mpr (fun v hv => List.contains_iff_mem.mpr (basis_scope valid e he v hv))]

theorem local_congr_read {f : Factor} (valid : Scoped f) {a b : Assignment} (same : read f a = read f b) :
    Local f a ↔ Local f b := by
  have kernel : (basis f).Holds (shift a b) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have eMem := List.getElem_mem hi
    have observed : value f.1 (basis f)[i] a = value f.1 (basis f)[i] b := by
      have bits := congrArg (fun s : Bits => s[i]?) same
      simpa only [read,signature,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
        Option.some.injEq] using bits
    have off : (basis f)[i].rhs = false := by
      obtain ⟨r,_,hr⟩ := List.mem_map.mp (GuardBasis.compact_sub _ eMem)
      rw [← hr]
      rfl
    change linear (basis f)[i].vars (shift a b) = _
    rw [linear_shift,off,← row_value valid eMem a,← row_value valid eMem b,observed]
    cases value f.1 (basis f)[i] b <;> decide
  have full := (GuardBasis.compact_exact _ _).mp kernel
  have agree (F : Equations) (hF : F ∈ f.2) (e : Eqn) (he : e ∈ F) :
      linear e.vars a = linear e.vars b := by
    have hr := full (Parallels.zeroRow e) (List.mem_map_of_mem (List.mem_flatten.mpr ⟨F,hF,he⟩))
    change linear e.vars (shift a b) = false at hr
    rw [linear_shift] at hr
    exact (show ∀ x y : Bool, x+y=false → x=y from fun x y => by cases x <;> cases y <;> decide) _ _ hr
  constructor
  · rintro ⟨F,hF,sat⟩
    exact ⟨F,hF,fun e he => (agree F hF e he).symm.trans (sat e he)⟩
  · rintro ⟨F,hF,sat⟩
    exact ⟨F,hF,fun e he => (agree F hF e he).trans (sat e he)⟩

def points (f : Factor) : List Bits := localTable (basis f) f

theorem points_length (f : Factor) : (points f).length ≤ 2^(basis f).length := localTable_bound ..

theorem points_exact {f : Factor} (valid : Scoped f) (a : Assignment) :
    read f a ∈ points f ↔ Local f a := by
  rw [points,localTable_exact]
  constructor
  · rintro ⟨b,sat,same⟩
    exact (local_congr_read valid same).mp sat
  · exact fun sat => ⟨a,sat,rfl⟩

theorem point_width {f : Factor} {s : Bits} (inTable : s ∈ points f) : s.length = (basis f).length :=
  (words_exact ..).mp (List.mem_filter.mp inTable).1

def stable (ps : List Bits) (t : Bits) : Bool := ps.all (fun s => ps.contains (add s t))

def periods (f : Factor) : List Bits :=
  let ps := points f
  (words (basis f).length).filter (stable ps)

theorem periods_length (f : Factor) : (periods f).length ≤ 2^(basis f).length :=
  (List.length_filter_le _ _).trans_eq (words_length _)

theorem period_width {f : Factor} {t : Bits} (ht : t ∈ periods f) : t.length = (basis f).length :=
  (words_exact ..).mp (List.mem_filter.mp ht).1

theorem period_moves {f : Factor} {s t : Bits} (ht : t ∈ periods f) (same : s.length = t.length) :
    s ∈ points f ↔ add s t ∈ points f := by
  have forward (u : Bits) (hu : u ∈ points f) : add u t ∈ points f :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp ht).2 u hu)
  refine ⟨forward s,fun h => ?_⟩
  simpa only [add_twice same] using forward _ h

theorem period_iff {f : Factor} (valid : Scoped f) (d : Assignment) :
    read f d ∈ periods f ↔ ∀ a, Local f a ↔ Local f (shift a d) := by
  constructor
  · intro inside a
    rw [← points_exact valid a,← points_exact valid (shift a d),read_shift]
    exact period_moves inside ((read_length f a).trans (read_length f d).symm)
  · intro invariant
    apply List.mem_filter.mpr
    refine ⟨(words_exact ..).mpr (read_length f d),List.all_eq_true.mpr ?_⟩
    intro s hs
    obtain ⟨a,sat,rfl⟩ := (localTable_exact ..).mp hs
    apply List.contains_iff_mem.mpr
    change add (read f a) (read f d) ∈ points f
    rw [← read_shift]
    exact (points_exact valid _).mpr ((invariant a).mp sat)

#print axioms local_congr_read
#print axioms period_moves
#print axioms period_iff

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient
