import ResidualAffinePhaseMaskSignedCoverCount
import ResidualColourPairRigidAffineNative

/-! Merge equally weighted, disjoint parallel affine sets before reading another clause. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

abbrev Indexed := Entry × Nat
abbrev Pair := Indexed × Indexed

def compatible (p : Entry × Entry) : Bool :=
  decide (p.1.2 = p.2.2) &&
    (Parallels.parallel p.1.1 p.2.1 && (live p.2 && !XORSAT.solve (p.1.1 ++ p.2.1)))

def joined (p : Entry × Entry) : Entry := (Parallels.join p.1.1 p.2.1,p.1.2)

theorem join_value {x y : Entry} (hit : compatible (x,y) = true) (a : Assignment) :
    value a [joined (x,y)] = value a [x,y] := by
  classical
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hit
  obtain ⟨weight,parallel,liveY,clash⟩ := hit
  have union := Parallels.join_exact x.1 y.1 parallel liveY a
  have disjoint : ¬ (x.1.Holds a ∧ y.1.Holds a) := fun both =>
    Bool.false_ne_true (clash.symm.trans ((XORSAT.solve_eq_true_iff _).mpr ⟨a,(holds_append ..).mpr both⟩))
  simp only [value,joined,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,indicator,union]
  by_cases hx : x.1.Holds a <;> by_cases hy : y.1.Holds a <;> simp_all

def choices (ts : Table) : List Pair :=
  let tags := ts.zipIdx
  tags.flatMap fun x => tags.map (x, ·)

def eligible (p : Pair) : Bool :=
  decide (p.1.2 < p.2.2) && compatible (p.1.1,p.2.1)

def pick (ts : Table) : Option Pair := (choices ts).find? eligible

theorem choices_exact {ts : Table} {p : Pair} :
    p ∈ choices ts ↔ p.1 ∈ ts.zipIdx ∧ p.2 ∈ ts.zipIdx := by
  rcases p with ⟨x,y⟩
  simp [choices,List.mem_flatMap]

theorem pick_none (ts : Table) :
    pick ts = none ↔ ∀ p ∈ choices ts, eligible p = false := by
  simpa only [pick,Bool.eq_false_iff] using (List.find?_eq_none (p := eligible) (l := choices ts))

def replace (p : Table × Pair) : Table :=
  ((p.1.eraseIdx p.2.2.2).eraseIdx p.2.1.2) ++ [joined (p.2.1.1,p.2.2.1)]

def fuseOnce (ts : Table) : Option Table := (pick ts).map (fun p => replace (ts,p))

private theorem pull {α : Type} {xs : List α} {i : Nat} {x : α} (here : xs[i]? = some x) :
    (x :: xs.eraseIdx i).Perm xs := by
  induction xs generalizing i with
  | nil => simp at here
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at here
      subst x
      exact List.Perm.refl _
    | succ i =>
      simp only [List.getElem?_cons_succ] at here
      exact (List.Perm.swap y x _).trans ((ih here).cons y)

private theorem unpack {ts : Table} {p : Pair} (item : p ∈ choices ts) (fit : eligible p = true) :
    (p.1.1 :: p.2.1 :: ((ts.eraseIdx p.2.2).eraseIdx p.1.2)).Perm ts := by
  obtain ⟨left,right⟩ := choices_exact.mp item
  have before : p.1.2 < p.2.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp fit).1
  have leftHit : ts[p.1.2]? = some p.1.1 := List.mk_mem_zipIdx_iff_getElem?.mp left
  have rightHit : ts[p.2.2]? = some p.2.1 := List.mk_mem_zipIdx_iff_getElem?.mp right
  have newHit : (ts.eraseIdx p.2.2)[p.1.2]? = some p.1.1 := by
    simpa only [List.getElem?_eraseIdx,before,ite_true] using leftHit
  exact (List.Perm.swap p.2.1 p.1.1 _).trans (((pull newHit).cons _).trans (pull rightHit))

theorem fuseOnce_value {ts out : Table} (hit : fuseOnce ts = some out) (a : Assignment) :
    value a out = value a ts := by
  obtain ⟨p,h,eq⟩ := Option.map_eq_some_iff.mp hit
  have item := List.mem_of_find?_eq_some h
  have fit := List.find?_some h
  have perm := unpack item fit
  have invariant := (perm.map (fun t => indicator t.1 a * t.2)).sum_eq
  have fused := join_value (Bool.and_eq_true_iff.mp fit).2 a
  change value a out = (ts.map (fun t => indicator t.1 a * t.2)).sum
  rw [← eq,← invariant]
  simp only [value,replace,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil,add_zero] at fused ⊢
  omega

theorem fuseOnce_shrinks {ts out : Table} (hit : fuseOnce ts = some out) :
    out.length + 1 = ts.length := by
  obtain ⟨p,h,eq⟩ := Option.map_eq_some_iff.mp hit
  have perm := unpack (List.mem_of_find?_eq_some h) (List.find?_some h)
  have size := perm.length_eq
  rw [← eq]
  simp only [replace,List.length_append,List.length_singleton,List.length_cons] at size ⊢
  omega

theorem normalize_length (ts : Table) : (normalize ts).length ≤ ts.length := calc
  _ ≤ (regroup ts).length := List.length_filter_le _ _
  _ = (representatives ts).length := List.length_map _
  _ ≤ (ts.map Prod.fst).length := (List.eraseDupsBy_sublist _).length_le
  _ = ts.length := List.length_map _

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel
