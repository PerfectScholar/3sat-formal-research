import ResidualNAEQuadraticTwoSumForestPeelGeometry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Sparse (Adjacency)

set_option maxHeartbeats 1050000

abbrev Cursor := List Key × List Key

def nextTip (g : Adjacency) (ps : List Key) : Option Key :=
  ps.find? (fun p => decide ((neighbours g ps p).length ≤ 1))

def peelStep (g : Adjacency) (s : Cursor) : Cursor :=
  (nextTip g s.1).elim s (fun p => (s.1.erase p,p::s.2))

def peel (g : Adjacency) (ps : List Key) : Cursor := (peelStep g)^[ps.length] (ps,[])

def peelOrder (g : Adjacency) (ps : List Key) : Option (List Key) :=
  let s := peel g ps
  if s.1.isEmpty then some s.2.reverse else none

inductive Removed (g : Adjacency) : List Key → List Key → List Key → Prop
  | nil (ps : List Key) : Removed g ps [] ps
  | cons {ps qs rest : List Key} {p : Key} : p ∈ ps → Tip g ps p →
      Removed g (ps.erase p) qs rest → Removed g ps (p::qs) rest

private theorem Removed.snoc {g : Adjacency} {ps used rest : List Key}
    (h : Removed g ps used rest) {p : Key} (hp : p ∈ rest) (tip : Tip g rest p) :
    Removed g ps (used++[p]) (rest.erase p) := by
  induction h with
  | nil => exact .cons hp tip (.nil _)
  | cons seen safe _ ih => exact .cons seen safe (ih hp tip)

theorem Removed.perm {g : Adjacency} {ps used rest : List Key} (h : Removed g ps used rest) :
    (used++rest).Perm ps := by
  induction h with
  | nil => exact .refl _
  | cons hp _ _ ih => exact (List.Perm.cons _ ih).trans (List.perm_cons_erase hp).symm

theorem Removed.extend {g : Adjacency} {ps used rest : List Key} (h : Removed g ps used rest)
    (tail : Peels g rest) : Peels g (used++rest) := by
  induction h with
  | nil => exact tail
  | @cons ps qs rest p hp safe tr ih =>
    have tip := (tip_perm tr.perm).mpr (tip_sublist (List.erase_sublist ..) safe)
    exact ⟨tip,ih tail⟩

theorem peel_trace (g : Adjacency) (ps : List Key) (i : Nat) :
    let s := (peelStep g)^[i] (ps,[])
    Removed g ps s.2.reverse s.1 := by
  induction i with
  | zero => exact .nil _
  | succ i ih =>
    let s := (peelStep g)^[i] (ps,[])
    change Removed g ps s.2.reverse s.1 at ih
    simp only [Function.iterate_succ_apply']
    change Removed g ps (peelStep g s).2.reverse (peelStep g s).1
    cases h : nextTip g s.1 with
    | none => simpa only [peelStep,h,Option.elim_none] using ih
    | some p =>
      have hp : p ∈ s.1 := List.mem_of_find?_eq_some h
      have tick := List.find?_some (p := fun q => decide ((neighbours g s.1 q).length ≤ 1)) h
      have degree : Tip g s.1 p := by unfold Tip; exact of_decide_eq_true tick
      simpa only [peelStep,h,Option.elim_some,List.reverse_cons] using ih.snoc hp degree

theorem peel_sound {g : Adjacency} {ps order : List Key} (found : peelOrder g ps = some order) :
    order.Perm ps ∧ Peels g order := by
  let s := peel g ps
  have trace : Removed g ps s.2.reverse s.1 := peel_trace g ps ps.length
  change (if s.1.isEmpty then some s.2.reverse else none) = some order at found
  split at found
  next success =>
    obtain rfl := Option.some.inj found
    have empty := List.isEmpty_iff.mp success
    have covered := trace.perm
    have peels := trace.extend (by simp [empty,Peels])
    simpa only [empty,List.append_nil] using And.intro covered peels
  next => cases found

theorem peel_count {g : Adjacency} {ps : List Key} (nd : ps.Nodup) (ok : Peelable g ps) (i : Nat) :
    ((peelStep g)^[i] (ps,[])).1.length = ps.length-i := by
  induction i with
  | zero => simp
  | succ i ih =>
    let s := (peelStep g)^[i] (ps,[])
    change s.1.length = ps.length-i at ih
    have trace : Removed g ps s.2.reverse s.1 := peel_trace g ps i
    have subset : s.1 ⊆ ps := fun p hp => trace.perm.subset (List.mem_append_right _ hp)
    have clean : s.1.Nodup := (List.nodup_append'.mp (trace.perm.nodup_iff.mpr nd)).2.1
    have remains := peelable_subset clean nd subset ok
    have one : (peelStep g s).1.length = s.1.length-1 := by
      cases h : nextTip g s.1 with
      | none =>
        have empty : s.1 = [] := by
          by_contra nonempty
          obtain ⟨p,hp,tip⟩ := has_tip remains nonempty
          have rejected := List.find?_eq_none.mp h p hp
          exact rejected (decide_eq_true tip)
        unfold peelStep
        rw [h]
        change s.1.length = s.1.length-1
        simp [empty]
      | some p =>
        have hp : p ∈ s.1 := List.mem_of_find?_eq_some h
        simpa only [peelStep,h,Option.elim_some] using List.length_erase_of_mem hp
    rw [Function.iterate_succ_apply']
    change (peelStep g s).1.length = _
    rw [one,ih]
    omega

theorem peel_complete {g : Adjacency} {ps : List Key} (nd : ps.Nodup) (ok : Peelable g ps) :
    ∃ order, peelOrder g ps = some order := by
  have nothing : (peel g ps).1.length = 0 := by simpa only [peel,Nat.sub_self] using peel_count nd ok ps.length
  have empty := List.length_eq_zero_iff.mp nothing
  exact ⟨(peel g ps).2.reverse,by simp [peelOrder,empty]⟩

#print axioms peel_trace
#print axioms peel_sound
#print axioms peel_count
#print axioms peel_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
