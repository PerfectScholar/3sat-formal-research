import ResidualDenseCoreNative
import ResidualProbeTransport

/-! Four private rows and nine crossing rows already force the dense hub. -/
namespace CanonicalResidual.DenseHub

open Cslib.Logic.PL
open DenseCore (complete HasTwoRoots shift core link pairSign)
open SignedAttachments (attach address address_occurs)
open SignedPropagationSubstitution (signedValue)

def taps (offset : Nat) : CNF Nat :=
  [[(offset+5,true),(offset,false),(offset+1,false)],
   [(offset+5,false),(offset,false),(offset+2,false)]]

def crossing : CNF Nat := (List.range 3).flatMap fun i =>
  (List.range 3).map fun j => [(i,true),(6+j,true)]

def fragment : CNF Nat := taps 0 ++ taps 6 ++ crossing

theorem fragment_shape : fragment.length = 13 ∧ fragment.distinctVars.length = 8 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem fragment_depth : Probe.scan 1 fragment = false ∧ Probe.scan 2 fragment = true := by decide +kernel

def place (u v k : Nat) : Nat :=
  if k < 6 then shift (6*u+k)
  else if k < 12 then shift (6*v+(k-6)) else shift (6*(max u v)+k)

theorem place_injective {u v : Nat} (before : u < v) : Function.Injective (place u v) := by
  intro i j eq
  simp only [place,shift,max_eq_right before.le] at eq
  split_ifs at eq <;> omega

private theorem left_place (u v : Nat) (i : Fin 6) : place u v i.val = shift (address u i) := by
  simp [place,i.isLt,address]

private theorem right_place (u v : Nat) (i : Fin 6) : place u v (6+i.val) = shift (address v i) := by
  have high : ¬ 6+i.val < 6 := by omega
  have low : 6+i.val < 12 := by have := i.isLt; omega
  simp [place,address,high,low]

private def tap (root : Nat) (bit : Bool) : Clause Nat :=
  [(shift (address root 5),bit),(shift (address root 0),false),
   (shift (address root (if bit then 1 else 2)),false)]

private theorem tap_mem {f : CNF Nat} {root : Nat} (live : root ∈ f.distinctVars) (bit : Bool) :
    tap root bit ∈ complete f := by
  apply DenseCore.core_used
  let r : Clause (Fin 6) := [(5,bit),(0,true),(if bit then 1 else 2,false)]
  have hr : r ∈ SignedAttachments.template := by cases bit <;> decide +kernel
  have attached : r.relabel (address root) ∈ attach f :=
    SignedAttachments.attached_row live (List.mem_map_of_mem hr)
  have inCore : ((PolarityChange.row DenseCore.flip (r.relabel (address root))).relabel shift) ∈ core f :=
    List.mem_map_of_mem (List.mem_map_of_mem attached)
  cases bit <;> simpa [r,tap,PolarityChange.row,PolarityChange.lit,Clause.relabel,DenseCore.flip,signedValue] using inCore

private theorem tap_restricted {f : CNF Nat} {root : Nat} (live : root ∈ f.distinctVars) (bit : Bool) :
    tap root bit ∈ (complete f).restrict 0 false := by
  apply CNF.mem_restrict.mpr
  refine ⟨tap root bit,tap_mem live bit,?_,?_⟩
  · simp [tap,show ∀ t, 0 ≠ shift t from fun _ => Ne.symm (DenseCore.shift_ne_zero _)]
  · apply List.filter_eq_self.mpr
    intro l hl
    simp only [tap,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp

private theorem taps_left {u v : Nat} :
    (taps 0).relabel (place u v) = [tap u true,tap u false] := by
  have h0 := left_place u v 0
  have h1 := left_place u v 1
  have h2 := left_place u v 2
  have h5 := left_place u v 5
  change place u v 0 = _ at h0
  change place u v 1 = _ at h1
  change place u v 2 = _ at h2
  change place u v 5 = _ at h5
  simp [taps,tap,CNF.relabel,Clause.relabel,h0,h1,h2,h5]

private theorem taps_right {u v : Nat} :
    (taps 6).relabel (place u v) = [tap v true,tap v false] := by
  have h0 := right_place u v 0
  have h1 := right_place u v 1
  have h2 := right_place u v 2
  have h5 := right_place u v 5
  change place u v 6 = _ at h0
  change place u v 7 = _ at h1
  change place u v 8 = _ at h2
  change place u v 11 = _ at h5
  simp [taps,tap,CNF.relabel,Clause.relabel,h0,h1,h2,h5]

private theorem crossing_restricted {f : CNF Nat} {u v : Nat} (left : u ∈ f.distinctVars)
    (right : v ∈ f.distinctVars) (order : u < v) {i j : Nat} (hi : i < 3) (hj : j < 3) :
    [(place u v i,true),(place u v (6+j),true)] ∈ (complete f).restrict 0 false := by
  let a : Fin 6 := ⟨i,hi.trans (by decide)⟩
  let b : Fin 6 := ⟨j,hj.trans (by decide)⟩
  have ord : address u a < address v b := by
    dsimp [address,a,b]
    omega
  have sign : pairSign (address u a) (address v b) = true := by
    simp [pairSign,ne_of_lt order]
  have row : link (address u a) (address v b) ∈ complete f :=
    DenseCore.link_used (address_occurs left a) (address_occurs right b) (ne_of_lt ord)
  have atLeft : place u v i = shift (address u a) := left_place u v a
  have atRight : place u v (6+j) = shift (address v b) := right_place u v b
  apply CNF.mem_restrict.mpr
  refine ⟨_,row,?_,?_⟩
  · simp [link,sign]
  · rw [atLeft,atRight]
    simp [link,sign,min_eq_left ord.le,max_eq_right ord.le]

theorem fragment_inclusion {f : CNF Nat} {u v : Nat} (left : u ∈ f.distinctVars)
    (right : v ∈ f.distinctVars) (order : u < v) :
    fragment.relabel (place u v) ⊆ (complete f).restrict 0 false := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp hs with front | links
  · rcases List.mem_append.mp front with l | r
    · have used : s.relabel (place u v) ∈ (taps 0).relabel (place u v) := List.mem_map_of_mem l
      rw [taps_left] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      exact used.elim (fun h => h.symm ▸ tap_restricted left true) (fun h => h.symm ▸ tap_restricted left false)
    · have used : s.relabel (place u v) ∈ (taps 6).relabel (place u v) := List.mem_map_of_mem r
      rw [taps_right] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      exact used.elim (fun h => h.symm ▸ tap_restricted right true) (fun h => h.symm ▸ tap_restricted right false)
  · obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp links
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rest
    exact crossing_restricted left right order (List.mem_range.mp hi) (List.mem_range.mp hj)

theorem hub_trace {f : CNF Nat} (roots : HasTwoRoots f) : Probe.Trace 2 ((complete f).restrict 0 false) := by
  have witness := Probe.scan_trace 2 fragment fragment_depth.2
  obtain ⟨u,left,v,right,apart⟩ := roots
  rcases lt_or_gt_of_ne apart with ord | ord
  · exact (witness.relabel _ (place_injective ord)).mono (fragment_inclusion left right ord)
  · exact (witness.relabel _ (place_injective ord)).mono (fragment_inclusion right left ord)

theorem hub_forced {f : CNF Nat} (roots : HasTwoRoots f) {a : Nat → Bool}
    (model : (complete f).eval a = true) : a 0 = true := by
  cases h : a 0 with
  | true => rfl
  | false =>
    have patch : Function.update a 0 false = a := by rw [← h,Function.update_eq_self]
    have satisfies : ((complete f).restrict 0 false).eval a = true := by rwa [CNF.eval_restrict,patch]
    exact ((hub_trace roots).unsat ⟨a,satisfies⟩).elim

end CanonicalResidual.DenseHub
