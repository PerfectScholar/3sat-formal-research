import ResidualProbeSharedSeedPairCoverEliminateAffineCorrection
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineWires

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 23500
set_option maxHeartbeats 6900000

abbrev Names := List Nat
abbrev Keys := List Names

def visible (x : Nat) : Nat := 2*x

def wire (ks : Keys) (p : Names) : Nat := 2*ks.idxOf p + 1

def suffixes (p : Names) : Keys :=
  (p.zipIdx.map fun x => p.drop x.2).filter (fun s => decide (2 ≤ s.length))

def keys (es : XORSAT.System) : Keys :=
  (es.flatMap (fun e => suffixes e.vars)).dedup

def term (ks : Keys) : Names → Names
  | [] => []
  | [x] => [visible x]
  | a::b::rest => [wire ks (a::b::rest)]

def gate (ks : Keys) : Names → AffineEquation Nat
  | [] => ⟨[],false⟩
  | x::rest => ⟨wire ks (x::rest) :: visible x :: term ks rest,false⟩

def finish (ks : Keys) (e : AffineEquation Nat) : AffineEquation Nat :=
  ⟨term ks e.vars,e.rhs⟩

def encode (es : XORSAT.System) : XORSAT.System :=
  let ks := keys es
  ks.map (gate ks) ++ es.map (finish ks)

def weight (p : Names) (a : Nat → Bool) : Bool := (p.map a).sum

def lift (ks : Keys) (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 2 = 0 then a (v/2) else weight (ks[v/2]?.getD []) a

@[simp] theorem lift_visible (ks : Keys) (a : Nat → Bool) (x : Nat) :
    lift ks a (visible x) = a x := by
  have even : visible x % 2 = 0 := by unfold visible; omega
  have half : visible x / 2 = x := by unfold visible; omega
  simp [lift,even,half]

private theorem lift_wire {ks : Keys} {p : Names} (used : p ∈ ks) (a : Nat → Bool) :
    lift ks a (wire ks p) = weight p a := by
  have odd : wire ks p % 2 ≠ 0 := by unfold wire; omega
  have half : wire ks p / 2 = ks.idxOf p := by unfold wire; omega
  have indexed : ks[ks.idxOf p]? = some p := List.getElem?_idxOf used
  simp [lift,odd,half,indexed]

private theorem suffixes_cons (x : Nat) (p : Names) :
    suffixes (x::p) = (if 2 ≤ (x::p).length then [x::p] else []) ++ suffixes p := by
  have step (m : Nat × Nat) :
      List.drop (Prod.map id (fun n => n+1) m).2 (x::p) = p.drop m.2 := by
    cases m
    rfl
  simp only [suffixes,List.zipIdx_cons',List.map_cons,List.map_map,Function.comp_def,
    step,List.drop_zero,List.filter_cons]
  by_cases long : 2 ≤ (x::p).length <;>
    simp only [long,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,
      List.singleton_append,List.nil_append]


theorem long_key {ks : Keys} {x y : Nat} {rest : Names} (scope : suffixes (x::y::rest) ⊆ ks) :
    x::y::rest ∈ ks := by
  apply scope
  rw [suffixes_cons,ite_eq_left (by simp),List.singleton_append]
  exact List.mem_cons_self

private theorem suffixes_tail {ks : Keys} {x : Nat} {p : Names}
    (scope : suffixes (x::p) ⊆ ks) : suffixes p ⊆ ks := by
  intro s h
  apply scope
  rw [suffixes_cons]
  exact List.mem_append_right _ h

private theorem keys_of {es : XORSAT.System} {e : AffineEquation Nat} (seen : e ∈ es) :
    suffixes e.vars ⊆ keys es := by
  intro p hp
  exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,seen,hp⟩)

private theorem keys_long {es : XORSAT.System} {p : Names} (seen : p ∈ keys es) :
    2 ≤ p.length := by
  obtain ⟨e,_,used⟩ := List.mem_flatMap.mp (List.mem_dedup.mp seen)
  exact of_decide_eq_true (List.mem_filter.mp used).2

private theorem tail_keys {es : XORSAT.System} {x : Nat} {p : Names}
    (seen : x::p ∈ keys es) : suffixes p ⊆ keys es := by
  obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp (List.mem_dedup.mp seen)
  obtain ⟨⟨v,i⟩,_,same⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  have equal : e.vars.drop i = x::p := same
  have drops (s : Names) (n : Nat) : suffixes (s.drop n) ⊆ suffixes s := by
    induction n generalizing s with
    | zero => exact fun _ h => h
    | succ n ih =>
      cases s with
      | nil => simp
      | cons y rest =>
        rw [List.drop_succ_cons]
        exact fun _ h => suffixes_tail (ks := suffixes (y::rest)) (fun _ on => on) (ih rest h)
  intro tail used
  have descends := drops e.vars i
  rw [equal] at descends
  exact keys_of he (suffixes_tail descends used)

private theorem lift_term {ks : Keys} {p : Names} (scope : suffixes p ⊆ ks) (a : Nat → Bool) :
    weight (term ks p) (lift ks a) = weight p a := by
  rcases p with _ | ⟨x,_ | ⟨y,r⟩⟩
  · rfl
  · simp [term,weight]
  · have on := lift_wire (long_key scope) a
    simp [term,weight,on]

private theorem term_defined {ks : Keys} {b : Nat → Bool}
    (equations : AffineSystem.Holds (ks.map (gate ks)) b) (p : Names) (scope : suffixes p ⊆ ks) :
    weight (term ks p) b = weight p (fun x => b (visible x)) := by
  induction p with
  | nil => rfl
  | cons x tail ih =>
    cases tail with
    | nil => rfl
    | cons y r =>
      have linked := equations _ (List.mem_map_of_mem (long_key scope))
      have rest := ih (suffixes_tail scope)
      change (b (wire ks (x::y::r)) + (b (visible x) + weight (term ks (y::r)) b)) = false at linked
      change b (wire ks (x::y::r)) + 0 = b (visible x) + weight (y::r) (fun x => b (visible x))
      rw [add_zero,← rest]
      have cancel (u v : Bool) (h : u+v = false) : u = v := by cases u <;> cases v <;> simp_all
      exact cancel _ _ linked

theorem encoded_model {es : XORSAT.System} {a : Nat → Bool} (model : es.Holds a) :
    (encode es).Holds (lift (keys es) a) := by
  intro eq h
  rcases List.mem_append.mp h with local_ | terminal
  · obtain ⟨p,used,rfl⟩ := List.mem_map.mp local_
    have long := keys_long used
    rcases p with _ | ⟨x,p⟩
    · contradiction
    · have match_ := lift_term (tail_keys used) a
      have once := lift_wire used a
      change lift (keys es) a (wire (keys es) (x::p)) +
        (lift (keys es) a (visible x) + weight (term (keys es) p) (lift (keys es) a)) = false
      rw [match_,once,lift_visible]
      change (a x + weight p a) + (a x + weight p a) = false
      cases a x <;> cases weight p a <;> rfl
  · obtain ⟨e,seen,rfl⟩ := List.mem_map.mp terminal
    change weight (term (keys es) e.vars) (lift (keys es) a) = e.rhs
    exact (lift_term (keys_of seen) a).trans (model e seen)

theorem decoded_model {es : XORSAT.System} {b : Nat → Bool} (working : (encode es).Holds b) :
    es.Holds (fun x => b (visible x)) := by
  have gates : AffineSystem.Holds ((keys es).map (gate (keys es))) b := fun e h => working e (List.mem_append_left _ h)
  intro e used
  have on := working _ (List.mem_append_right _ (List.mem_map_of_mem used : finish (keys es) e ∈ _))
  exact (term_defined gates _ (keys_of used)).symm.trans on

theorem wire_determined {es : XORSAT.System} {b : Nat → Bool} (working : (encode es).Holds b)
    {p : Names} (used : p ∈ keys es) : b (wire (keys es) p) = weight p (fun x => b (visible x)) := by
  have long := keys_long used
  obtain ⟨x,y,r,rfl⟩ : ∃ x y r,p = x::y::r := by
    rcases p with _ | ⟨x,_ | ⟨y,r⟩⟩
    · simp at long
    · simp at long
    · exact ⟨x,y,r,rfl⟩
  have gates : AffineSystem.Holds ((keys es).map (gate (keys es))) b :=
    fun e h => working e (List.mem_append_left _ h)
  have scope : suffixes (x::y::r) ⊆ keys es := by
    intro s hs
    rw [suffixes_cons,ite_eq_left (by simp),List.singleton_append] at hs
    exact (List.mem_cons.mp hs).elim (fun eq => eq ▸ used) (fun h => tail_keys used h)
  have choice := term_defined gates _ scope
  change b (wire (keys es) (x::y::r)) + 0 = _ at choice
  simpa only [add_zero] using choice

theorem term_width (ks : Keys) (p : Names) : (term ks p).length ≤ 1 := by
  rcases p with _ | ⟨x,_ | ⟨y,r⟩⟩ <;> simp [term]

theorem encode_width (es : XORSAT.System) : ∀ e ∈ encode es,e.vars.length ≤ 3 := by
  intro e h
  rcases List.mem_append.mp h with found | found
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp found
    rcases p with _ | ⟨x,rest⟩
    · simp [gate]
    · have tail := term_width (keys es) rest
      simp only [gate,List.length_cons]
      omega
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp found
    exact (term_width ..).trans (by decide)

private theorem suffixes_count (p : Names) : (suffixes p).length ≤ p.length := by
  unfold suffixes
  exact (List.length_filter_le ..).trans (by simp)

theorem encode_count (es : XORSAT.System) :
    (encode es).length ≤ es.length + (es.map fun e => e.vars.length).sum := by
  have emitted : ∀ f : XORSAT.System,
      (f.flatMap (fun e => suffixes e.vars)).length ≤ (f.map fun e => e.vars.length).sum := by
    intro f
    induction f with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (suffixes_count _) ih
  have small := (List.dedup_sublist (es.flatMap (fun e => suffixes e.vars))).length_le.trans (emitted es)
  simpa [encode,keys,Nat.add_comm] using Nat.add_le_add_right small es.length

#print axioms encoded_model
#print axioms decoded_model
#print axioms wire_determined
#print axioms encode_width
#print axioms encode_count

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineWires
