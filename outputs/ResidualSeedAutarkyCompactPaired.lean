import ResidualSeedAutarkyCompactScan
import ResidualScopeGuardAnchorChainNative

namespace CanonicalResidual.SeedAutarky.Compact.Paired

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (rail original complement)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

abbrev State := Bool × Bool

def states : List State := [(false,false),(true,false),(false,true)]

def pins (v : Nat) (s : State) : Clause Nat := [(rail (v,true),s.1),(rail (v,false),s.2)]

def decode (n : Nat) : Nat := n / 2 - 1

theorem decode_rail (v : Nat) (b : Bool) : decode (rail (v,b)) = v := by
  cases b <;> simp [decode,rail,original,complement]
  omega

def firstWide (g : CNF Nat) : Option (Clause Nat) :=
  g.find? (fun r => decide (2 < r.length))

def candidates (g : CNF Nat) : List Nat := ((firstWide g).getD []).map (decode ∘ Prod.fst)

def approved (g : CNF Nat) (v : Nat) : Bool :=
  g.contains (mutex v) && GuardAnchorChain.covers (g,pins v (false,false))

def pivot (g : CNF Nat) : Option Nat := (candidates g).find? (approved g)

def slices (g : CNF Nat) (v : Nat) : List (CNF Nat) :=
  states.map (fun s => GuardAnchorChain.condition (g,pins v s))

def plan (g : CNF Nat) : Option (List (CNF Nat)) :=
  if ClauseMinimum.narrow g then some [g] else (pivot g).map (slices g)

private theorem cover_shape {g : CNF Nat} {v : Nat} (ok : approved g v = true) :
    ∀ r ∈ g, r.length ≤ 2 ∨ r.length ≤ 3 ∧
      ∃ l ∈ r, l.1 = rail (v,true) ∨ l.1 = rail (v,false) := by
  simpa [GuardAnchorChain.covers,GuardAnchorChain.hit,GuardFactor.short,pins,
    List.all_eq_true,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true] using
    (Bool.and_eq_true_iff.mp ok).2

theorem candidates_le_three {g : CNF Nat} (width : ∀ r ∈ g, r.length ≤ 3) :
    (candidates g).length ≤ 3 := by
  cases found : firstWide g with
  | none => simp [candidates,found]
  | some r =>
    have used : r ∈ g := List.mem_of_find?_eq_some found
    simpa [candidates,found] using width r used

theorem frame_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ frame f, r.length ≤ 3 := by
  have preserve (g : CNF Nat) (small : ∀ r ∈ g, r.length ≤ 3) :
      ∀ r ∈ ClauseMinimum.stage g, r.length ≤ 3 := by
    intro r used
    unfold ClauseMinimum.stage at used
    split at used
    · exact small r used
    · obtain ⟨q,hq,result⟩ := List.mem_filterMap.mp used
      exact (ClauseMinimum.reached_sublist result).length_le.trans (small q hq)
  rw [frame,ClauseMinimum.normalize_iterate]
  have each (n : Nat) : ∀ r ∈ (ClauseMinimum.stage^[n] (compile f)), r.length ≤ 3 := by
    induction n with
    | zero => exact fun _ used => by simpa using compile_width width used
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact preserve _ ih
  exact each _

theorem pivot_exists_of_approved {g : CNF Nat} {v : Nat}
    (wide : ClauseMinimum.narrow g = false) (ok : approved g v = true) : (pivot g).isSome = true := by
  have row : ∃ r, firstWide g = some r := by
    cases h : firstWide g with
    | some r => exact ⟨r,rfl⟩
    | none =>
      have noWide : ClauseMinimum.narrow g = true := (ClauseMinimum.narrow_exact g).mpr (fun r hr => by
        have no := List.find?_eq_none.mp h r hr
        simpa using no)
      rw [noWide] at wide
      contradiction
  obtain ⟨r,rFound⟩ := row
  have long : 2 < r.length :=
    of_decide_eq_true (List.find?_some (p := fun q : Clause Nat => decide (2 < q.length)) rFound)
  have used : r ∈ g := List.mem_of_find?_eq_some rFound
  have hit := (cover_shape ok r used).resolve_left (Nat.not_le_of_gt long)
  obtain ⟨l,hl,side⟩ := hit.2
  have place : v ∈ candidates g := by
    have dec : decode l.1 = v := by
      rcases side with e | e
      · rw [e,decode_rail]
      · rw [e,decode_rail]
    rw [candidates,rFound,Option.getD_some]
    exact List.mem_map.mpr ⟨l,hl,dec⟩
  cases selected : pivot g with
  | some _ => rfl
  | none => exact ((List.find?_eq_none.mp selected v place) ok).elim

theorem slices_length (g : CNF Nat) (v : Nat) : (slices g v).length = 3 := rfl

theorem condition_binary {g : CNF Nat} {v : Nat} (ok : approved g v = true) (s : State) :
    ∀ r ∈ GuardAnchorChain.condition (g,pins v s), r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with unit | rem
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
    simp
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rem
    rcases cover_shape ok q (List.mem_filter.mp hq).1 with short | ⟨width,l,hl,owned⟩
    · exact (List.length_filter_le ..).trans short
    · have smaller : (q.filter (fun w => !((pins v s).map Prod.fst).contains w.1)).length < q.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨l,hl,by simp [pins,owned]⟩
      exact (Nat.le_of_lt_succ (smaller.trans_le width))

private theorem fits_pins (v : Nat) (s : State) (a : Nat → Bool) :
    GuardAnchorChain.Fits (pins v s) a ↔
      a (rail (v,true)) = s.1 ∧ a (rail (v,false)) = s.2 := by
  simp [GuardAnchorChain.Fits,pins,Literal.eval]

theorem slices_exact {g : CNF Nat} {v : Nat} (ok : approved g v = true) (c : Nat → Bool) :
    g.eval c = true ↔ ∃ h ∈ slices g v, h.eval c = true := by
  constructor
  · intro model
    have present : mutex v ∈ g := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ok).1
    have legal := (mutex_eval c v).mp ((CNF.eval_eq_true_iff ..).mp model _ present)
    let s : State := (c (rail (v,true)),c (rail (v,false)))
    have within : s ∈ states := by
      cases pos : c (rail (v,true)) <;> cases neg : c (rail (v,false))
      · simp [s,states,pos,neg]
      · simp [s,states,pos,neg]
      · simp [s,states,pos,neg]
      · exact (legal ⟨pos,neg⟩).elim
    exact ⟨_,List.mem_map_of_mem within,
      (GuardAnchorChain.condition_exact ..).mpr ⟨(fits_pins v s c).mpr ⟨rfl,rfl⟩,model⟩⟩
  · rintro ⟨h,used,model⟩
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
    exact ((GuardAnchorChain.condition_exact ..).mp model).2

theorem plan_exact {g : CNF Nat} {bs : List (CNF Nat)} (hit : plan g = some bs) :
    (∀ h ∈ bs, ClauseMinimum.narrow h = true) ∧
    ∀ c : Nat → Bool, g.eval c = true ↔ ∃ h ∈ bs, h.eval c = true := by
  unfold plan at hit
  split at hit
  next small =>
    cases hit
    exact ⟨by simpa using small,by simp⟩
  next _ =>
    cases pick : pivot g with
    | none => simp [pick] at hit
    | some v =>
      rw [pick,Option.map_some] at hit
      cases hit
      have ok : approved g v = true := List.find?_some pick
      refine ⟨?_,slices_exact ok⟩
      intro h used
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
      exact (ClauseMinimum.narrow_exact _).mpr (condition_binary ok s)

theorem plan_three_bound {g : CNF Nat} {bs : List (CNF Nat)} (hit : plan g = some bs) :
    bs.length ≤ 3 := by
  unfold plan at hit
  split at hit
  · cases hit
    simp
  · cases pick : pivot g with
    | none => simp [pick] at hit
    | some v =>
      rw [pick,Option.map_some] at hit
      cases hit
      exact (slices_length g v).le

#print axioms candidates_le_three
#print axioms frame_width
#print axioms pivot_exists_of_approved
#print axioms slices_exact
#print axioms plan_exact
#print axioms plan_three_bound

end CanonicalResidual.SeedAutarky.Compact.Paired
