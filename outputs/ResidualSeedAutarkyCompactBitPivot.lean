import ResidualSeedAutarkyCompactRegionalProjection

namespace CanonicalResidual.SeedAutarky.Compact.BitPivot

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open _root_.CanonicalResidual.SeedAutarky.Compact.Paired
open Paired.RegionalProjection (SlicesExact)

set_option maxRecDepth 16000
set_option maxHeartbeats 4600000

def choices (g : CNF Nat) : List Nat := ((CoverSearch.wideRows g).headD []).map Prod.fst

def pick (g : CNF Nat) : Option Nat :=
  (choices g).find? fun v => GuardAnchorChain.covers (g,[(v,false)])

def slice (g : CNF Nat) (v : Nat) (s : Bool) : CNF Nat :=
  GuardAnchorChain.condition (g,[(v,s)])

def split (g : CNF Nat) (v : Nat) : List (CNF Nat) := [slice g v false,slice g v true]

def plan (g : CNF Nat) : Option (List (CNF Nat)) :=
  if ClauseMinimum.narrow g then some [g] else
    match pick g with
    | some v => some (split g v)
    | none => CoverSearch.plan 1 g

theorem choices_le {g : CNF Nat} (width : CoverSearch.widthThree g = true) :
    (choices g).length ≤ 3 := by
  unfold choices
  rw [List.length_map]
  cases h : CoverSearch.wideRows g with
  | nil => simp
  | cons r rs =>
    have hit : r ∈ CoverSearch.wideRows g := by rw [h]; exact List.mem_cons_self
    have inside := (List.mem_filter.mp hit).1
    exact of_decide_eq_true (List.all_eq_true.mp width r inside)

theorem slice_exact (g : CNF Nat) (v : Nat) (s : Bool) (a : Nat → Bool) :
    (slice g v s).eval a = true ↔ a v = s ∧ g.eval a = true := by
  rw [slice,GuardAnchorChain.condition_exact]
  simp [GuardAnchorChain.Fits,Literal.eval]

private theorem slice_width {g : CNF Nat} {v : Nat}
    (hit : GuardAnchorChain.covers (g,[(v,false)]) = true) (s : Bool) :
    ClauseMinimum.narrow (slice g v s) = true := by
  have cover : GuardAnchorChain.covers (g,[(v,s)]) = true := hit
  have legal : GuardAnchorChain.admits (g,[(v,s)]) = true := by
    unfold GuardAnchorChain.admits
    refine Bool.and_eq_true_iff.mpr ⟨cover,?_⟩
    apply (JointPivot.implies_spec _ _ ?_).mpr
    · intro a _
      rfl
    · intro r hr
      exact of_decide_eq_true (List.mem_filter.mp hr).2
  exact (ClauseMinimum.narrow_exact _).mpr (GuardAnchorChain.condition_binary legal 0)

theorem split_exact {g : CNF Nat} {v : Nat} (hit : GuardAnchorChain.covers (g,[(v,false)]) = true) :
    SlicesExact g (split g v) := by
  constructor
  · intro b seen
    simp only [split,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact slice_width hit false
    · exact slice_width hit true
  · intro a
    constructor
    · intro model
      exact ⟨slice g v (a v),by cases a v <;> simp [split],(slice_exact ..).mpr ⟨rfl,model⟩⟩
    · rintro ⟨b,seen,model⟩
      simp only [split,List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with rfl | rfl
      · exact ((slice_exact ..).mp model).2
      · exact ((slice_exact ..).mp model).2

theorem plan_exact {g : CNF Nat} {bs : List (CNF Nat)} (h : plan g = some bs) :
    SlicesExact g bs := by
  unfold plan at h
  split at h
  · rename_i narrow
    cases h
    exact ⟨fun _ seen => List.mem_singleton.mp seen ▸ narrow,fun _ => by simp⟩
  · split at h
    · rename_i v picked
      cases h
      exact split_exact (List.find?_some (p := fun v => GuardAnchorChain.covers (g,[(v,false)])) picked)
    · exact CoverSearch.plan_exact h

theorem plan_size {g : CNF Nat} {bs : List (CNF Nat)} (h : plan g = some bs) : bs.length ≤ 3 := by
  unfold plan at h
  split at h
  · cases h
    simp
  · split at h
    · cases h
      simp [split]
    · exact (CoverSearch.plan_table_bound h).trans (by decide)

#print axioms choices_le
#print axioms slice_exact
#print axioms split_exact
#print axioms plan_exact
#print axioms plan_size

end CanonicalResidual.SeedAutarky.Compact.BitPivot
