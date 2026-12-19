import ResidualSeedAutarkyCompactSymbolicBoundary
import ResidualSeedDomainImplicationCoverNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay

open Cslib.Logic.PL
open TwoTerminal (Names)
open Paired.RegionalProjection (SlicesExact fromSlices fromSlices_exact)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open GuardedCoreProjection (Projects)

set_option maxRecDepth 20500
set_option maxHeartbeats 6500000

def pin (f : CNF Nat) (v : Nat) (b : Bool) : CNF Nat := [(v,b)] :: f.restrict v b

def pair (f : CNF Nat) (v : Nat) : List (CNF Nat) := [pin f v false,pin f v true]

def splitAt (f : CNF Nat) (v : Nat) : Option (List (CNF Nat)) :=
  let parts := pair f v
  if parts.all ClauseMinimum.narrow then some parts else none

def slices (f : CNF Nat) : Option (List (CNF Nat)) :=
  if ClauseMinimum.narrow f then some [f]
  else (f.distinctVars.findSome? (splitAt f)).orElse (fun _ => Paired.CoverSearch.plan 1 f)

theorem pin_exact (f : CNF Nat) (v : Nat) (b : Bool) (a : Nat → Bool) :
    (pin f v b).eval a = true ↔ f.eval a = true ∧ a v = b := by
  have head : (pin f v b).eval a = true ↔ a v = b ∧ (f.restrict v b).eval a = true := by
    simp only [pin,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,
      Bool.and_eq_true,beq_iff_eq]
  rw [head]
  exact ⟨fun ⟨fixed,body⟩ => ⟨(CNF.eval_restrict_of_eq fixed).symm ▸ body,fixed⟩,
    fun ⟨body,fixed⟩ => ⟨fixed,(CNF.eval_restrict_of_eq fixed).trans body⟩⟩

theorem split_at_exact {f : CNF Nat} {v : Nat} {bs : List (CNF Nat)} (hit : splitAt f v = some bs) :
    SlicesExact f bs ∧ bs.length = 2 := by
  change (if (pair f v).all ClauseMinimum.narrow then some (pair f v) else none) = some bs at hit
  split at hit
  · rename_i ready
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨⟨List.all_eq_true.mp ready,?_⟩,rfl⟩
    intro a
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · intro model
      cases h : a v
      · exact ⟨_,Or.inl rfl,(pin_exact ..).mpr ⟨model,h⟩⟩
      · exact ⟨_,Or.inr rfl,(pin_exact ..).mpr ⟨model,h⟩⟩
    · rintro ⟨_,rfl | rfl,ok⟩ <;> exact ((pin_exact ..).mp ok).1
  · contradiction

theorem slices_exact {f : CNF Nat} {bs : List (CNF Nat)} (hit : slices f = some bs) :
    SlicesExact f bs ∧ bs.length ≤ 3 := by
  unfold slices at hit
  split at hit
  · rename_i h
    obtain rfl := (Option.some.inj hit).symm
    exact ⟨⟨by simpa using h,by simp⟩,by simp⟩
  · cases h : f.distinctVars.findSome? (splitAt f) with
    | none =>
      have cut : Paired.CoverSearch.plan 1 f = some bs := by simpa only [h,Option.orElse_none] using hit
      simpa using (show SlicesExact f bs ∧ bs.length ≤ 3 ^ 1 from
        ⟨Paired.CoverSearch.plan_exact cut,Paired.CoverSearch.plan_table_bound cut⟩)
    | some p =>
      have eq : p = bs := Option.some.inj (by simpa only [h,Option.orElse_some] using hit)
      subst p
      obtain ⟨v,_,chosen⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨law,sz⟩ := split_at_exact chosen
      exact ⟨law,by rw [sz]; decide⟩

/-- If every row can be satisfied by its interior literals, one witness serves every boundary mode. -/
def interiorRows (f : CNF Nat) (p : Names) : CNF Nat :=
  f.map (fun r => r.filter (fun l => !p.contains l.1))

def uniform (f : CNF Nat) (p : Names) : Bool :=
  ProjectedPins.Shared.check (GuardImplicationTable.build (interiorRows f p)) []

theorem uniform_lifts {f : CNF Nat} {p : Names} (binary : ∀ r ∈ f,r.length ≤ 2)
    (ok : uniform f p = true) (a : Nat → Bool) :
    ∃ b : Nat → Bool,Fits f p a b := by
  have width : ∀ r ∈ interiorRows f p,r.length ≤ 2 := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (List.length_filter_le ..).trans (binary s hs)
  obtain ⟨x,model,_⟩ := (ImplicationCover.check_model width []).mp ok
  let glued (v : Nat) := if v ∈ p then a v else x v
  refine ⟨glued,⟨(CNF.eval_eq_true_iff ..).mpr ?_,fun v hv => ite_eq_left hv⟩⟩
  intro r hr
  have kept := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem hr)
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp kept
  obtain ⟨old,off⟩ := List.mem_filter.mp hl
  have outside : l.1 ∉ p := by simpa using off
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,old,by simpa only [glued,ite_eq_right outside] using yes⟩

def summary (f : CNF Nat) (p : Names) (bs : List (CNF Nat)) : Option (CNF Nat) :=
  if bs.any (fun b => uniform b p) then some []
  else ((fromSlices bs (Symbolic.scope f p)).map Prod.fst).orElse (fun _ => Symbolic.packet f p)

theorem summary_exact {f h : CNF Nat} {p : Names} {bs : List (CNF Nat)}
    (phases : SlicesExact f bs) (hit : summary f p bs = some h) :
    (∀ r ∈ h,r.length ≤ 2) ∧
      ∀ mode : Nat → Bool,h.eval mode = true ↔ ∃ a : Nat → Bool,Fits f p mode a := by
  unfold summary at hit
  split at hit
  · rename_i ready
    obtain rfl := (Option.some.inj hit).symm
    obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp ready
    have width := (ClauseMinimum.narrow_exact b).mp (phases.1 b hb)
    refine ⟨by simp,fun mode => ?_⟩
    obtain ⟨a,model,pins⟩ := uniform_lifts width yes mode
    have fit : Fits f p mode a := ⟨(phases.2 a).mpr ⟨b,hb,model⟩,pins⟩
    exact iff_of_true rfl ⟨a,fit⟩
  · cases cached : fromSlices bs (Symbolic.scope f p) with
    | none => exact Symbolic.packet_exact (by simpa only [cached,Option.map_none,Option.orElse_none] using hit)
    | some value =>
      obtain rfl : value.1 = h := Option.some.inj
        (by simpa only [cached,Option.map_some,Option.orElse_some] using hit)
      have correct := fromSlices_exact phases cached
      exact ⟨correct.1,fun a => (correct.2.2.2 a).trans (Symbolic.scope_exact f p a)⟩

theorem summary_admits {f : CNF Nat} {p : Names} {bs : List (CNF Nat)}
    (old : (Symbolic.packet f p).isSome = true) :
    (summary f p bs).isSome = true := by
  unfold summary
  split
  · rfl
  · cases h : fromSlices bs (Symbolic.scope f p)
    · simpa only [h,Option.map_none,Option.orElse_none] using old
    · rfl

#print axioms pin_exact
#print axioms slices_exact
#print axioms uniform_lifts
#print axioms summary_exact
#print axioms summary_admits

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay
