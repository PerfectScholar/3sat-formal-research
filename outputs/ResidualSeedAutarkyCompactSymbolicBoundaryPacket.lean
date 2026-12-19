import ResidualSeedAutarkyCompactBoundaryProjection
import ResidualSeedAutarkyCompactGuardedPortTable

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic

open Cslib.Logic.PL
open TwoTerminal (Names)
open ConditionalHornPairs.Regional (localPacket local_packet_exact local_packet_width)
open Paired.RegionalProjection (project_exact project_shape package package_exact)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardedCoreProjection (Projects)

set_option maxRecDepth 18000
set_option maxHeartbeats 5400000

def scope (f : CNF Nat) (p : Names) : Names := f.distinctVars.filter p.contains

private theorem scope_nodup (f : CNF Nat) (p : Names) : (scope f p).Nodup :=
  (CNF.nodup_distinctVars f).sublist List.filter_sublist

/-- Use the full interface only for projection, and drop names unused by the region. -/
theorem scope_exact (f : CNF Nat) (p : Names) (mode : Nat → Bool) :
    Projects f (scope f p) mode ↔ ∃ a : Nat → Bool,Fits f p mode a := by
  constructor
  · rintro ⟨a,model,pins⟩
    let b (v : Nat) := if v ∈ f.vars then a v else mode v
    refine ⟨b,?_,?_⟩
    · rwa [CNF.eval_congr (fun v hv => show b v = a v by simp [b,hv])]
    · intro v here
      by_cases used : v ∈ f.vars
      · have seen : v ∈ scope f p := List.mem_filter.mpr
          ⟨CNF.mem_distinctVars.mpr used,List.contains_iff_mem.mpr here⟩
        simpa [b,used] using pins v seen
      · simp [b,used]
  · rintro ⟨a,model,pins⟩
    exact ⟨a,model,fun v hv => pins v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)⟩

def packet (f : CNF Nat) (p : Names) : Option (CNF Nat) :=
  let touched := scope f p
  if f.all (fun r => decide (r.length ≤ 2)) then some (Paired.RegionalProjection.project f touched)
  else if Paired.CoverSearch.widthThree f then
    if touched.length ≤ 2 then localPacket f touched else (package f touched).map Prod.fst
  else none

theorem packet_exact {f h : CNF Nat} {p : Names} (ready : packet f p = some h) :
    (∀ r ∈ h,r.length ≤ 2) ∧
      ∀ mode : Nat → Bool,h.eval mode = true ↔ ∃ a : Nat → Bool,Fits f p mode a := by
  change (if f.all (fun r => decide (r.length ≤ 2)) then some (Paired.RegionalProjection.project f (scope f p))
    else if Paired.CoverSearch.widthThree f then
      if (scope f p).length ≤ 2 then localPacket f (scope f p) else (package f (scope f p)).map Prod.fst
    else none) = some h at ready
  split at ready
  · rename_i narrow
    obtain rfl := (Option.some.inj ready).symm
    have width : ∀ r ∈ f,r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow r hr)
    exact ⟨fun _ hr => (project_shape hr).1,fun a => (project_exact width _ a).trans (scope_exact f p a)⟩
  · split at ready
    · rename_i wide
      split at ready
      · have width : ∀ r ∈ f,r.length ≤ 3 := fun r hr => of_decide_eq_true (List.all_eq_true.mp wide r hr)
        exact ⟨local_packet_width ready,fun a =>
          (local_packet_exact width (scope_nodup f p) ready a).trans (scope_exact f p a)⟩
      · obtain ⟨plan,found,rfl⟩ := Option.map_eq_some_iff.mp ready
        have semantic := package_exact found
        exact ⟨semantic.1,fun a => (semantic.2.2.2 a).trans (scope_exact f p a)⟩
    · contradiction

theorem observed_packet_exact {f h : CNF Nat} {p : Names} {v : Nat}
    (ready : packet ([(v,true)] :: f) p = some h) (mode : Nat → Bool) :
    h.eval mode = true ↔ ∃ a : Nat → Bool,Fits f p mode a ∧ a v = true := by
  rw [(packet_exact ready).2]
  apply exists_congr
  intro a
  simp only [Fits,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,
    Bool.and_eq_true,beq_iff_eq]
  tauto

#print axioms scope_exact
#print axioms packet_exact
#print axioms observed_packet_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic
