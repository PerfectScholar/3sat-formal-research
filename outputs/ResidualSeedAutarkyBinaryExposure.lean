import ResidualSeedAutarkyNative

namespace CanonicalResidual.SeedAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AutarkyWidth (Autarky)
open PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_mem)

/-- Every source clause touched by the domain is binary or unit. -/
def BinaryExposure (f : CNF Nat) (d : Finset Nat) : Prop :=
  ∀ r ∈ f, (∃ l ∈ r, l.1 ∈ d) → r.length ≤ 2

theorem trace_settled_of_binaryExposure {f : CNF Nat} {d : Finset Nat} {a : Nat → Bool}
    (exposure : BinaryExposure f d) (safe : Autarky f d a) {p : Lit}
    (uses : p.1 ∈ d) (sign : a p.1 = p.2) : settled f (trace f p) = true := by
  by_contra! unsettled
  obtain ⟨r,hr,triggered,_,l,hl,q,hq,lq,lOpen,qOpen⟩ :=
    unsettled_choices (Bool.eq_false_iff.mpr unsettled)
  obtain ⟨x,hx,xClosed⟩ := trigger_exact.mp triggered
  have xl : x ≠ l := fun h => lOpen (h ▸ xClosed)
  have xq : x ≠ q := fun h => qOpen (h ▸ xClosed)
  have live : x.1 ∈ d := (trace_admits safe uses sign x.negate xClosed).1
  have small := exposure r hr ⟨x,hx,live⟩
  have unique : ([x,l,q] : List Lit).Nodup := by simp [xl,xq,lq]
  have below := unique.length_le_of_subset (l₂ := r) (by
    intro u h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hx
    · exact hl
    · exact hq)
  change 3 ≤ r.length at below
  omega

theorem binaryExposure_subset_domain {f : CNF Nat} {d : Finset Nat} {a : Nat → Bool}
    (exposure : BinaryExposure f d) (live : d ⊆ f.vars.toFinset) (safe : Autarky f d a) :
    d ⊆ (domain f).toFinset := by
  intro v hv
  let p : Lit := (v,a v)
  have name := List.mem_toFinset.mp (live hv)
  have present : p ∈ vertices f := (vertices_mem ..).mpr name
  have noClash : clash (trace f p) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact clash_excludes yes safe hv rfl
  exact List.mem_toFinset.mpr (domain_exact.mpr
    ⟨p,present,List.mem_map_of_mem (seed_in_trace name : p ∈ trace f p),noClash,
      trace_settled_of_binaryExposure exposure safe hv rfl⟩)

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := List.filter_sublist

theorem step_avoids_binaryExposure {f : CNF Nat} {d : Finset Nat} {a : Nat → Bool}
    (exposure : BinaryExposure f d) (live : d ⊆ f.vars.toFinset) (safe : Autarky f d a)
    {r : Clause Nat} (retained : r ∈ step f) {l : Lit} (used : l ∈ r) : l.1 ∉ d := by
  exact fun inDomain => (UniformAutarky.mem_erase.mp retained).2 l used
    (binaryExposure_subset_domain exposure live safe inDomain)

#print axioms trace_settled_of_binaryExposure
#print axioms binaryExposure_subset_domain
#print axioms step_sublist
#print axioms step_avoids_binaryExposure

end CanonicalResidual.SeedAutarky
