import ResidualColourNeighbourhoodBoundaryNAEAffineGuide

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide

open Cslib.Logic.PL Cslib.Complexity
open GuidedAutarky (Names)
open PrefixAutarky (Neutral)
open RetainedBoundary (Boundary merge)
open TwoTerminal (localRows outsideRows mem_local)
open CanonicalResidual.BinaryTorsoPath.Articulation (regions)

set_option maxRecDepth 20700
set_option maxHeartbeats 5400000

def localBody (f : Formula) (h : Names) : Formula := (localRows f h).map (GuidedAutarky.project h)

def acceptsScope (f : Formula) (h : Names) : Bool := accepts (localBody f h)

def scopes (f : Formula) : List Names :=
  f.distinctVars :: f.distinctVars.flatMap (fun p => regions (f,p))

def accepted (f : Formula) : List Names := (scopes f).filter (acceptsScope f)

def mask (f : Formula) : Names := (accepted f).flatten

def reduce (f : Formula) : Formula := outsideRows f (mask f)

theorem acceptsScope_neutral {f : Formula} {h : Names} (ok : acceptsScope f h = true) :
    Neutral f h := by
  obtain ⟨a,model⟩ := accepts_sat (localBody f h) ok
  refine ⟨a,fun b => (models_iff ..).mpr ?_⟩
  intro r used
  have projected := (models_iff ..).mp model _ (List.mem_map_of_mem (f := GuidedAutarky.project h) used)
  have equal (l : Lit) (inside : l ∈ GuidedAutarky.project h r) : merge h b a l.1 = a l.1 := by
    simp [merge,(GuidedAutarky.mem_project.mp inside).2]
  exact GuidedAutarky.grows_mix (fun _ hl => (GuidedAutarky.mem_project.mp hl).1)
    ((PrefixAutarky.mix_congr equal).mpr projected)

private theorem fold_neutral (f : Formula) (groups : List Names)
    (all : ∀ h ∈ groups, Neutral f h) : Neutral f groups.flatten := by
  induction groups with
  | nil => exact PrefixAutarky.empty_neutral f
  | cons h tail ih =>
    exact PrefixAutarky.neutral_append (all h List.mem_cons_self)
      (ih (fun k seen => all k (List.mem_cons_of_mem _ seen)))

theorem mask_neutral (f : Formula) : Neutral f (mask f) :=
  fold_neutral f _ (fun _ used => acceptsScope_neutral (List.mem_filter.mp used).2)

theorem reduce_projects (f : Formula) (a : Nat → Bool) :
    (reduce f).evalNAE a = true ↔ Boundary f (mask f) a :=
  PrefixAutarky.erase_projects (mask_neutral f) a

theorem reduce_sat (f : Formula) : (reduce f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,yes,_⟩ := (reduce_projects f a).mp good
    exact ⟨b,yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(reduce_projects f a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

theorem reduce_sublist (f : Formula) : (reduce f).Sublist f := List.filter_sublist

theorem accepted_mask {f : Formula} {h : Names} (listed : h ∈ scopes f)
    (ok : acceptsScope f h = true) : h ⊆ mask f :=
  fun _ used => List.mem_flatten.mpr ⟨h,List.mem_filter.mpr ⟨listed,ok⟩,used⟩

theorem accepted_rows_erased {f : Formula} {h : Names} (listed : h ∈ scopes f)
    (ok : acceptsScope f h = true) {r : Row} (used : r ∈ localRows f h) : r ∉ reduce f := by
  intro remains
  obtain ⟨_,l,found,inH⟩ := mem_local.mp used
  exact (TwoTerminal.mem_outside.mp remains).2 l found (accepted_mask listed ok inH)

#print axioms acceptsScope_neutral
#print axioms reduce_projects
#print axioms reduce_sat
#print axioms accepted_rows_erased

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
