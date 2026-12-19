import ResidualGuardedParityDelayedFactoredSyndrome

/-! Discharge rows that belong to one factor before constructing a shared signature table. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Cslib.Logic.PL

def fits (e : Eqn) (f : Factor) : Bool := e.vars.all (f.1.contains ·)

theorem fits_exact (e : Eqn) (f : Factor) :
    fits e f = true ↔ e.vars ⊆ f.1 := by
  simp only [fits,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun h _ hv => h _ hv,fun h _ hv => h hv⟩

def localRows (G : Equations) (f : Factor) : Equations := G.filter (fun e => fits e f)

def tighten (G : Equations) (f : Factor) : Factor :=
  (f.1,f.2.map (fun F => localRows G f ++ F))

def localize (G : Equations) (fs : Body) : Body := fs.map (tighten G)

def sharedRows (G : Equations) (fs : Body) : Equations :=
  G.filter (fun e => !(fs.any (fits e)))

theorem tighten_choices (G : Equations) (f : Factor) :
    (tighten G f).2.length = f.2.length := List.length_map _

theorem localize_valid (G : Equations) (fs : Body) (valid : Valid fs) : Valid (localize G fs) := by
  constructor
  · intro f hf F hF e he v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hF
    rcases List.mem_append.mp he with imposed | old
    · exact (fits_exact e p).mp (List.mem_filter.mp imposed).2 hv
    · exact valid.1 p hp P hP e old v hv
  · exact List.pairwise_map.mpr valid.2

theorem tighten_exact (G : Equations) (f : Factor) (a : Assignment) :
    Local (tighten G f) a ↔ Local f a ∧ (localRows G f).Holds a := by
  simp only [Local,tighten,List.mem_map]
  constructor
  · rintro ⟨_,⟨F,hF,rfl⟩,all⟩
    exact ⟨⟨F,hF,fun e he => all e (List.mem_append_right _ he)⟩,fun e he => all e (List.mem_append_left _ he)⟩
  · rintro ⟨⟨F,hF,old⟩,localSat⟩
    exact ⟨_,⟨F,hF,rfl⟩,fun e he => (List.mem_append.mp he).elim (localSat e) (old e)⟩

theorem localize_exact (G : Equations) (fs : Body) (a : Assignment) :
    Holds (localize G fs) a ∧ (sharedRows G fs).Holds a ↔ Holds fs a ∧ G.Holds a := by
  constructor
  · rintro ⟨all,shared⟩
    refine ⟨fun f hf => ((tighten_exact G f a).mp (all _ (List.mem_map_of_mem hf))).1,?_⟩
    intro e he
    by_cases captured : fs.any (fits e) = true
    · obtain ⟨f,hf,covered⟩ := List.any_eq_true.mp captured
      exact ((tighten_exact G f a).mp (all _ (List.mem_map_of_mem hf))).2 e
        (List.mem_filter.mpr ⟨he,covered⟩)
    · exact shared e (List.mem_filter.mpr ⟨he,by simp [Bool.eq_false_iff.mpr captured]⟩)
  · rintro ⟨body,rows⟩
    refine ⟨?_,fun e he => rows e (List.mem_filter.mp he).1⟩
    intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact (tighten_exact G p a).mpr ⟨body p hp,fun e he => rows e (List.mem_filter.mp he).1⟩

theorem sharedRows_empty (G : Equations) (fs : Body)
    (all : ∀ e ∈ G, ∃ f ∈ fs, e.vars ⊆ f.1) : sharedRows G fs = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨used,notCaptured⟩ := List.mem_filter.mp he
  obtain ⟨f,hf,scope⟩ := all e used
  have captured := List.any_eq_true.mpr ⟨f,hf,(fits_exact e f).mpr scope⟩
  simp [captured] at notCaptured

def acceptsLocalRows (G : Equations) (fs : Body) : Bool :=
  acceptsRows (sharedRows G fs) (localize G fs)

theorem acceptsLocalRows_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    acceptsLocalRows G fs = true ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  rw [acceptsLocalRows,acceptsRows_exact _ _ (localize_valid G fs valid)]
  exact exists_congr (localize_exact G fs)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.localize_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.sharedRows_empty
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.acceptsLocalRows_exact
