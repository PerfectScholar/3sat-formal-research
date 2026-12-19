import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffine
import ResidualAffineRelativeBasisNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open TwoTerminal (localRows mem_local)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

abbrev Mixed := CanonicalResidual.AffineAbsorption.State
abbrev Sites := List Names
abbrev Layout := Sites × CNF Nat

set_option maxHeartbeats 1500000

def incidenceRow (e : AffineEquation Nat) : Clause Nat := e.vars.map fun v => (v,true)

def incidence (f : XORSAT.System) : CNF Nat := f.map incidenceRow

def sites (f : XORSAT.System) : Sites := regions (incidence f)

def touches (b : Names) (e : AffineEquation Nat) : Bool := e.vars.any b.contains

def inside (b : Names) (r : Clause Nat) : Bool :=
  !r.isEmpty && r.all fun l => b.contains l.1

def cross (ss : Sites) (f : CNF Nat) : CNF Nat :=
  f.filter fun r => !(ss.any fun b => inside b r)

def layout (s : Mixed) : Layout :=
  let ss := sites s.1
  (ss,cross ss s.2)

def piece (s : Mixed) (b : Names) : Mixed :=
  (s.1.filter (touches b),s.2.filter (inside b))

def Extends (s : Mixed) (p : Names) (a : Nat → Bool) : Prop :=
  ∃ w : Nat → Bool, s.1.Holds w ∧ s.2.eval w = true ∧ ∀ v ∈ p, w v = a v

def RegionalModels (s : Mixed) (a : Nat → Bool) : Prop :=
  let out := layout s
  out.2.eval a = true ∧ ∀ b ∈ out.1, Extends (piece s b) (boundary out.2.distinctVars b) a

theorem inside_mem {b : Names} {r : Clause Nat} (placed : inside b r = true) {l : Lit} (hl : l ∈ r) :
    l.1 ∈ b := by
  have all := (Bool.and_eq_true_iff.mp placed).2
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all l hl)

theorem mem_cross {ss : Sites} {f : CNF Nat} {r : Clause Nat} :
    r ∈ cross ss f ↔ r ∈ f ∧ ¬ ∃ b ∈ ss, inside b r = true := by
  simp [cross,List.any_eq_false,not_exists]

theorem affine_region_closed {f : XORSAT.System} {b : Names} (inSites : b ∈ sites f)
    {e : AffineEquation Nat} (used : e ∈ f) (touch : touches b e = true) :
    e.vars ⊆ b := by
  obtain ⟨x,hx,inBlock⟩ := List.any_eq_true.mp touch
  have inFormula : incidenceRow e ∈ incidence f := List.mem_map_of_mem used
  have local_ : incidenceRow e ∈ localRows (incidence f) b :=
    mem_local.mpr ⟨inFormula,(x,true),List.mem_map_of_mem hx,List.contains_iff_mem.mp inBlock⟩
  intro v hv
  exact region_closed inSites local_ (List.mem_map_of_mem (f := fun u => (u,true)) hv)

theorem affine_region_cover {f : XORSAT.System} {e : AffineEquation Nat} (used : e ∈ f)
    (nonempty : e.vars ≠ []) : ∃ b ∈ sites f, touches b e = true := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
  have present : v ∈ (incidence f).vars := CNF.mem_vars.mpr
    ⟨incidenceRow e,List.mem_map_of_mem used,true,List.mem_map_of_mem hv⟩
  obtain ⟨b,hb,bv⟩ := region_cover present
  exact ⟨b,hb,List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr bv⟩⟩

theorem piece_width {s : Mixed} (thin : ProjectedPins.Binary s.2) (b : Names) :
    ProjectedPins.Binary (piece s b).2 := fun r hr => thin r (List.mem_filter.mp hr).1

theorem cross_width {s : Mixed} (thin : ProjectedPins.Binary s.2) : ProjectedPins.Binary (layout s).2 :=
  fun r hr => thin r (mem_cross.mp hr).1

theorem regional_sat (s : Mixed) (affineLive : XORSAT.Satisfiable s.1) :
    (∃ a, RegionalModels s a) ↔ PhaseJoin.AffineClauseVolume.Satisfiable s := by
  constructor
  · rintro ⟨a,base,localModels⟩
    classical
    let out := layout s
    let witness (b : Names) (hb : b ∈ out.1) := (localModels b hb).choose
    let covered (v : Nat) := ∃ b ∈ out.1, v ∈ b
    let glued : Nat → Bool := fun v =>
      if h : covered v then witness h.choose h.choose_spec.1 v else a v
    have agrees (b : Names) (hb : b ∈ out.1) (v : Nat) (inside : v ∈ b) :
        glued v = witness b hb v := by
      have known : covered v := ⟨b,hb,inside⟩
      have same : known.choose = b :=
        region_agree known.choose_spec.1 hb known.choose_spec.2 inside
      unfold glued
      rw [dite_eq_left known]
      simp [same]
    have onCross (v : Nat) (present : v ∈ out.2.distinctVars) : glued v = a v := by
      by_cases h : covered v
      · obtain ⟨b,hb,live⟩ := h
        rw [agrees b hb v live]
        exact (localModels b hb).choose_spec.2.2 v (boundary_mem.mpr ⟨live,present⟩)
      · simp [glued,h]
    refine ⟨glued,?_,?_⟩
    · intro e he
      by_cases empty : e.vars = []
      · obtain ⟨w,model⟩ := affineLive
        simpa only [AffineEquation.Holds,empty,List.map_nil] using model e he
      · obtain ⟨b,hb,touch⟩ := affine_region_cover he empty
        have localEq : e ∈ (piece s b).1 := List.mem_filter.mpr ⟨he,touch⟩
        have legal := (localModels b hb).choose_spec.1 e localEq
        have same : e.vars.map glued = e.vars.map (witness b hb) :=
          List.map_congr_left (fun v hv => agrees b hb v (affine_region_closed hb he touch hv))
        simpa only [AffineEquation.Holds,same] using legal
    · apply (CNF.eval_eq_true_iff _ _).mpr
      intro r hr
      by_cases outside : r ∈ out.2
      · have sat := (CNF.eval_eq_true_iff _ _).mp base r outside
        obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff _ _).mp sat
        have inBase : l.1 ∈ out.2.distinctVars := CNF.mem_distinctVars.mpr
          (CNF.mem_vars.mpr ⟨r,outside,l.2,hl⟩)
        exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,hl,(onCross _ inBase).trans on⟩
      · have owner : ∃ b ∈ out.1, inside b r = true := by
          by_contra absent
          exact outside (mem_cross.mpr ⟨hr,absent⟩)
        obtain ⟨b,hb,there⟩ := owner
        have used : r ∈ (piece s b).2 := List.mem_filter.mpr ⟨hr,there⟩
        have sat := (CNF.eval_eq_true_iff _ _).mp (localModels b hb).choose_spec.2.1 r used
        obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff _ _).mp sat
        exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,hl,(agrees b hb _ (inside_mem there hl)).trans on⟩
  · rintro ⟨a,affine,model⟩
    have all := (CNF.eval_eq_true_iff _ _).mp model
    refine ⟨a,(CNF.eval_eq_true_iff _ _).mpr fun r hr => all r (mem_cross.mp hr).1,?_⟩
    intro b _
    exact ⟨a,fun e he => affine e (List.mem_filter.mp he).1,
      (CNF.eval_eq_true_iff _ _).mpr fun r hr => all r (List.mem_filter.mp hr).1,fun _ _ => rfl⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
