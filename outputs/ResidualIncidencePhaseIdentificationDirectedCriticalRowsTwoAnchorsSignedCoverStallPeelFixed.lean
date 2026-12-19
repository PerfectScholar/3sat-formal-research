import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelFixedCertificate
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names mem_local mem_outside outsideRows)
open BinaryTorsoPath.Articulation (regions region_closed active_iff)
open TwoTerminal.SignedIncidence.Components (discover_mem)
open PhaseJoin.Cofactor.Blocks (block_scope)

set_option maxRecDepth 19500
set_option maxHeartbeats 3100000

def attached (f : Rows) (picked : List Names) (inside : Names) : List Names :=
  inside.flatMap fun root => (qualified (f,root)).filter picked.contains

def extended (f : Rows) (picked : List Names) (inside : Names) : Names :=
  inside ++ (attached f picked inside).flatten

theorem mem_attached {f : Rows} {picked : List Names} {inside a : Names} :
    a ∈ attached f picked inside ↔
      ∃ root ∈ inside,a ∈ qualified (f,root) ∧ a ∈ picked := by
  simp only [attached,List.mem_flatMap,List.mem_filter,List.contains_iff_mem]

private theorem from_attached {f : Rows} {picked : List Names} {inside : Names} {v : Nat}
    (hit : v ∈ (attached f picked inside).flatten) : v ∈ picked.flatten := by
  obtain ⟨a,ha,hv⟩ := List.mem_flatten.mp hit
  obtain ⟨_,_,_,hp⟩ := mem_attached.mp ha
  exact List.mem_flatten.mpr ⟨a,hp,hv⟩

private theorem incl_attached {f : Rows} {picked : List Names} {inside a : Names} {root v : Nat}
    (anchor : root ∈ inside) (ready : a ∈ qualified (f,root)) (taken : a ∈ picked) (here : v ∈ a) :
    v ∈ extended f picked inside := List.mem_append_right _
  (List.mem_flatten.mpr ⟨a,mem_attached.mpr ⟨root,anchor,ready,taken⟩,here⟩)

theorem residual_live {f : Rows} {removed : Names} {v : Nat} (used : v ∈ (outsideRows f removed).distinctVars) :
    v ∈ f.distinctVars ∧ v ∉ removed := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  have ⟨old,away⟩ := mem_outside.mp hr
  exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,old,b,hl⟩),away _ hl⟩

theorem region_live {f : Rows} {root : Nat} {inside : Names} (region : inside ∈ regions (f,root))
    {v : Nat} (used : v ∈ inside) : v ∈ f.distinctVars ∧ v ≠ root :=
  (active_iff (f,root) v).mp (block_scope (discover_mem.mp region) used)

private theorem from_picked {f : Rows} {picked : List Names} (subset : picked ⊆ areas f)
    {v : Nat} (used : v ∈ picked.flatten) :
    ∃ port a,a ∈ qualified (f,port) ∧ a ∈ picked ∧ v ∈ a := by
  obtain ⟨a,ha,hv⟩ := List.mem_flatten.mp used
  obtain ⟨p,_,ready⟩ := List.mem_flatMap.mp (subset ha)
  exact ⟨p,a,ready,ha,hv⟩

theorem extended_closed {f : Rows} {picked : List Names} {root : Nat} {inside : Names}
    (subset : picked ⊆ areas f) (region : inside ∈ regions (outsideRows f picked.flatten,root)) :
    TwoTerminal.Closed f (root,root) (extended f picked inside) := by
  intro r hr l hl
  obtain ⟨raw,k,hk,touch⟩ := mem_local.mp hr
  have inherit (port : Nat) (a : Names) (anchor : port ∈ inside) (certified : a ∈ qualified (f,port))
      (taken : a ∈ picked) (w : Literal Nat) (hw : w ∈ r) (hit : w.1 ∈ a) :
      l.1 ∈ extended f picked inside := by
    by_cases same : l.1 = port
    · exact List.mem_append_left _ (same.symm ▸ anchor)
    · have comp := (List.mem_filter.mp certified).1
      have live := region_closed comp (mem_local.mpr ⟨raw,w,hw,hit⟩) hl same
      exact incl_attached anchor certified taken live
  rcases List.mem_append.mp touch with inOld | inNew
  · have noPick := (residual_live (region_live region inOld).1).2
    by_cases encounter : ∃ w ∈ r,w.1 ∈ picked.flatten
    · obtain ⟨w,hw,hD⟩ := encounter
      obtain ⟨port,a,hCert,taken,inA⟩ := from_picked subset hD
      have one : k.1 = port := by
        by_contra apart
        have comp := (List.mem_filter.mp hCert).1
        have buried := region_closed comp (mem_local.mpr ⟨raw,w,hw,inA⟩) hk apart
        exact noPick (List.mem_flatten.mpr ⟨a,taken,buried⟩)
      exact .inl (inherit port a (one ▸ inOld) hCert taken w hw inA)
    · have stays : r ∈ outsideRows f picked.flatten := mem_outside.mpr
        ⟨raw,fun w hw hD => encounter ⟨w,hw,hD⟩⟩
      by_cases same : l.1 = root
      · exact .inr (.inl same)
      · have live := region_closed region (mem_local.mpr ⟨stays,k,hk,inOld⟩) hl same
        exact .inl (List.mem_append_left _ live)
  · obtain ⟨a,ha,atA⟩ := List.mem_flatten.mp inNew
    obtain ⟨port,anchor,certified,taken⟩ := mem_attached.mp ha
    exact .inl (inherit port a anchor certified taken k hk atA)

theorem extended_pass {f : Rows} {picked : List Names} {inside : Names}
    (subset : picked ⊆ areas f) (yes : check (TwoTerminal.localRows (outsideRows f picked.flatten) inside) = true) :
    check (TwoTerminal.localRows f (extended f picked inside)) = true := by
  have kept : outsideRows (TwoTerminal.localRows f (extended f picked inside)) picked.flatten ⊆
      TwoTerminal.localRows (outsideRows f picked.flatten) inside := by
    intro r used
    obtain ⟨near,avoid⟩ := mem_outside.mp used
    obtain ⟨raw,k,hk,touch⟩ := mem_local.mp near
    have insideK : k.1 ∈ inside := (List.mem_append.mp touch).resolve_right
      (fun inNew => avoid k hk (from_attached inNew))
    exact mem_local.mpr ⟨mem_outside.mpr ⟨raw,avoid⟩,k,hk,insideK⟩
  refine (erase_code_batch ?_).mp (check_mono kept yes)
  intro a ha
  exact code_free_mono (fun _ hr => (mem_local.mp hr).1) (area_code_free (subset ha))

theorem subbatch_cannot_unlock {f : Rows} {picked : List Names} (subset : picked ⊆ areas f) {v : Nat}
    (later : v ∈ (areas (outsideRows f picked.flatten)).flatten) : v ∈ (areas f).flatten := by
  obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp later
  obtain ⟨root,port,ready⟩ := List.mem_flatMap.mp hs
  obtain ⟨region,yes⟩ := List.mem_filter.mp ready
  obtain ⟨live,off⟩ := region_live region hv
  exact certified_region_removed (residual_live port).1 (residual_live live).1 off
    (List.mem_append_left _ hv) (extended_closed subset region) (extended_pass subset yes)

theorem second_pass_no_names (f : Rows) : (areas (prepare f)).flatten = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v later
  have initial := subbatch_cannot_unlock (f := f) (picked := areas f) (fun _ h => h) later
  obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp later
  obtain ⟨root,_,ready⟩ := List.mem_flatMap.mp hs
  have live := (region_live (List.mem_filter.mp ready).1 hv).1
  exact (residual_live live).2 initial

theorem prepare_idempotent (f : Rows) : prepare (prepare f) = prepare f := by
  change outsideRows (prepare f) (areas (prepare f)).flatten = prepare f
  rw [second_pass_no_names,outside_nil]

theorem iterate_prepare (f : Rows) (n : Nat) : (prepare^[n+1]) f = prepare f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,prepare_idempotent]

#print axioms extended_closed
#print axioms extended_pass
#print axioms subbatch_cannot_unlock
#print axioms second_pass_no_names
#print axioms prepare_idempotent
#print axioms iterate_prepare

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed
