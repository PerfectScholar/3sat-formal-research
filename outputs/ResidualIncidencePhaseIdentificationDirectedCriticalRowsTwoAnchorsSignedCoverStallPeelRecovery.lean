import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeel
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPadding

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel

open Cslib.Logic.PL Cslib.Complexity DistinctSupports
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

namespace Components
export TwoTerminal.SignedIncidence.Components (atSeed discover_mem seed_catalogued seed_hit hop block_walk)
end Components

namespace Art
export BinaryTorsoPath.Articulation (query active_iff regions)
end Art

set_option maxRecDepth 19500
set_option maxHeartbeats 2650000

private theorem copy_in_pad {f : Rows} {u : Nat} {r : Clause'} (live : u ∈ f.vars)
    (hr : r ∈ copy u) : r ∈ pad f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,List.mem_dedup.mpr live,hr⟩)

private theorem root_in_pad {f : Rows} {u : Nat} (live : u ∈ f.vars) :
    home u ∈ (pad f).vars := by
  rw [pad,CNF.vars_append,CNF.vars_relabel]
  exact List.mem_append_left _ (List.mem_map_of_mem live)

private theorem copy_constant (root : Nat) (b : Bool) : (copy root).eval (fun _ => b) = true := by
  rw [copy,CNF.eval_relabel]
  exact Witness.neutral_uniform b

private theorem copy_mixed {root : Nat} {r : Clause'} (used : r ∈ copy root) : Mixed r :=
  mixed_of_constants ((CNF.eval_eq_true_iff ..).mp (copy_constant root false) r used)
    ((CNF.eval_eq_true_iff ..).mp (copy_constant root true) r used)

theorem check_mono {f g : Rows} (small : f ⊆ g) (pass : check g = true) : check f = true := by
  obtain ⟨a,works⟩ := (check_exact g).mp pass
  refine (check_exact f).mpr ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨q,hq,atQ⟩ := List.mem_flatMap.mp hr
  exact (CNF.eval_eq_true_iff ..).mp works r (List.mem_flatMap.mpr ⟨q,small hq,atQ⟩)

theorem certified_region_removed {f : Rows} {root v : Nat} {allowed : TwoTerminal.Names}
    (port : root ∈ f.distinctVars) (live : v ∈ f.distinctVars) (off : v ≠ root) (seed : v ∈ allowed)
    (closed : TwoTerminal.Closed f (root,root) allowed)
    (yes : check (TwoTerminal.localRows f allowed) = true) : v ∈ (areas f).flatten := by
  let q : Rows × Nat := (f,root)
  let key := Art.query q
  let inside := Components.atSeed key v
  have active : v ∈ PhaseJoin.Cofactor.Blocks.active key := (Art.active_iff q v).mpr ⟨live,off⟩
  have region : inside ∈ Art.regions q := Components.discover_mem.mpr (Components.seed_catalogued active)
  have carries {z : Nat} (path : Relation.ReflTransGen (Components.hop key) v z) : z ∈ allowed := by
    induction path with
    | refl => exact seed
    | tail _ h ih =>
      obtain ⟨next,r,hr,⟨b,before⟩,⟨c,after⟩⟩ := h
      have here : r ∈ TwoTerminal.localRows f allowed := TwoTerminal.mem_local.mpr ⟨hr,(_,b),before,ih⟩
      have away := ((Art.active_iff q _).mp next).2
      exact (closed r here (_,c) after).resolve_right (fun e => e.elim away away)
  have subset : TwoTerminal.localRows f inside ⊆ TwoTerminal.localRows f allowed := by
    intro r hr
    obtain ⟨fromF,⟨z,b⟩,atZ,inZ⟩ := TwoTerminal.mem_local.mp hr
    exact TwoTerminal.mem_local.mpr ⟨fromF,(z,b),atZ,
      carries (Components.block_walk active (b := inside) rfl inZ)⟩
  have accept : inside ∈ qualified q := List.mem_filter.mpr ⟨region,check_mono subset yes⟩
  exact List.mem_flatten.mpr ⟨inside,List.mem_flatMap.mpr ⟨root,port,accept⟩,Components.seed_hit active⟩

theorem padding_private_removed {f : Rows} {u v : Nat} (live : u ∈ f.vars)
    (privateV : v ∈ (copy u).vars) (off : v ≠ home u) : v ∈ (areas (pad f)).flatten := by
  let inside := (copy u).vars.filter fun x => x != home u
  have target : v ∈ (pad f).distinctVars := by
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp privateV
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,copy_in_pad live hr,b,hb⟩)
  have localCopy : TwoTerminal.localRows (pad f) inside ⊆ copy u := by
    intro r hr
    obtain ⟨fromPad,⟨z,b⟩,atZ,inZ⟩ := TwoTerminal.mem_local.mp hr
    obtain ⟨inCopy,away⟩ := List.mem_filter.mp inZ
    exact private_row_owned fromPad atZ inCopy (bne_iff_ne.mp away)
  have closed : TwoTerminal.Closed (pad f) (home u,home u) inside := by
    intro r hr l hl
    by_cases eq : l.1 = home u
    · exact .inr (.inl eq)
    · exact .inl (List.mem_filter.mpr
        ⟨CNF.mem_vars.mpr ⟨r,localCopy hr,l.2,by simpa only [Prod.mk.eta] using hl⟩,bne_iff_ne.mpr eq⟩)
  exact certified_region_removed (allowed := inside) (CNF.mem_distinctVars.mpr (root_in_pad live)) target off
    (List.mem_filter.mpr ⟨privateV,bne_iff_ne.mpr off⟩) closed
    (check_of_mixed (fun _ hr => copy_mixed (localCopy hr)))

theorem no_copy_row_survives {f : Rows} {u : Nat} (live : u ∈ f.vars) {r : Clause'} (fromCopy : r ∈ copy u) :
    r ∉ prepare (pad f) := by
  intro keeps
  obtain ⟨v,named,off⟩ := copy_has_private fromCopy
  obtain ⟨l,inRow,eq⟩ := support_mem.mp named
  have privateV : v ∈ (copy u).vars := CNF.mem_vars.mpr
    ⟨r,fromCopy,l.2,by simpa only [← eq,Prod.mk.eta] using inRow⟩
  have removed := padding_private_removed live privateV off
  exact (TwoTerminal.mem_outside.mp keeps).2 l inRow (eq ▸ removed)

theorem recovery_sublist (f : Rows) :
    (prepare (pad f)).Sublist (f.relabel home) := by
  let deleted := (areas (pad f)).flatten
  have empty : TwoTerminal.outsideRows (f.vars.dedup.flatMap copy) deleted = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r seen keeps
    obtain ⟨v,hv,fromCopy⟩ := List.mem_flatMap.mp seen
    apply no_copy_row_survives (List.mem_dedup.mp hv) fromCopy
    change r ∈ (pad f).filter (fun w => !TwoTerminal.touches deleted w)
    exact List.mem_filter.mpr ⟨List.mem_append_right _ seen,keeps⟩
  have fixed : prepare (pad f) = TwoTerminal.outsideRows (f.relabel home) deleted := by
    change TwoTerminal.outsideRows (f.relabel home ++ f.vars.dedup.flatMap copy) deleted = _
    unfold TwoTerminal.outsideRows at *
    rw [List.filter_append,empty,List.append_nil]
  rw [fixed]
  exact List.filter_sublist

theorem recovered_sat (f : Rows) : (prepare (pad f)).Satisfiable ↔ f.Satisfiable :=
  (prepare_sat (pad f)).trans (pad_exact f)

#print axioms check_mono
#print axioms certified_region_removed
#print axioms padding_private_removed
#print axioms no_copy_row_survives
#print axioms recovery_sublist
#print axioms recovered_sat

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel
