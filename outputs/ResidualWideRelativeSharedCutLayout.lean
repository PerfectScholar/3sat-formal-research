import ResidualWideRelativeComponents
import ResidualBinaryTorsoArticulation

/-! A support layout computed with a set of names hidden works for every consistent
choice of values for those names. Its structural validity does not depend on consistency. -/
namespace CanonicalResidual.WideRelativeCompletion.SharedCutLayout

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Names)
open Entry.Exterior (Batch)
open CanonicalResidual.WideRelativeCompletion.Components (Layout piece placed placed_exact scaffold shape)
open TwoTerminal (localRows mem_local)
open TwoTerminal.SignedIncidence.Components
  (discover discover_mem catalogue_closed catalogue_ready seed_hit seed_catalogued atSeed)
open PhaseJoin.Cofactor

def query (f : CNF Nat) (held : Names) : Trim.Query :=
  (f,f.distinctVars.filter fun v => !held.contains v)

def areas (f : CNF Nat) (held : Names) : List Names :=
  discover (query f held)

set_option maxHeartbeats 1450000

private theorem active_exact (f : CNF Nat) (held : Names) (v : Nat) :
    v ∈ Blocks.active (query f held) ↔ v ∈ f.distinctVars ∧ v ∉ held := by
  simp [Blocks.active,query]

private theorem area_cover {f : CNF Nat} {held : Names} {v : Nat}
    (live : v ∈ f.distinctVars) (off : v ∉ held) : ∃ ns ∈ areas f held,v ∈ ns := by
  have active := (active_exact f held v).mpr ⟨live,off⟩
  exact ⟨atSeed (query f held) v,discover_mem.mpr (seed_catalogued active),seed_hit active⟩

private theorem area_closed {f : CNF Nat} {held ns : Names} (part : ns ∈ areas f held)
    {c : Clause Nat} (touched : c ∈ localRows f ns) {l : Literal Nat} (inside : l ∈ c)
    (off : l.1 ∉ held) : l.1 ∈ ns := by
  have live : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨c,(mem_local.mp touched).1,l.2,inside⟩)
  exact catalogue_closed (discover_mem.mp part) c touched l inside
    (Blocks.mem_active.mp ((active_exact f held l.1).mpr ⟨live,off⟩)).2

private theorem scope_area {f : CNF Nat} {c : Clause Nat} {held : Names} (source : c ∈ f)
    {ss : Names} (support : ∀ x ∈ ss, x ∉ held ∧ ∃ l ∈ c,l.1 = x) :
    ∃ ns ∈ ([] :: areas f held),placed ns ss = true := by
  cases ss with
  | nil => exact ⟨[],List.mem_cons_self,rfl⟩
  | cons x tail =>
    obtain ⟨off,l,hl,rfl⟩ := support x List.mem_cons_self
    have live : l.1 ∈ f.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,source,l.2,hl⟩)
    obtain ⟨ns,found,inside⟩ := area_cover live off
    refine ⟨ns,List.mem_cons_of_mem _ found,(placed_exact ..).mpr ⟨by simp [List.ne_nil_of_mem inside],?_⟩⟩
    have row : c ∈ localRows f ns := mem_local.mpr ⟨source,l,hl,inside⟩
    intro w hw
    obtain ⟨away,u,used,rfl⟩ := support w hw
    exact area_closed found row used away

private theorem literal_survives {c : Clause Nat} {p l : Literal Nat}
    (kept : p ∉ c) (survived : l ∈ c.filter (· ≠ (p.1,!p.2))) :
    l ∈ c ∧ l.1 ≠ p.1 := by
  obtain ⟨old,different⟩ := List.mem_filter.mp survived
  refine ⟨old,?_⟩
  rcases p with ⟨v,bit⟩
  rcases l with ⟨w,b⟩
  intro on
  change w = v at on
  subst w
  have neq : (v,b) ≠ (v,!bit) := of_decide_eq_true different
  cases bit <;> cases b <;> simp_all

theorem restrict_clause_support {f : CNF Nat} {ps : Clause Nat} {c : Clause Nat}
    (kept : c ∈ f.restrictList ps) :
    ∃ original ∈ f,∀ l ∈ c, l ∈ original ∧ l.1 ∉ ps.map Prod.fst := by
  induction ps generalizing f with
  | nil => exact ⟨c,kept,fun l here => ⟨here,List.not_mem_nil⟩⟩
  | cons p rest ih =>
    change c ∈ (f.restrict p.1 p.2).restrictList rest at kept
    obtain ⟨before,prior,survived⟩ := ih kept
    obtain ⟨old,original,notTrue,rfl⟩ := CNF.mem_restrict.mp prior
    refine ⟨old,original,fun l hl => ?_⟩
    have fromMid := survived l hl
    have fromOld := literal_survives notTrue fromMid.1
    exact ⟨fromOld.1,by simpa only [List.map_cons,List.mem_cons,not_or] using ⟨fromOld.2,fromMid.2⟩⟩

theorem layout_restrict (batch : Batch) (ps : Clause Nat) :
    Layout (SharedPivot.Condition.restrict batch ps) ([] :: areas (scaffold batch) (ps.map Prod.fst)) := by
  constructor
  · intro ns ms v left right there here
    rcases List.mem_cons.mp left with rfl | hl
    · contradiction
    rcases List.mem_cons.mp right with rfl | hr
    · contradiction
    exact Blocks.overlap_equal (catalogue_ready _) (discover_mem.mp hl) (discover_mem.mp hr) there here
  · intro c used
    obtain ⟨old,original,support⟩ := restrict_clause_support used
    have full : old ∈ scaffold batch := List.mem_append_left _ original
    obtain ⟨ns,listed,fit⟩ := scope_area full (ss := c.map Prod.fst) (by
      intro v hv
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
      exact ⟨(support l hl).2,l,(support l hl).1,rfl⟩)
    exact ⟨ns,listed,List.mem_filter.mpr ⟨used,fit⟩⟩
  · intro r used
    obtain ⟨old,prior,rfl⟩ := List.mem_map.mp used
    have full : shape old.1 ∈ scaffold batch := List.mem_append_right _ (List.mem_map_of_mem prior)
    obtain ⟨ns,listed,fit⟩ := scope_area (held := ps.map Prod.fst) full
      (ss := (old.1.filter fun v => !(ps.map Prod.fst).contains v)) (by
        intro v hv
        obtain ⟨pre,off⟩ := List.mem_filter.mp hv
        exact ⟨by simpa using off,(v,true),List.mem_map_of_mem pre,rfl⟩)
    exact ⟨ns,listed,List.mem_filter.mpr ⟨List.mem_map_of_mem prior,fit⟩⟩

theorem areas_single (f : CNF Nat) (v : Nat) :
    areas f [v] = BinaryTorsoPath.Articulation.regions (f,v) := by
  unfold areas BinaryTorsoPath.Articulation.regions query BinaryTorsoPath.Articulation.query
  congr 1
  simp only [Prod.mk.injEq,true_and]
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simp [ne_comm]

end CanonicalResidual.WideRelativeCompletion.SharedCutLayout
