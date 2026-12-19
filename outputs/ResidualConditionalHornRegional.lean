import ResidualConditionalHornTwoPinsDecision
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorso

namespace CanonicalResidual.ConditionalHornPairs.Regional

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open PhaseJoin.Cofactor.HornBlock
open TwoTerminal (localRows mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SourceTorso (regions boundary boundary_mem region_closed region_cover region_agree region_unique binaryRows mem_binary)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_mem)

set_option maxRecDepth 19500
set_option maxHeartbeats 3200000

abbrev Names := List Nat
abbrev Parts := Rows × Rows

def internal (components : List Names) (r : Row) : Bool :=
  !r.isEmpty && components.any (fun b => r.all (fun l => b.contains l.1))

/-- Binary clauses within a single ternary region do not expose any of its names. -/
def distribute (components : List Names) (rows : Rows) : Parts :=
  (rows.filter (fun r => !internal components r),rows.filter (internal components))

def partition (f : Rows) : Parts :=
  let wide := ternary f
  let moved := distribute (regions wide) (binaryRows f)
  (moved.1,wide ++ moved.2)

theorem partition_binary (f : Rows) : ∀ r ∈ (partition f).1,r.length ≤ 2 := by
  intro r used
  exact (mem_binary.mp (List.mem_filter.mp used).1).2

theorem partition_body (f : Rows) :
    ∀ r ∈ (partition f).2,r ≠ [] ∧ r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with wide | narrow
  · obtain ⟨_,length⟩ := ternary_mem.mp wide
    exact ⟨by rintro rfl; simp at length,length.le⟩
  · obtain ⟨source,inside⟩ := List.mem_filter.mp narrow
    exact ⟨by rintro rfl; simp [internal] at inside,((mem_binary.mp source).2).trans (by decide)⟩

theorem partition_eval {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    f.eval a = true ↔ (partition f).1.eval a = true ∧ (partition f).2.eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro good
    refine ⟨fun r hr => good r (mem_binary.mp (List.mem_filter.mp hr).1).1,?_⟩
    intro r hr
    rcases List.mem_append.mp hr with wide | narrow
    · exact good r (ternary_mem.mp wide).1
    · exact good r (mem_binary.mp (List.mem_filter.mp narrow).1).1
  · rintro ⟨base,body⟩ r hr
    by_cases short : r.length ≤ 2
    · have binary := mem_binary.mpr ⟨hr,short⟩
      cases here : internal (regions (ternary f)) r with
      | false => exact base r (List.mem_filter.mpr ⟨binary,by simp [here]⟩)
      | true => exact body r (List.mem_append_right _ (List.mem_filter.mpr ⟨binary,here⟩))
    · have wide : r.length = 3 := by have bound := width r hr; omega
      exact body r (List.mem_append_left _ (ternary_mem.mpr ⟨hr,wide⟩))

def RegionalModels (p : Parts) (a : Nat → Bool) : Prop :=
  p.1.eval a = true ∧ ∀ b ∈ regions p.2, ∃ m : Nat → Bool,
    (localRows p.2 b).eval m = true ∧ ∀ v ∈ boundary p.1.distinctVars b,m v = a v

/-- Glue fixed choices of regional models, keeping every chosen regional value. -/
theorem glue_regions (p : Parts) (nonempty : ∀ r ∈ p.2,r ≠ [])
    {a : Nat → Bool} (base : p.1.eval a = true) (m : Names → Nat → Bool)
    (locals : ∀ b ∈ regions p.2, (localRows p.2 b).eval (m b) = true ∧
      ∀ v ∈ boundary p.1.distinctVars b,m b v = a v) :
    ∃ glued : Nat → Bool, (p.1 ++ p.2).eval glued = true ∧
      (∀ v ∈ p.1.vars, glued v = a v) ∧
      (∀ b ∈ regions p.2, ∀ v ∈ b, glued v = m b v) ∧
      ∀ v, (∀ b ∈ regions p.2, v ∉ b) → glued v = a v := by
  classical
  let covered (v : Nat) := ∃ b ∈ regions p.2,v ∈ b
  let glued : Nat → Bool := fun v => if h : covered v then m h.choose v else a v
  have agrees (b : Names) (hb : b ∈ regions p.2) (v : Nat) (inside : v ∈ b) :
      glued v = m b v := by
    have known : covered v := ⟨b,hb,inside⟩
    have chosen : known.choose = b :=
      region_agree known.choose_spec.1 hb known.choose_spec.2 inside
    unfold glued
    rw [dite_eq_left known,chosen]
  have onBase : ∀ v ∈ p.1.vars, glued v = a v := by
    intro v used
    by_cases has : covered v
    · obtain ⟨b,hb,hv⟩ := has
      rw [agrees b hb v hv]
      exact (locals b hb).2 v (boundary_mem.mpr ⟨hv,CNF.mem_distinctVars.mpr used⟩)
    · simp [glued,has]
  refine ⟨glued,?_,onBase,agrees,?_⟩
  swap
  · intro v outside
    exact dite_eq_right (fun ⟨b,hb,hv⟩ => outside b hb hv)
  rw [CNF.eval_append,CNF.eval_congr onBase,base,Bool.true_and]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (nonempty r used)
  obtain ⟨b,hb,live⟩ := region_cover (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩)
  have localRow : r ∈ localRows p.2 b := mem_local.mpr ⟨used,l,hl,live⟩
  have same : r.eval glued = r.eval (m b) :=
    Clause.eval_congr fun l source => agrees b hb l.1 (region_closed hb localRow source)
  exact same.trans ((CNF.eval_eq_true_iff ..).mp (locals b hb).1 r localRow)

theorem regional_models_exact (p : Parts) (nonempty : ∀ r ∈ p.2,r ≠ []) :
    (∃ a,RegionalModels p a) ↔ (p.1 ++ p.2).Satisfiable := by
  constructor
  · rintro ⟨a,base,locals⟩
    classical
    let m (b : Names) := if hb : b ∈ regions p.2 then (locals b hb).choose else a
    have fit (b : Names) (hb : b ∈ regions p.2) := (locals b hb).choose_spec
    obtain ⟨joined,yes,_⟩ := glue_regions p nonempty base m
      (fun b hb => by simpa only [m,dite_eq_left hb] using fit b hb)
    exact ⟨joined,yes⟩
  · rintro ⟨a,model⟩
    rw [CNF.eval_append,Bool.and_eq_true] at model
    refine ⟨a,model.1,fun b _ => ⟨a,?_,fun _ _ => rfl⟩⟩
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model.2 r (mem_local.mp hr).1)

def finishReports (base : Rows) (reports : List (Option Rows)) : Option Rows :=
  if reports.all Option.isSome then some (SourceTorso.assemble base reports) else none

theorem report_mem {base : Rows} {reports : List (Option Rows)} {g : Rows}
    (hit : finishReports base reports = some g) (r : Row) :
    r ∈ g ↔ r ∈ base ∨ ∃ s, some s ∈ reports ∧ r ∈ s := by
  simp only [finishReports] at hit
  split at hit
  next _ =>
    obtain rfl := (Option.some.inj hit).symm
    simp [SourceTorso.assemble,List.mem_flatten]
  next => contradiction

theorem reports_ready {base : Rows} {reports : List (Option Rows)} {g : Rows}
    (hit : finishReports base reports = some g) : reports.all Option.isSome = true := by
  unfold finishReports at hit
  split at hit
  next ready => exact ready
  next => contradiction

theorem finish_reports_eval {base : Rows} {reports : List (Option Rows)} {g : Rows}
    (hit : finishReports base reports = some g) (a : Nat → Bool) :
    g.eval a = true ↔ base.eval a = true ∧ ∀ s, some s ∈ reports → s.eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro good
    exact ⟨fun r hr => good r ((report_mem hit r).mpr (.inl hr)),
      fun s hs r hr => good r ((report_mem hit r).mpr (.inr ⟨s,hs,hr⟩))⟩
  · rintro ⟨before,after⟩ r hr
    rcases (report_mem hit r).mp hr with old | ⟨slice,hs,used⟩
    · exact before r old
    · exact after slice hs r used

#print axioms partition_binary
#print axioms partition_body
#print axioms partition_eval
#print axioms glue_regions
#print axioms regional_models_exact
#print axioms finish_reports_eval

end CanonicalResidual.ConditionalHornPairs.Regional
