import ResidualSeedAutarkyCompactSeparatorViews

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local)
open PhaseJoin.Cofactor
open TwoTerminal.SignedIncidence.Components
  (discover discover_mem catalogue_closed catalogue_ready seed_hit seed_catalogued atSeed)

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

abbrev Query := CNF Nat × Names

def query (q : Query) : Trim.Query := (q.1,q.1.distinctVars.filter fun v => !q.2.contains v)
def regions (q : Query) : List Names := discover (query q)
def guard (q : Query) : CNF Nat := q.1.filter fun r => r.all (fun l => q.2.contains l.1)

theorem active_iff (q : Query) (v : Nat) :
    v ∈ Blocks.active (query q) ↔ v ∈ q.1.distinctVars ∧ v ∉ q.2 := by
  simp [Blocks.active,query]

theorem cover {q : Query} {v : Nat} (used : v ∈ q.1.distinctVars) (off : v ∉ q.2) :
    ∃ s ∈ regions q,v ∈ s := by
  have h := (active_iff q v).mpr ⟨used,off⟩
  exact ⟨atSeed (query q) v,discover_mem.mpr (seed_catalogued h),seed_hit h⟩

theorem excludes {q : Query} {s : Names} (used : s ∈ regions q) {v : Nat} (seen : v ∈ s) :
    v ∉ q.2 :=
  ((active_iff q v).mp (Blocks.block_scope (discover_mem.mp used) seen)).2

theorem agree {q : Query} {s t : Names} (hs : s ∈ regions q) (ht : t ∈ regions q) {v : Nat}
    (hv : v ∈ s) (hw : v ∈ t) : s = t :=
  Blocks.overlap_equal (catalogue_ready (query q)) (discover_mem.mp hs) (discover_mem.mp ht) hv hw

theorem closed {q : Query} {s : Names} (hs : s ∈ regions q) {r : Clause Nat}
    (hr : r ∈ localRows q.1 s) {l : Literal Nat} (hl : l ∈ r) (off : l.1 ∉ q.2) : l.1 ∈ s := by
  have live : l.1 ∈ q.1.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,l.2,hl⟩)
  exact catalogue_closed (discover_mem.mp hs) r hr l hl
    (Blocks.mem_active.mp ((active_iff q l.1).mpr ⟨live,off⟩)).2

theorem mem_guard {q : Query} {r : Clause Nat} :
    r ∈ guard q ↔ r ∈ q.1 ∧ ∀ l ∈ r,l.1 ∈ q.2 := by
  simp [guard,List.all_eq_true]

def Fits (f : CNF Nat) (ports : Names) (mode a : Nat → Bool) : Prop :=
  f.eval a = true ∧ ∀ v ∈ ports,a v = mode v

/-- Conditioning a boundary fixes the common information across all regions. -/
theorem observed_iff (q : Query) (mode : Nat → Bool) (observed : Names) (value : Nat → Bool) :
    (∃ a : Nat → Bool,Fits q.1 q.2 mode a ∧ ∀ v ∈ observed,a v = value v) ↔
      (guard q).eval mode = true ∧ (∀ v ∈ observed,v ∈ q.2 → mode v = value v) ∧
      ∀ s ∈ regions q,∃ a : Nat → Bool,Fits (localRows q.1 s) q.2 mode a ∧
        ∀ v ∈ observed,v ∈ s → a v = value v := by
  constructor
  · rintro ⟨a,⟨model,pinned⟩,observes⟩
    have rows := (CNF.eval_eq_true_iff ..).mp model
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,fun v hv h => (pinned v h).symm.trans (observes v hv),?_⟩
    · intro r hr
      obtain ⟨source,only⟩ := mem_guard.mp hr
      obtain ⟨l,hl,lit⟩ := (Clause.eval_eq_true_iff ..).mp (rows r source)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(pinned l.1 (only l hl)).symm.trans lit⟩
    · intro s _
      exact ⟨a,⟨(CNF.eval_eq_true_iff ..).mpr
        (fun r hr => rows r (mem_local.mp hr).1),pinned⟩,fun v hv _ => observes v hv⟩
  · rintro ⟨guardWorks,pinValue,locals⟩
    classical
    let choice (s : Names) (hs : s ∈ regions q) := (locals s hs).choose
    let located (v : Nat) := ∃ s ∈ regions q,v ∈ s
    let merged (v : Nat) : Bool :=
      if h : located v then choice h.choose h.choose_spec.1 v
      else if v ∈ q.2 then mode v else value v
    have pins (v : Nat) (inside : v ∈ q.2) : merged v = mode v := by
      have outside : ¬ located v := fun ⟨s,hs,used⟩ => excludes hs used inside
      simp [merged,outside,inside]
    have agrees {s : Names} (hs : s ∈ regions q) {v : Nat} (used : v ∈ s) :
        merged v = choice s hs v := by
      have found : located v := ⟨s,hs,used⟩
      have same : found.choose = s := agree found.choose_spec.1 hs found.choose_spec.2 used
      change (if h : located v then choice h.choose h.choose_spec.1 v
        else if v ∈ q.2 then mode v else value v) = _
      rw [dite_eq_left found]
      simp only [same]
    refine ⟨merged,⟨(CNF.eval_eq_true_iff ..).mpr ?_,pins⟩,?_⟩
    · intro r hr
      by_cases only : ∀ l ∈ r,l.1 ∈ q.2
      · obtain ⟨l,hl,sign⟩ := (Clause.eval_eq_true_iff ..).mp
          ((CNF.eval_eq_true_iff ..).mp guardWorks r (mem_guard.mpr ⟨hr,only⟩))
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(pins l.1 (only l hl)).trans sign⟩
      · push Not at only
        obtain ⟨l,hl,off⟩ := only
        have var := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
        obtain ⟨s,hs,space⟩ := cover var off
        have localR := mem_local.mpr ⟨hr,l,hl,space⟩
        obtain ⟨fromLocal,_⟩ := (locals s hs).choose_spec
        obtain ⟨w,hw,sign⟩ := (Clause.eval_eq_true_iff ..).mp
          ((CNF.eval_eq_true_iff ..).mp fromLocal.1 r localR)
        have evals : merged w.1 = choice s hs w.1 := by
          by_cases on : w.1 ∈ q.2
          · exact (pins w.1 on).trans (fromLocal.2 w.1 on).symm
          · exact agrees hs (closed hs localR hw on)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨w,hw,evals.trans sign⟩
    · intro v hv
      by_cases inside : located v
      · obtain ⟨s,hs,used⟩ := inside
        exact (agrees hs used).trans ((locals s hs).choose_spec.2 v hv used)
      · by_cases on : v ∈ q.2
        · exact (pins v on).trans (pinValue v hv on)
        · simp [merged,inside,on]

#print axioms cover
#print axioms excludes
#print axioms closed
#print axioms observed_iff

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection
