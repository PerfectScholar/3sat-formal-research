import ResidualTernaryControlBoundary
import ResidualScopeGuardPrivateNative

/-! Recognize exactly when the projected union of two control phases is binary. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open PinSummary.ExteriorScope

def projectPhase (f : CNF Nat) (ns : Names) : CNF Nat :=
  GuardPrivate.summary f (ns.filter f.distinctVars.contains)

theorem projectPhase_row {f : CNF Nat} {ns : Names} {r : Clause Nat} (used : r ∈ projectPhase f ns) :
    r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ ns :=
  ⟨(GuardPrivate.summary_row used).1,fun l hl => (List.mem_filter.mp ((GuardPrivate.summary_row used).2 l hl)).1⟩

theorem projectPhase_exact {f : CNF Nat} (wide : Binary f) (ns : Names) (a : Assignment) :
    (projectPhase f ns).eval a = true ↔ GuardedCoreProjection.Projects f ns a := by
  classical
  have scope : ns.filter f.distinctVars.contains ⊆ f.vars :=
    fun _ h => CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (List.mem_filter.mp h).2)
  rw [projectPhase,GuardPrivate.summary_exact wide scope]
  constructor
  · rintro ⟨t,yes,pins⟩
    let glued (v : Nat) := if v ∈ f.vars then t v else a v
    refine ⟨glued,(CNF.eval_congr (fun v hv => show glued v = t v from ite_eq_left hv)).trans yes,?_⟩
    intro v hv
    by_cases inside : v ∈ f.vars
    · exact (ite_eq_left inside).trans (pins v (List.mem_filter.mpr ⟨hv,
        List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr inside)⟩))
    · exact ite_eq_right inside
  · rintro ⟨t,yes,pins⟩
    exact ⟨t,yes,fun v hv => pins v (List.mem_filter.mp hv).1⟩

def Projection (q : Query) (a : Assignment) : Prop :=
  ∃ t : Assignment, q.1.1.eval t = true ∧ Model q.1.2 t ∧ ∀ v ∈ q.2, t v = a v

def projected (q : Query) : List (CNF Nat) := (phases q.1.1 q.1.2).map fun f => projectPhase f q.2

private theorem phase_binary {q : Query} (base : Binary q.1.1) (low : Binary q.1.2.1) (high : Binary q.1.2.2) :
    ∀ f ∈ phases q.1.1 q.1.2, Binary f := by
  intro f hf r hr
  have side : f = q.1.1 ++ q.1.2.1 ∨ f = q.1.1 ++ q.1.2.2 := by simpa [phases] using hf
  rcases side with rfl | rfl
  · exact (List.mem_append.mp hr).elim (base r) (low r)
  · exact (List.mem_append.mp hr).elim (base r) (high r)

theorem projected_exact {q : Query} (wide : ∀ f ∈ phases q.1.1 q.1.2, Binary f) (a : Assignment) :
    (∃ g ∈ projected q, g.eval a = true) ↔ Projection q a := by
  constructor
  · rintro ⟨g,hg,yes⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨t,model,pins⟩ := (projectPhase_exact (wide f hf) q.2 a).mp yes
    obtain ⟨base,grp⟩ := (phases_exact q.1.1 q.1.2 t).mp ⟨f,hf,model⟩
    exact ⟨t,base,grp,pins⟩
  · rintro ⟨t,base,grp,pins⟩
    obtain ⟨f,hf,model⟩ := (phases_exact q.1.1 q.1.2 t).mpr ⟨base,grp⟩
    exact ⟨_,List.mem_map_of_mem hf,(projectPhase_exact (wide f hf) q.2 a).mpr ⟨t,model,pins⟩⟩

theorem message_of_extension {q : Query} (wide : ∀ f ∈ phases q.1.1 q.1.2, Binary f)
    {a : Assignment} (extends' : Projection q a) : (message q).eval a = true := by
  obtain ⟨t,base,group,pins⟩ := extends'
  obtain ⟨f,hf,model⟩ := (phases_exact q.1.1 q.1.2 t).mpr ⟨base,group⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have eq : r.eval t = r.eval a := Clause.eval_congr fun l hl => pins l.1 ((message_spec hr).2 l hl)
  exact eq ▸ (JointPhaseHull.common_spec wide r).mp (List.mem_filter.mp hr).2 f hf t model

private theorem projected_binary (q : Query) : ∀ f ∈ projected q, Binary f := by
  intro f hf r hr
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
  exact (projectPhase_row hr).1

private theorem message_covers_hull {q : Query} (wide : ∀ f ∈ phases q.1.1 q.1.2, Binary f)
    {a : Assignment} (good : (message q).eval a = true) : (JointPhaseHull.hull (projected q)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have candidate : r ∈ BinaryCoreSummary.catalog q.2 := by
    refine (BinaryCoreSummary.catalog_spec ..).mpr ⟨JointPhaseHull.hull_binary _ hr,?_⟩
    intro l hl
    obtain ⟨g,hg,hflat⟩ := JointPhaseHull.vocabulary_spec.mp (JointPhaseHull.hull_literals hr hl)
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨c,hc,hlc⟩ := List.mem_flatten.mp hflat
    exact (projectPhase_row hc).2 l hlc
  have both : JointPhaseHull.common (phases q.1.1 q.1.2) r = true := by
    apply (JointPhaseHull.common_spec wide r).mpr
    intro f hf t model
    let g := projectPhase f q.2
    have hg : g ∈ projected q := List.mem_map_of_mem hf
    have yes : g.eval t = true := (projectPhase_exact (wide f hf) q.2 t).mpr ⟨t,model,fun _ _ => rfl⟩
    exact (JointPhaseHull.common_spec (projected_binary q) r).mp (List.mem_filter.mp hr).2 g hg t yes
  exact (CNF.eval_eq_true_iff ..).mp good r (List.mem_filter.mpr ⟨candidate,both⟩)

theorem message_implies {q : Query} (wide : ∀ f ∈ phases q.1.1 q.1.2, Binary f)
    {g : CNF Nat} (binary : Binary g) (required : ∀ a, Projection q a → g.eval a = true)
    {a : Assignment} (good : (message q).eval a = true) : g.eval a = true :=
  JointPhaseHull.hull_entails (projected_binary q) binary
    (fun f hf b model => required b ((projected_exact wide b).mp ⟨f,hf,model⟩)) (message_covers_hull wide good)

def inspect (q : Query) : Option (CNF Nat) :=
  let g := message q
  if q.2.length ≤ 2 then some g
  else if JointPhaseCover.covers (g,projected q) then some g else none

theorem inspect_message {q : Query} {g : CNF Nat} (ok : inspect q = some g) : g = message q := by
  by_cases small : q.2.length ≤ 2
  · simpa [inspect,small] using ok.symm
  · by_cases hit : JointPhaseCover.covers (message q,projected q) = true
    · simpa [inspect,small,hit] using ok.symm
    · simp [inspect,small,hit] at ok

theorem inspect_exact {q : Query} {g : CNF Nat} (base : Binary q.1.1) (lo : Binary q.1.2.1)
    (hi : Binary q.1.2.2) (ok : inspect q = some g) (a : Assignment) : g.eval a = true ↔ Projection q a := by
  have wide := phase_binary base lo hi
  rw [inspect_message ok]
  by_cases thin' : q.2.length ≤ 2
  · exact message_exact base lo hi thin' a
  · have hit : JointPhaseCover.covers (message q,projected q) = true := by
      by_contra no
      simp [inspect,thin',no] at ok
    exact ⟨fun good => (projected_exact wide a).mp (JointPhaseCover.covers_sound hit a good),
      message_of_extension wide⟩

theorem inspect_complete {q : Query} (wide : ∀ f ∈ phases q.1.1 q.1.2, Binary f)
    {g : CNF Nat} (binary : Binary g) (exact' : ∀ a, g.eval a = true ↔ Projection q a) :
    (inspect q).isSome = true := by
  have covers' : JointPhaseCover.covers (message q,projected q) = true := by
    have count : (projected q).length ≤ 4 := by simp [projected,phases]
    apply (JointPhaseCover.covers_spec _ _ count (fun _ hr => (message_spec hr).1)).mpr
    intro a good
    apply (projected_exact wide a).mpr
    exact (exact' a).mp (message_implies wide binary (fun b => (exact' b).mpr) good)
  simp [inspect,covers']

theorem inspect_iff_binary {q : Query} (base : Binary q.1.1) (lo : Binary q.1.2.1) (hi : Binary q.1.2.2) :
    (inspect q).isSome = true ↔ ∃ g : CNF Nat, Binary g ∧ ∀ a, g.eval a = true ↔ Projection q a := by
  constructor
  · intro good
    cases h : inspect q with
    | none => simp [h] at good
    | some g =>
      refine ⟨g,?_,inspect_exact base lo hi h⟩
      rw [inspect_message h]
      exact fun _ hr => (message_spec hr).1
  · rintro ⟨g,wide,rep⟩
    exact inspect_complete (phase_binary base lo hi) wide rep

theorem inspect_gap {q : Query} (base : Binary q.1.1) (lo : Binary q.1.2.1) (hi : Binary q.1.2.2)
    (failed : inspect q = none) : ∃ a : Assignment, (message q).eval a = true ∧ ¬ Projection q a := by
  by_contra no
  push Not at no
  have exact' (a' : Assignment) := Iff.intro (no a') (message_of_extension (phase_binary base lo hi))
  have found := inspect_complete (phase_binary base lo hi) (fun _ hr => (message_spec hr).1) exact'
  simp [failed] at found

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide
