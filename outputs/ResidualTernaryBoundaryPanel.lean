import ResidualTernaryControlBoundaryWideNative

/-! An exact binary exterior summary of a bounded disjunction of binary phases. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Panel

open Cslib.Logic.PL
open SemanticJointPivot (Binary)

abbrev Form := CNF Nat
abbrev Query := List Form × Names

def Projection (q : Query) (a : Assignment) : Prop :=
  ∃ t : Assignment, (∃ f ∈ q.1, f.eval t = true) ∧ ∀ v ∈ q.2, t v = a v

def projected (q : Query) : List Form := q.1.map (Wide.projectPhase · q.2)

def message (q : Query) : Form := (BinaryCoreSummary.catalog q.2).filter (JointPhaseHull.common q.1)

theorem message_spec {q : Query} {r : Clause Nat} (hr : r ∈ message q) :
    r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ q.2 :=
  (BinaryCoreSummary.catalog_spec ..).mp (List.mem_filter.mp hr).1

theorem projected_exact {q : Query} (wide : ∀ f ∈ q.1, Binary f) (a : Assignment) :
    (∃ g ∈ projected q, g.eval a = true) ↔ Projection q a := by
  constructor
  · rintro ⟨g,hg,yes⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨t,model,pins⟩ := (Wide.projectPhase_exact (wide f hf) q.2 a).mp yes
    exact ⟨t,⟨f,hf,model⟩,pins⟩
  · rintro ⟨t,⟨f,hf,model⟩,pins⟩
    exact ⟨_,List.mem_map_of_mem hf,(Wide.projectPhase_exact (wide f hf) q.2 a).mpr ⟨t,model,pins⟩⟩

theorem extension_message {q : Query} (wide : ∀ f ∈ q.1, Binary f) {a : Assignment}
    (extends' : Projection q a) : (message q).eval a = true := by
  obtain ⟨t,⟨f,hf,model⟩,pins⟩ := extends'
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have eq : r.eval t = r.eval a := Clause.eval_congr fun l hl => pins l.1 ((message_spec hr).2 l hl)
  exact eq ▸ (JointPhaseHull.common_spec wide r).mp (List.mem_filter.mp hr).2 f hf t model

private theorem projected_binary (q : Query) : ∀ f ∈ projected q, Binary f := by
  intro g hg r hr
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
  exact (Wide.projectPhase_row hr).1

private theorem message_hull {q : Query} (wide : ∀ f ∈ q.1, Binary f) {a : Assignment}
    (good : (message q).eval a = true) : (JointPhaseHull.hull (projected q)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have candidate : r ∈ BinaryCoreSummary.catalog q.2 := by
    refine (BinaryCoreSummary.catalog_spec ..).mpr ⟨JointPhaseHull.hull_binary _ hr,?_⟩
    intro l hl
    obtain ⟨g,hg,hflat⟩ := JointPhaseHull.vocabulary_spec.mp (JointPhaseHull.hull_literals hr hl)
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨c,hc,hlc⟩ := List.mem_flatten.mp hflat
    exact (Wide.projectPhase_row hc).2 l hlc
  have common : JointPhaseHull.common q.1 r = true := by
    apply (JointPhaseHull.common_spec wide r).mpr
    intro f hf t model
    let p := Wide.projectPhase f q.2
    have present : p ∈ projected q := List.mem_map_of_mem hf
    have yes : p.eval t = true := (Wide.projectPhase_exact (wide f hf) q.2 t).mpr ⟨t,model,fun _ _ => rfl⟩
    exact (JointPhaseHull.common_spec (projected_binary q) r).mp (List.mem_filter.mp hr).2 p present t yes
  exact (CNF.eval_eq_true_iff ..).mp good r (List.mem_filter.mpr ⟨candidate,common⟩)

theorem message_implies {q : Query} (wide : ∀ f ∈ q.1, Binary f) {g : Form} (short : Binary g)
    (property : ∀ a, Projection q a → g.eval a = true) {a : Assignment}
    (good : (message q).eval a = true) : g.eval a = true :=
  JointPhaseHull.hull_entails (projected_binary q) short
    (fun f hf b model => property b ((projected_exact wide b).mp ⟨f,hf,model⟩)) (message_hull wide good)

theorem testTuples_spec (cap : Nat) (f : Form) (ps : List Form) (small : ps.length ≤ cap) (short : Binary f) :
    JointPhaseCover.testTuples cap (f,ps,[]) = true ↔ ∀ a, f.eval a = true → ∃ g ∈ ps, g.eval a = true := by
  have gate : (f.all fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (short r hr)
  have eq : JointPhaseCover.testTuples cap (f,ps,[]) = JointPivot.implies (f,JointPhaseCover.disjunction cap ps) := by
    simp only [JointPhaseCover.testTuples_eq,List.nil_append,JointPivot.implies,gate,ite_true]
    rfl
  rw [eq,JointPivot.implies_spec _ _ short]
  simp only [JointPhaseCover.disjunction_eval _ _ small]

def inspect (cap : Nat) (q : Query) : Option Form :=
  if q.1.length ≤ cap then
    let g := message q
    if JointPhaseCover.testTuples cap (g,projected q,[]) then some g else none
  else none

theorem inspect_some {cap : Nat} {q : Query} {g : Form} (ok : inspect cap q = some g) :
    q.1.length ≤ cap ∧ g = message q ∧ JointPhaseCover.testTuples cap (message q,projected q,[]) = true := by
  by_cases small : q.1.length ≤ cap
  · by_cases good : JointPhaseCover.testTuples cap (message q,projected q,[]) = true
    · exact ⟨small,by simpa [inspect,small,good] using ok.symm,good⟩
    · simp [inspect,small,good] at ok
  · simp [inspect,small] at ok

theorem inspect_exact {cap : Nat} {q : Query} (wide : ∀ f ∈ q.1, Binary f) {g : Form}
    (ok : inspect cap q = some g) (a : Assignment) : g.eval a = true ↔ Projection q a := by
  obtain ⟨small,rfl,passes⟩ := inspect_some ok
  have room : (projected q).length ≤ cap := by simpa only [projected,List.length_map] using small
  have short : Binary (message q) := fun _ hr => (message_spec hr).1
  exact ⟨fun h => (projected_exact wide a).mp ((testTuples_spec _ _ _ room short).mp passes a h),
    extension_message wide⟩

theorem inspect_iff_binary {cap : Nat} {q : Query} (wide : ∀ f ∈ q.1, Binary f) :
    (inspect cap q).isSome = true ↔ q.1.length ≤ cap ∧
      ∃ g : Form, Binary g ∧ ∀ a, g.eval a = true ↔ Projection q a := by
  constructor
  · intro yes
    cases h : inspect cap q with
    | none => simp [h] at yes
    | some g =>
      obtain ⟨small,rfl,_⟩ := inspect_some h
      exact ⟨small,_,(fun _ hr => (message_spec hr).1),inspect_exact wide h⟩
  · rintro ⟨small,g,short,exact'⟩
    have room : (projected q).length ≤ cap := by simpa only [projected,List.length_map] using small
    have passes := (testTuples_spec cap (message q) (projected q) room (fun _ hr => (message_spec hr).1)).mpr
      fun a h => (projected_exact wide a).mpr ((exact' a).mp (message_implies wide short (fun b => (exact' b).mpr) h))
    simp [inspect,small,passes]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Panel
