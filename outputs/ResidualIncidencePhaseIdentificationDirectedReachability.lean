import ResidualIncidencePhaseIdentificationDirectedNative
import ResidualColourPaletteBoundaryGateWitnessFunctionalRootsNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle)

namespace Source
export CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots
  (strict strict_exact reaches minimal minimal_exact minimal_covers before_poly)
end Source

set_option maxRecDepth 19500
set_option maxHeartbeats 1900000

def topology (es : List Rule) : Rows :=
  es.map fun e => [(e.1,false),(e.2.1,true)]

def Arc (es : List Rule) (x y : Nat) : Prop :=
  ∃ e ∈ es, e.1 = x ∧ e.2.1 = y

abbrev Reach (es : List Rule) := Relation.ReflTransGen (Arc es)

def tag (v : Nat) : Clause' × Nat := ([],v)

def reads (o : Oracle) (x y : Nat) : Bool := Source.reaches o (tag x) (tag y)

def before (o : Oracle) (x y : Nat) : Bool := Source.strict (Source.reaches o) (tag x) (tag y)

def roots (names : List Nat) (es : List Rule) : List Nat :=
  let o := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (topology es)
  names.filter fun y => !(names.any fun x => before o x y)

def Covers (es : List Rule) (names starters : List Nat) : Prop :=
  ∀ y ∈ names, ∃ x ∈ starters, Reach es x y

private theorem topology_width (es : List Rule) : ∀ r ∈ topology es,r.length ≤ 2 := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact Nat.le_refl 2

private theorem arc_model {es : List Rule} {a : Nat → Bool} (model : (topology es).eval a = true)
    {x y : Nat} (arc : Arc es x y) (on : a x = true) : a y = true := by
  obtain ⟨e,used,hx,hy⟩ := arc
  have h := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem (f := fun r : Rule =>
    [(r.1,false),(r.2.1,true)]) used)
  simpa [hx,hy,on,Clause.eval,Literal.eval] using h

theorem reads_exact (es : List Rule) (x y : Nat) :
    reads (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (topology es)) x y = true ↔ Reach es x y := by
  have engine := BinaryClauseMinimum.table_exact (topology_width es) (x,true) (y,true)
  change reads (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (topology es)) x y = true ↔ _
  refine engine.trans ?_
  constructor
  · intro implied
    classical
    let reached : Nat → Bool := fun v => decide (Reach es x v)
    have model : (topology es).eval reached = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
      by_cases yes : Reach es x e.1
      · have later := yes.tail (show Arc es e.1 e.2.1 from ⟨e,he,rfl,rfl⟩)
        simp [reached,Clause.eval,Literal.eval,later]
      · simp [reached,Clause.eval,Literal.eval,yes]
    have here : reached x = true := decide_eq_true Relation.ReflTransGen.refl
    exact of_decide_eq_true (implied reached model here)
  · intro path a model on
    clear engine
    induction path with
    | refl => exact on
    | tail _ edge ih => exact arc_model model edge ih

theorem roots_mem {names : List Nat} {es : List Rule} {v : Nat} : v ∈ roots names es ↔
    v ∈ names ∧ ∀ u ∈ names, Reach es u v → Reach es v u ∧ v ≤ u := by
  simp only [roots,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨live,test⟩
    refine ⟨live,fun u hu forward => ⟨?_,?_⟩⟩
    · by_contra no
      have off : reads (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (topology es)) v u = false :=
        Bool.eq_false_of_not_eq_true (fun yes => no ((reads_exact es v u).mp yes))
      apply test
      exact List.any_eq_true.mpr ⟨u,hu,Source.strict_exact.mpr ⟨(reads_exact es u v).mpr forward,.inl off⟩⟩
    · by_contra no
      apply test
      exact List.any_eq_true.mpr ⟨u,hu,Source.strict_exact.mpr ⟨(reads_exact es u v).mpr forward,
        .inr (Nat.lt_of_not_ge no)⟩⟩
  · rintro ⟨live,least⟩
    refine ⟨live,?_⟩
    intro any
    obtain ⟨u,hu,step⟩ := List.any_eq_true.mp any
    obtain ⟨forward,left | right⟩ := Source.strict_exact.mp step
    all_goals have ⟨back,ge⟩ := least u hu ((reads_exact es u v).mp forward)
    · exact Bool.false_ne_true (left.symm.trans ((reads_exact es v u).mpr back))
    · exact Nat.not_lt_of_ge ge right

theorem roots_nodup {names : List Nat} (nodup : names.Nodup) (es : List Rule) :
    (roots names es).Nodup := nodup.filter _

theorem roots_cover (names : List Nat) (es : List Rule) : Covers es names (roots names es) := by
  let relation := Source.reaches (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (topology es))
  have cover := Source.minimal_covers (names.map tag) (r := relation)
    (fun v => (reads_exact es v.2 v.2).mpr Relation.ReflTransGen.refl)
    (fun {u v w} uv vw => (reads_exact es u.2 w.2).mpr
      (((reads_exact es u.2 v.2).mp uv).trans ((reads_exact es v.2 w.2).mp vw)))
  intro v hv
  obtain ⟨p,hp,reached⟩ := cover (tag v) (List.mem_map_of_mem hv)
  obtain ⟨used,noStrict⟩ := Source.minimal_exact.mp hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp used
  have root : u ∈ roots names es := by
    apply List.mem_filter.mpr
    refine ⟨hu,?_⟩
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨w,hw,better⟩ := List.any_eq_true.mp yes
    exact noStrict (tag w) (List.mem_map_of_mem hw) better
  exact ⟨u,root,(reads_exact es u v).mp reached⟩

theorem roots_incomparable {names : List Nat} {es : List Rule} {u v : Nat}
    (hu : u ∈ roots names es) (hv : v ∈ roots names es) (path : Reach es u v) : u = v := by
  obtain ⟨back,vu⟩ := (roots_mem.mp hv).2 u (roots_mem.mp hu).1 path
  have uv := ((roots_mem.mp hu).2 v (roots_mem.mp hv).1 back).2
  exact Nat.le_antisymm uv vu

theorem roots_minimum {names starters : List Nat} {es : List Rule}
    (nodup : names.Nodup) (within : starters ⊆ names) (cover : Covers es names starters) :
    (roots names es).length ≤ starters.toFinset.card := by
  classical
  let A := (roots names es).toFinset
  let B := starters.toFinset
  have reachFrom (v : ↥A) := cover v.1 (roots_mem.mp (List.mem_toFinset.mp v.2)).1
  let pick (v : ↥A) : ↥B := ⟨(reachFrom v).choose,List.mem_toFinset.mpr (reachFrom v).choose_spec.1⟩
  have assigned (v : ↥A) : Reach es (pick v).1 v.1 := (reachFrom v).choose_spec.2
  have distinct : Function.Injective pick := by
    intro u v same
    apply Subtype.ext
    have first := List.mem_toFinset.mp u.2
    have second := List.mem_toFinset.mp v.2
    have back := ((roots_mem.mp first).2 _ (within (List.mem_toFinset.mp (pick u).2)) (assigned u)).1
    have agree : (pick u).1 = (pick v).1 := congrArg Subtype.val same
    exact roots_incomparable first second ((agree ▸ back).trans (assigned v))
  have least : A.card ≤ B.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick distinct
  simpa only [A,B,List.toFinset_card_of_nodup (roots_nodup nodup es)] using least

#print axioms reads_exact
#print axioms roots_cover
#print axioms roots_incomparable
#print axioms roots_minimum

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability
