import ResidualGuardedParityDelayedSyndromeConditional

/-! Combine two denied joint phases into a binary affine equation. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Paired

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity

abbrev Candidate := (Nat × Nat) × Bool

def equation (candidate : Candidate) : Eqn :=
  ⟨[candidate.1.1,candidate.1.2],candidate.2⟩

theorem equation_exact (candidate : Candidate) (a : Assignment) :
    (equation candidate).Holds a ↔ a candidate.1.1 + a candidate.1.2 = candidate.2 := by
  simp only [equation,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

def candidates (G : Equations) (fs : Body) : List Candidate :=
  let names := XORSAT.labels (Learning.vocabulary G fs)
  names.flatMap fun u => names.flatMap fun v => [((u,v),false),((u,v),true)]

theorem in_candidates {G : Equations} {fs : Body} {u v : Nat} (b : Bool)
    (hu : u ∈ XORSAT.labels G) (hv : v ∈ XORSAT.labels G) :
    ((u,v),b) ∈ candidates G fs := by
  have includeLabels (w : Nat) (hw : w ∈ XORSAT.labels G) : w ∈ XORSAT.labels (Learning.vocabulary G fs) := by
    obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp hw
    exact XORSAT.mem_labels.mpr ⟨e,List.mem_append_left _ he,used⟩
  exact List.mem_flatMap.mpr ⟨u,includeLabels u hu,List.mem_flatMap.mpr ⟨v,includeLabels v hv,by cases b <;> simp⟩⟩

/-- An assumed pair of values is denied when its conditioned affine guard is inconsistent. -/
def denies (k : Nat) (G : Equations) (fs : Body) (e f : Eqn) : Bool :=
  Conditional.denies k (f::G) fs e

theorem denies_exact (k : Nat) (G : Equations) (fs : Body) (e f : Eqn) :
    denies k G fs e f = true ↔ ¬ ∃ a, (Learning.guard k (e::f::G) fs).Holds a :=
  Conditional.denies_exact k (f::G) fs e

theorem denies_sound {k : Nat} {G : Equations} {fs : Body} {e f : Eqn}
    (hit : denies k G fs e f = true) {a : Assignment} (guard : G.Holds a) (body : Holds fs a) :
    ¬ (e.Holds a ∧ f.Holds a) := by
  rintro ⟨left,right⟩
  have assumed : AffineSystem.Holds (f::G) a := by
    simpa only [AffineSystem.Holds,List.forall_mem_cons] using And.intro right guard
  exact (AffineWidthTwo.negate_exact ..).mp (Conditional.discharge hit assumed body) left

def learns (k : Nat) (G : Equations) (fs : Body) (candidate : Candidate) : Bool :=
  let ((u,v),b) := candidate
  denies k G fs (pin (u,false)) (pin (v,!b)) &&
    denies k G fs (pin (u,true)) (pin (v,b))

theorem learns_sound {k : Nat} {G : Equations} {fs : Body} {candidate : Candidate}
    (hit : learns k G fs candidate = true) {a : Assignment} (guard : G.Holds a) (body : Holds fs a) :
    (equation candidate).Holds a := by
  obtain ⟨⟨u,v⟩,b⟩ := candidate
  have miss := Bool.and_eq_true_iff.mp hit
  have across : ¬ (a u = false ∧ a v = !b) := by
    rintro ⟨left,right⟩
    exact denies_sound miss.1 guard body
      ⟨(AffineClauseVolume.pin_holds ..).mpr left,(AffineClauseVolume.pin_holds ..).mpr right⟩
  have down : ¬ (a u = true ∧ a v = b) := by
    rintro ⟨left,right⟩
    exact denies_sound miss.2 guard body
      ⟨(AffineClauseVolume.pin_holds ..).mpr left,(AffineClauseVolume.pin_holds ..).mpr right⟩
  apply (equation_exact ..).mpr
  dsimp only
  cases x : a u <;> cases y : a v <;> cases b <;> simp [x,y] at across down ⊢ <;> decide

def guard (k : Nat) (G : Equations) (fs : Body) : Equations :=
  G ++ ((candidates G fs).filter (learns k G fs)).map equation

theorem row_learned {k : Nat} {G : Equations} {fs : Body} {candidate : Candidate}
    (listed : candidate ∈ candidates G fs) (hit : learns k G fs candidate = true) :
    equation candidate ∈ guard k G fs :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,hit⟩))

theorem guard_exact (k : Nat) (G : Equations) (fs : Body) (a : Assignment) :
    (guard k G fs).Holds a ∧ Holds fs a ↔ G.Holds a ∧ Holds fs a := by
  constructor
  · rintro ⟨guard,body⟩
    exact ⟨fun r hr => guard r (List.mem_append_left _ hr),body⟩
  · rintro ⟨guard,body⟩
    refine ⟨fun r hr => ?_,body⟩
    rcases List.mem_append.mp hr with old | new
    · exact guard r old
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp new
      exact learns_sound (List.mem_filter.mp hp).2 guard body

def probe (k : Nat) (G : Equations) (fs : Body) : Option Bool :=
  Target.probe (guard k G fs) fs

theorem probe_exact (k : Nat) (G : Equations) (fs : Body) {b : Bool}
    (hit : probe k G fs = some b) : b = true ↔ ∃ a, G.Holds a ∧ Holds fs a :=
  (Target.probe_exact _ _ hit).trans (exists_congr (guard_exact k G fs))

theorem probe_rejects (k : Nat) (G : Equations) (fs : Body)
    (no : ¬ ∃ a, (guard k G fs).Holds a) : probe k G fs = some false := by
  have dead : XORSAT.solve (Target.context (guard k G fs) fs) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff ..).mp yes
    exact no ⟨a,fun e he => model e (List.mem_append_left _ he)⟩
  simp only [probe,Target.probe,dead,Bool.not_false,Bool.true_or,ite_true]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Paired

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Paired.guard_exact
