import ResidualPhaseChoiceHellyProductGlobalFailure

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Exterior

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data supports)
open WideRelativeCompletion.PairCompatibility

set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

def absorbs (d : Data) (old keep : Choice) : Bool :=
  (witnesses d).all fun w => supports d.1 w old || !supports d.1 w keep

def wins (d : Data) (label : Choice) (keep : Choice) : Bool :=
  (classOf d keep == label) &&
  (pool d).all fun old => classOf d old != label || absorbs d old keep

def best (d : Data) (label : Choice) : Option Choice := (pool d).find? (wins d label)

def representative (d : Data) (a : Choice) : Choice := (best d (classOf d a)).getD a

def collapse (d : Data) : Data := (d.1,(d.2.1,((pool d).map (representative d)).dedup))

def ready (d : Data) : Bool :=
  shape d (tagged d) && (pool d).all fun a => (best d (classOf d a)).isSome

def uncovered (d : Data) : Bool :=
  (witnesses d).all fun w => (pool d).any fun a => !supports d.1 w a

def run (d : Data) : Option Bool :=
  if ready d then some (uncovered (collapse d)) else none

private theorem replacement {d : Data} {a : Choice} (alive : a ∈ d.2.2) :
    representative d a ∈ d.2.2 ∧ classOf d (representative d a) = classOf d a ∧
      ∀ w ∈ d.1.2.1, supports d.1 w a = false → supports d.1 w (representative d a) = false := by
  cases chosen : best d (classOf d a) with
  | none =>
    simp only [representative,chosen,Option.getD_none]
    exact ⟨alive,True.intro,fun _ _ h => h⟩
  | some k =>
    have found : (pool d).find? (wins d (classOf d a)) = some k := chosen
    have lives := List.mem_of_find?_eq_some found
    have won : wins d (classOf d a) k = true := List.find?_some found
    obtain ⟨eq,scope⟩ := Bool.and_eq_true_iff.mp won
    have label := beq_iff_eq.mp eq
    simp only [representative,chosen,Option.getD_some]
    refine ⟨List.mem_dedup.mp lives,label,?_⟩
    intro w hw off
    have covers : absorbs d a k = true := by
      simpa using List.all_eq_true.mp scope a (List.mem_dedup.mpr alive)
    have test := List.all_eq_true.mp covers w (List.mem_dedup.mpr hw)
    simpa only [off,Bool.false_or,Bool.not_eq_true'] using test

private theorem collapse_live {d : Data} {a : Choice} (used : a ∈ (collapse d).2.2) :
    a ∈ d.2.2 := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact (replacement (List.mem_dedup.mp hb)).1

private theorem in_collapse {d : Data} {a : Choice} (live : a ∈ d.2.2) :
    representative d a ∈ (collapse d).2.2 :=
  List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_dedup.mpr live))

theorem collapse_exact {d : Data} (cert : shape d (tagged d) = true) :
    AllCoherent (collapse d) ↔ AllCoherent d := by
  constructor
  · intro covered q live agree
    let lifted := q.map (representative d)
    have liveLifted (a : Choice) (ha : a ∈ lifted) : a ∈ (collapse d).2.2 := by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact in_collapse (live b hb)
    have agreeLifted (a : Choice) (ha : a ∈ lifted) (b : Choice) (hb : b ∈ lifted) :
        coherent (collapse d).2.1 a b = true := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      have xx := replacement (live x hx)
      have yy := replacement (live y hy)
      apply (shape_spec cert xx.1 yy.1).mpr
      rcases (shape_spec cert (live x hx) (live y hy)).mp (agree x hx y hy) with eq | apart
      · exact .inl (congrArg (representative d) eq)
      · exact .inr (by rw [xx.2.1,yy.2.1]; exact apart)
    obtain ⟨w,hw,on⟩ := covered lifted liveLifted agreeLifted
    refine ⟨w,hw,fun a ha => ?_⟩
    apply Bool.eq_true_of_not_eq_false
    intro off
    have miss := (replacement (live a ha)).2.2 w hw off
    exact Bool.false_ne_true (miss.symm.trans (on _ (List.mem_map_of_mem ha)))
  · intro covered q live agree
    exact covered q (fun _ h => collapse_live (live _ h)) agree

theorem collapse_global {d : Data} (cert : shape d (tagged d) = true) :
    (compile (collapse d)).Satisfiable ↔ (compile d).Satisfiable :=
  (compile_exact _).trans ((not_congr (collapse_exact cert)).trans (compile_exact _).symm)

private theorem equal_class_same {d : Data} {a b : Choice} (label : classOf d a = classOf d b)
    (found : (best d (classOf d a)).isSome = true) :
    representative d a = representative d b := by
  have bBest : best d (classOf d b) = best d (classOf d a) := congrArg (best d) label.symm
  cases h : best d (classOf d a) with
  | none => simp [h] at found
  | some k => simp only [representative,bBest,h,Option.getD_some]

theorem collapsed_coherent {d : Data} (precise : ready d = true) :
    ∀ a ∈ (collapse d).2.2, ∀ b ∈ (collapse d).2.2, coherent d.2.1 a b = true := by
  obtain ⟨shapeHere,assigned⟩ := Bool.and_eq_true_iff.mp precise
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ha)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hb)
  have xKeep := replacement (List.mem_dedup.mp hx)
  have yKeep := replacement (List.mem_dedup.mp hy)
  apply (shape_spec shapeHere xKeep.1 yKeep.1).mpr
  by_cases same : classOf d x = classOf d y
  · exact Or.inl (equal_class_same same (List.all_eq_true.mp assigned x hx))
  · exact Or.inr (by rw [xKeep.2.1,yKeep.2.1]; exact same)

theorem uncovered_exact {d : Data}
    (coherentPool : ∀ a ∈ d.2.2, ∀ b ∈ d.2.2, coherent d.2.1 a b = true) :
    uncovered d = true ↔ ¬ AllCoherent d := by
  constructor
  · intro missingAll pass
    obtain ⟨w,hw,on⟩ := pass d.2.2 (fun _ h => h) coherentPool
    obtain ⟨a,ha,failed⟩ := List.any_eq_true.mp (List.all_eq_true.mp missingAll w (List.mem_dedup.mpr hw))
    have miss : supports d.1 w a = false := (Bool.not_eq_true' _) ▸ failed
    exact Bool.false_ne_true (miss.symm.trans (on a (List.mem_dedup.mp ha)))
  · intro fails
    apply List.all_eq_true.mpr
    intro w hw
    cases any : (pool d).any (fun a => !supports d.1 w a) with
    | true => rfl
    | false =>
      exfalso
      apply fails
      intro q live _
      refine ⟨w,List.mem_dedup.mp hw,?_⟩
      intro a ha
      have misses : (!supports d.1 w a) = false := Bool.eq_false_iff.mpr fun off =>
        Bool.false_ne_true (any.symm.trans (List.any_eq_true.mpr ⟨a,List.mem_dedup.mpr (live a ha),off⟩))
      exact (Bool.not_eq_false' _) ▸ misses

theorem run_exact {d : Data} {b : Bool} (answer : run d = some b) :
    b = true ↔ ¬ AllCoherent d := by
  unfold run at answer
  split at answer
  · next precise =>
    have bit := Option.some.inj answer
    rw [← bit]
    exact (uncovered_exact (collapsed_coherent precise)).trans
      (not_congr (collapse_exact (Bool.and_eq_true_iff.mp precise).1))
  · contradiction

theorem collapse_pool_bound (d : Data) : (collapse d).2.2.length ≤ d.2.2.length := by
  calc
    (collapse d).2.2.length ≤ ((pool d).map (representative d)).length := (List.dedup_sublist _).length_le
    _ = (pool d).length := List.length_map _
    _ ≤ d.2.2.length := (List.dedup_sublist _).length_le

theorem split_class_declines {d : Data} {a b : Choice} {w v : Lit}
    (ha : a ∈ d.2.2) (hb : b ∈ d.2.2) (same : classOf d a = classOf d b)
    (hw : w ∈ d.1.2.1) (hv : v ∈ d.1.2.1)
    (offW : supports d.1 w a = false) (offV : supports d.1 v b = false)
    (separate : ∀ k ∈ d.2.2, classOf d k = classOf d a →
      supports d.1 w k = true ∨ supports d.1 v k = true) :
    run d = none := by
  have no : ready d = false := by
    apply Bool.eq_false_iff.mpr
    intro can
    have bestA := List.all_eq_true.mp (Bool.and_eq_true_iff.mp can).2 a (List.mem_dedup.mpr ha)
    cases read : best d (classOf d a) with
    | none => simp [read] at bestA
    | some k =>
      have written : (pool d).find? (wins d (classOf d a)) = some k := read
      have live := List.mem_dedup.mp (List.mem_of_find?_eq_some written)
      have chosen : wins d (classOf d a) k = true := List.find?_some written
      have label := beq_iff_eq.mp (Bool.and_eq_true_iff.mp chosen).1
      have chosenA : representative d a = k := by simp [representative,read]
      have chosenB : representative d b = k := by simp [representative,← same,read]
      have aOff := (replacement ha).2.2 w hw offW
      have bOff := (replacement hb).2.2 v hv offV
      rw [chosenA] at aOff
      rw [chosenB] at bOff
      exact (separate k live label).elim (fun t => Bool.false_ne_true (aOff.symm.trans t))
        (fun t => Bool.false_ne_true (bOff.symm.trans t))
  simp [run,no]

private def leftChoice : Choice := (1,(10,false))
private def rightChoice : Choice := (1,(10,true))
private def firstWitness : Lit := (0,false)
private def secondWitness : Lit := (1,false)

private def withSupports (rel : ChoicePair.Relation) : Data :=
  ((rel,([firstWitness,secondWitness],0)),([], [leftChoice,rightChoice]))

private def nested : Data := withSupports
  [((0,firstWitness),rightChoice),(rightChoice,(0,firstWitness))]

private def split : Data := withSupports
  [((0,firstWitness),rightChoice),(rightChoice,(0,firstWitness)),
   ((0,secondWitness),leftChoice),(leftChoice,(0,secondWitness))]

theorem nested_contracts : (collapse nested).2.2 = [leftChoice] := by decide +kernel

theorem nested_decides : run nested = some true := by decide +kernel

theorem split_retains_both :
    shape split (tagged split) = true ∧ (collapse split).2.2 = [leftChoice,rightChoice] ∧ run split = none := by
  decide +kernel

theorem split_no_global_model : ¬ (compile split).Satisfiable := by
  have cnf : compile split =
      [deniedPair leftChoice rightChoice,deniedPair rightChoice leftChoice,
        [(Barrier.Entry.key leftChoice,true)],[(Barrier.Entry.key rightChoice,true)]] := by decide +kernel
  rintro ⟨u,model⟩
  rw [cnf] at model
  cases hl : u (Barrier.Entry.key leftChoice) <;>
    cases hr : u (Barrier.Entry.key rightChoice) <;>
    simp [deniedPair,CNF.eval_cons,Clause.eval_cons,Literal.eval,hl,hr] at model

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Exterior

