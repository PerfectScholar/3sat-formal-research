import ResidualPhaseChoiceHellyMaximalSupports

/-! Peel an exterior choice when all its compatible remaining choices have
a common pivot witness. An unsupported neighborhood certifies failure if it
is itself pairwise compatible. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.Neighborhood

open ChoicePair (Choice Domain State Model Unique Relation)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)
open WideRelativeCompletion.PairCompatibility

abbrev Stage := List Choice × Bool

def withPool (d : Data) (xs : List Choice) : Data := (d.1,(d.2.1,xs))

def neighbors (d : Data) (a : Choice) : List Choice := d.2.2.filter (coherent d.2.1 a)

def hasWitness (d : Data) (xs : List Choice) : Bool :=
  d.1.2.1.any fun w => xs.all (supports d.1 w)

def clique (rel : Relation) (xs : List Choice) : Bool := xs.all fun a => xs.all (coherent rel a)

def review (d : Data) (a : Choice) : Option Bool :=
  let ns := neighbors d a
  if hasWitness d ns then some true else if clique d.2.1 ns then some false else none

def select (d : Data) : Option (Choice × Option Bool) :=
  (d.2.2.map fun a => (a,review d a)).find? (fun e => e.2.isSome)

def erase (xs : List Choice) (a : Choice) : List Choice := xs.filter (· != a)

def applyReview (xs : List Choice) (item : Choice × Option Bool) : Stage :=
  match item.2 with
  | some true => (erase xs item.1,false)
  | some false => (xs,true)
  | none => (xs,false)

def step (d : Data) (s : Stage) : Stage :=
  if s.2 then s else (select (withPool d s.1)).elim s (applyReview s.1)

def sweepPool (d : Data) : Stage := (step d)^[d.2.2.length + 1] (d.2.2,false)

def inspect (d : Data) : Option Bool :=
  if d.1.2.1.isEmpty then some false else
    let s := sweepPool d
    if s.2 then some false else if s.1.isEmpty then some true else none

def resolves (d : Data) (t : Triple) (z : Witnesses) : Bool :=
  let compact := MaximalSupports.compress (narrow d t z)
  if compact.1.2.1.length ≤ 3 then short compact else inspect compact == some true

def refined := refinedWith resolves
def eligible (s : State) (r : Domain) : Bool := Local.eligible s r || refined s r
def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (project s)
def sweep (s : State) : State := advance^[s.1.length] s
def finish (s : State) : Option Bool := ChoicePair.decideResidual (sweep s)

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem has_witness_exact (d : Data) (xs : List Choice) :
    hasWitness d xs = true ↔ Helly.Common d.1.2.1 (supports d.1) xs := by
  simp only [hasWitness,Helly.Common,List.any_eq_true,List.all_eq_true]

theorem clique_exact (rel : Relation) (xs : List Choice) :
    clique rel xs = true ↔ ∀ a ∈ xs, ∀ b ∈ xs, coherent rel a b = true := by
  simp only [clique,List.all_eq_true]

theorem erase_exact {d : Data} {a : Choice} (ready : review d a = some true) :
    AllCoherent (withPool d (erase d.2.2 a)) ↔ AllCoherent d := by
  have support : hasWitness d (neighbors d a) = true := by
    unfold review at ready
    by_contra no
    simp only [ite_eq_right no] at ready
    split at ready <;> contradiction
  constructor
  · intro passed q live compatible
    by_cases seen : a ∈ q
    · obtain ⟨w,hw,good⟩ := (has_witness_exact ..).mp support
      exact ⟨w,hw,fun b hb => good b (List.mem_filter.mpr ⟨live b hb,compatible a seen b hb⟩)⟩
    · exact passed q (fun b hb => List.mem_filter.mpr ⟨live b hb,bne_iff_ne.mpr (fun e => seen (e ▸ hb))⟩) compatible
  · intro passed q live compatible
    exact passed q (fun b hb => (List.mem_filter.mp (live b hb)).1) compatible

theorem review_rejects {d : Data} {a : Choice} (hit : review d a = some false) : ¬ AllCoherent d := by
  have no : hasWitness d (neighbors d a) ≠ true := by
    intro yes
    simp [review,yes] at hit
  have pair : clique d.2.1 (neighbors d a) = true := by
    unfold review at hit
    rw [ite_eq_right no] at hit
    split at hit
    · assumption
    · contradiction
  intro passes
  exact no ((has_witness_exact ..).mpr (passes (neighbors d a) (fun b hb => (List.mem_filter.mp hb).1)
    ((clique_exact ..).mp pair)))

private theorem select_spec {d : Data} {a : Choice} {r : Option Bool} (hit : select d = some (a,r)) :
    a ∈ d.2.2 ∧ review d a = r ∧ r.isSome = true := by
  have seen := List.mem_of_find?_eq_some hit
  obtain ⟨b,hb,equal⟩ := List.mem_map.mp seen
  have same : b = a := congrArg Prod.fst equal
  subst b
  have usable : r.isSome = true := List.find?_some (p := fun e : Choice × Option Bool => e.2.isSome) hit
  exact ⟨hb,congrArg Prod.snd equal,usable⟩

theorem step_sublist (d : Data) (s : Stage) : (step d s).1.Sublist s.1 := by
  by_cases stopped : s.2 = true
  · simp [step,stopped,List.Sublist.refl]
  cases read : select (withPool d s.1) with
  | none => simp [step,stopped,read,List.Sublist.refl]
  | some item =>
    obtain ⟨a,r⟩ := item
    rcases r with _ | (_ | _) <;> simp [step,stopped,read,applyReview,List.Sublist.refl,erase,List.filter_sublist]

theorem step_exact (d : Data) (s : Stage) :
    (AllCoherent (withPool d (step d s).1) ↔ AllCoherent (withPool d s.1)) ∧
      ((step d s).2 = true → s.2 = true ∨ ¬ AllCoherent (withPool d s.1)) := by
  by_cases stopped : s.2 = true
  · simp [step,stopped]
  cases read : select (withPool d s.1) with
  | none => simp [step,stopped,read]
  | some item =>
    obtain ⟨a,r⟩ := item
    have seen := select_spec read
    rcases r with _ | (_ | _)
    · simp at seen
    · rw [step,ite_eq_right stopped,read]
      exact ⟨Iff.rfl,fun _ => Or.inr (review_rejects seen.2.1)⟩
    · have keep := erase_exact seen.2.1
      rw [step,ite_eq_right stopped,read]
      exact ⟨keep,fun h => by contradiction⟩

theorem sweep_properties (d : Data) :
    (sweepPool d).1.Sublist d.2.2 ∧
      (AllCoherent (withPool d (sweepPool d).1) ↔ AllCoherent d) ∧
      ((sweepPool d).2 = true → ¬ AllCoherent d) := by
  have run (n : Nat) :
      let s := (step d)^[n] (d.2.2,false)
      s.1.Sublist d.2.2 ∧ (AllCoherent (withPool d s.1) ↔ AllCoherent d) ∧ (s.2 = true → ¬ AllCoherent d) := by
    induction n with
    | zero => exact ⟨List.Sublist.refl _,Iff.rfl,fun h => by contradiction⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let prev := (step d)^[n] (d.2.2,false)
      have next := step_exact d prev
      refine ⟨(step_sublist d prev).trans ih.1,next.1.trans ih.2.1,fun stopped => ?_⟩
      rcases next.2 stopped with old | failed
      · exact ih.2.2 old
      · exact failed ∘ ih.2.1.mpr
  exact run _

theorem inspect_exact {d : Data} {b : Bool} (hit : inspect d = some b) : b = true ↔ AllCoherent d := by
  unfold inspect at hit
  split at hit
  · rename_i empty
    have no : ¬ AllCoherent d := by
      intro all
      obtain ⟨w,hw,_⟩ := all [] (by simp) (by simp)
      rw [List.isEmpty_iff.mp empty] at hw
      exact List.not_mem_nil hw
    have equal : false = b := Option.some.inj hit
    simp [← equal,no]
  · rename_i nonempty
    have evidence := sweep_properties d
    change (if (sweepPool d).2 then some false else if (sweepPool d).1.isEmpty then some true else none) = some b at hit
    split at hit
    · rename_i stopped
      have equal : false = b := Option.some.inj hit
      simp [← equal,evidence.2.2 stopped]
    · split at hit
      · rename_i done
        have equal : true = b := Option.some.inj hit
        have all : AllCoherent (withPool d (sweepPool d).1) := by
          obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil d.1.2.1 (fun h => nonempty (List.isEmpty_iff.mpr h))
          intro q hs _
          exact ⟨w,hw,fun a ha => False.elim (by simpa [withPool,List.isEmpty_iff.mp done] using hs a ha)⟩
        simpa [← equal] using evidence.2.1.mp all
      · contradiction

def rank (s : Stage) : Nat := if s.2 then 0 else s.1.length + 1

theorem step_decreases {d : Data} {s : Stage} (changed : step d s ≠ s) : rank (step d s) < rank s := by
  have notStopped : s.2 ≠ true := fun h => changed (by simp [step,h])
  cases read : select (withPool d s.1) with
  | none => exact False.elim (changed (by simp [step,notStopped,read]))
  | some item =>
    obtain ⟨a,r⟩ := item
    have seen := select_spec read
    rcases r with _ | (_ | _)
    · simp at seen
    · simp [step,notStopped,read,applyReview,rank]
    · have less : (erase s.1 a).length < s.1.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨a,seen.1,by simp⟩
      simpa [step,notStopped,read,applyReview,rank] using less

theorem sweep_fixed (d : Data) : step d (sweepPool d) = sweepPool d := by
  have stop (fuel : Nat) (s : Stage) (enough : rank s ≤ fuel) : step d ((step d)^[fuel] s) = (step d)^[fuel] s := by
    induction fuel generalizing s with
    | zero =>
      change step d s = s
      by_contra changed
      have smaller := step_decreases changed
      omega
    | succ fuel ih =>
      by_cases stable : step d s = s
      · rw [Function.iterate_fixed stable,stable]
      · rw [Function.iterate_succ_apply]
        have less := step_decreases stable
        exact ih _ (by omega)
  exact stop _ _ le_rfl

def HasSimplicialSubsets (d : Data) : Prop :=
  ∀ xs : List Choice, xs.Sublist d.2.2 → xs ≠ [] →
    ∃ a ∈ xs, clique d.2.1 (neighbors (withPool d xs) a) = true

theorem inspect_total_of_simplicial_subsets {d : Data} (shape : HasSimplicialSubsets d) : inspect d ≠ none := by
  intro unknown
  have menu : d.1.2.1.isEmpty ≠ true := fun empty => by simp [inspect,empty] at unknown
  let s := sweepPool d
  have notStopped : s.2 ≠ true := fun stopped => by simp [inspect,menu,show (sweepPool d).2 = true from stopped] at unknown
  have nonempty : s.1 ≠ [] := fun nil => by
    simp [inspect,menu,show (sweepPool d).2 ≠ true from notStopped,show (sweepPool d).1 = [] from nil] at unknown
  obtain ⟨a,ha,hclique⟩ := shape s.1 (sweep_properties d).1 nonempty
  have qualifies : (review (withPool d s.1) a).isSome = true := by
    have hc : clique (withPool d s.1).2.1 (neighbors (withPool d s.1) a) = true := hclique
    simp only [review,hc,ite_true]
    split <;> rfl
  cases selected : select (withPool d s.1) with
  | none =>
    have noneFound := List.find?_eq_none.mp selected (a,review (withPool d s.1) a) (List.mem_map_of_mem ha)
    exact noneFound qualifies
  | some item =>
    obtain ⟨x,r⟩ := item
    have spec := select_spec selected
    have fixed : step d s = s := sweep_fixed d
    rcases r with _ | (_ | _)
    · simp at spec
    · have stop : (s.1,true) = s := by simpa [step,notStopped,selected,applyReview] using fixed
      exact notStopped (congrArg Prod.snd stop).symm
    · have eq : (erase s.1 x).length = s.1.length := by
        simpa [step,notStopped,selected,applyReview] using congrArg (fun t : Stage => t.1.length) fixed
      have split : (erase s.1 x).length < s.1.length := List.length_filter_lt_length_iff_exists.mpr ⟨x,spec.1,by simp⟩
      exact (Nat.ne_of_lt split) eq

theorem resolves_sound {d : Data} {t : Triple} {z : Witnesses} (pass : resolves d t z = true) : TailLift d t z := by
  let compact := MaximalSupports.compress (narrow d t z)
  change (if compact.1.2.1.length ≤ 3 then short compact else inspect compact == some true) = true at pass
  apply narrow_exact.mp
  apply (MaximalSupports.compress_all_coherent (narrow d t z)).mp
  change AllCoherent compact
  by_cases width : compact.1.2.1.length ≤ 3
  · exact all_coherent_of_short width (by simpa only [ite_eq_left width] using pass)
  · have result : inspect compact = some true := beq_iff_eq.mp (by simpa only [ite_eq_right width] using pass)
    exact (inspect_exact result).mp rfl

theorem resolves_of_maximal {d : Data} {t : Triple} {z : Witnesses} (old : MaximalSupports.resolves d t z = true) :
    resolves d t z = true := by
  have parts := Bool.and_eq_true_iff.mp old
  simpa only [resolves,ite_eq_left (of_decide_eq_true parts.1)] using parts.2

theorem refined_project_exact {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (nonempty : r.1 ≠ []) (pass : refined s r = true) : Model (project s r) ↔ Model s :=
  refined_with_project_exact resolves_sound unique used nonempty pass

theorem advance_exact {s : State} (unique : Unique s) : Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simpa [advance,empty] using unique
  cases selected : pick s with
  | none => simpa [advance,empty,selected] using unique
  | some r =>
    have seen := List.mem_of_find?_eq_some selected
    have nonempty : r.1 ≠ [] := fun eq => empty (List.any_eq_true.mpr ⟨r,seen,by simp [eq]⟩)
    rw [advance,ite_eq_right empty,selected]
    refine ⟨project_unique unique,?_⟩
    rcases Bool.or_eq_true_iff.mp (List.find?_some selected : eligible s r = true) with old | added
    · exact project_exact unique seen nonempty ((Local.eligible_eq s r) ▸ old)
    · exact refined_project_exact unique seen nonempty added

theorem sweep_exact {s : State} (unique : Unique s) : Unique (sweep s) ∧ (Model (sweep s) ↔ Model s) := by
  have invariant (n : Nat) : Unique (advance^[n] s) ∧ (Model (advance^[n] s) ↔ Model s) := by
    induction n with
    | zero => exact ⟨unique,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact invariant _

theorem finish_exact {s : State} (unique : Unique s) {b : Bool} (out : finish s = some b) :
    b = true ↔ ¬ Model s :=
  (ChoicePair.residual_exact out).trans (not_congr (sweep_exact unique).2)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.Neighborhood
