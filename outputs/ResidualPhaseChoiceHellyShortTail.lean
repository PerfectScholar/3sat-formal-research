import ResidualPhaseChoiceHellyCritical

/-! Check which remaining pivot values can be blocked together after fixing
the three critical choices. With at most three survivors, three exterior
choices suffice to exhibit every failure. Repetitions include smaller sets. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail

open ChoicePair (Choice Domain State Model Unique options)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)
open WideRelativeCompletion.PairCompatibility

def narrow (d : Data) (t : Triple) (z : Witnesses) : Data :=
  ((d.1.1,(d.1.2.1.filter (fun w => fitsTriple d.1 w t),d.1.2.2)),(d.2.1,d.2.2.filter (keepTail d t z)))

def coherence (d : Data) (t : Triple) : Bool :=
  coherent d.2.1 t.1 t.2.1 && coherent d.2.1 t.1 t.2.2 && coherent d.2.1 t.2.1 t.2.2

def admits (d : Data) (t : Triple) : Bool :=
  !coherence d t || d.1.2.1.any (fun w => fitsTriple d.1 w t)

def short (d : Data) : Bool :=
  !d.1.2.1.isEmpty && d.2.2.all fun a => d.2.2.all fun b => d.2.2.all fun c => admits d (a,b,c)

def resolves (d : Data) (t : Triple) (z : Witnesses) : Bool :=
  let small := narrow d t z
  if small.1.2.1.length ≤ 3 then short small else Critical.covers d t z

def privatePool (d : Data) (t : Triple) : List Lit :=
  d.1.2.1.filter fun w => !supports d.1 w t.1 && supports d.1 w t.2.1 && supports d.1 w t.2.2

def checkTripleWith (solve : Data → Triple → Witnesses → Bool) (d : Data) (t : Triple) : Bool :=
  let first := privatePool d t
  let second := privatePool d (t.2.1,t.1,t.2.2)
  let third := privatePool d (t.2.2,t.1,t.2.1)
  !Anchored.linked d.2.1 t || first.all fun x => second.all fun y => third.all fun z => solve d t (x,y,z)

def checkTriple := checkTripleWith resolves

def checkActiveWith (solve : Data → Triple → Witnesses → Bool) (d : Data) : Bool :=
  d.2.2.all fun a => d.2.2.all fun b => d.2.2.all fun c => checkTripleWith solve d (a,b,c)

def checkActive := checkActiveWith resolves

def checkWith (solve : Data → Triple → Witnesses → Bool) (d : Data) : Bool := checkActiveWith solve (trim d)

def check := checkWith resolves

def refinedWith (solve : Data → Triple → Witnesses → Bool) (s : State) (r : Domain) : Bool :=
  let out := project s r
  checkWith solve ((s.2,r),(out.2,options out.1))

def refined := refinedWith resolves

def eligible (s : State) (r : Domain) : Bool := Local.eligible s r || refined s r
def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (project s)
def sweep (s : State) : State := advance^[s.1.length] s
def finish (s : State) : Option Bool := ChoicePair.decideResidual (sweep s)

def AllCoherent (d : Data) : Prop :=
  ∀ q : List Choice, (∀ a ∈ q, a ∈ d.2.2) → (∀ a ∈ q, ∀ b ∈ q, coherent d.2.1 a b = true) →
    Helly.Common d.1.2.1 (supports d.1) q

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

theorem all_coherent_of_short {d : Data} (width : d.1.2.1.length ≤ 3) (pass : short d = true) : AllCoherent d := by
  have bits := Bool.and_eq_true_iff.mp pass
  have nonempty : d.1.2.1 ≠ [] := fun h => by simp [h] at bits
  intro q live agree
  apply common_of_triples width nonempty
  intro a ha b hb c hc
  have shaped : coherence d (a,b,c) = true := by simp [coherence,agree a ha b hb,agree a ha c hc,agree b hb c hc]
  have hit := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp bits.2 a (live a ha)) b (live b hb)) c (live c hc)
  have good : d.1.2.1.any (fun w => fitsTriple d.1 w (a,b,c)) = true := by simpa [admits,shaped] using hit
  obtain ⟨w,hw,h⟩ := List.any_eq_true.mp good
  have first := Bool.and_eq_true_iff.mp h
  have two := Bool.and_eq_true_iff.mp first.1
  exact ⟨w,hw,two.1,two.2,first.2⟩

theorem short_of_all_coherent {d : Data} (pass : AllCoherent d) : short d = true := by
  obtain ⟨w,hw,_⟩ := pass [] (by simp) (by simp)
  have live : !d.1.2.1.isEmpty = true := by
    cases h : d.1.2.1 with
    | nil => simp [h] at hw
    | cons => rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨live,?_⟩
  simp only [List.all_eq_true]
  intro a ha b hb c hc
  by_cases compatible : coherence d (a,b,c) = true
  · have both := Bool.and_eq_true_iff.mp compatible
    have ab_ac := Bool.and_eq_true_iff.mp both.1
    have ab : coherent d.2.1 a b = true := ab_ac.1
    have ac : coherent d.2.1 a c = true := ab_ac.2
    have bc : coherent d.2.1 b c = true := both.2
    have ba := (Critical.coherent_symm d.2.1 b a).trans ab
    have ca := (Critical.coherent_symm d.2.1 c a).trans ac
    have cb := (Critical.coherent_symm d.2.1 c b).trans bc
    have self (x : Choice) : coherent d.2.1 x x = true := by simp [coherent]
    have sub (x : Choice) (hx : x ∈ [a,b,c]) : x ∈ d.2.2 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have agrees (x : Choice) (hx : x ∈ [a,b,c]) (y : Choice) (hy : y ∈ [a,b,c]) : coherent d.2.1 x y = true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | assumption | apply self
    obtain ⟨z,hz,good⟩ := pass [a,b,c] sub agrees
    have fits : fitsTriple d.1 z (a,b,c) = true := by simp [fitsTriple,good a (by simp),good b (by simp),good c (by simp)]
    have ok : d.1.2.1.any (fun w => fitsTriple d.1 w (a,b,c)) = true := List.any_eq_true.mpr ⟨z,hz,fits⟩
    simp [admits,compatible,ok]
  · simp [admits,Bool.eq_false_iff.mpr compatible]

theorem short_exact {d : Data} (width : d.1.2.1.length ≤ 3) : short d = true ↔ AllCoherent d :=
  ⟨all_coherent_of_short width,short_of_all_coherent⟩

theorem narrow_exact {d : Data} {t : Triple} {z : Witnesses} : AllCoherent (narrow d t z) ↔ TailLift d t z := by
  constructor
  · intro pass q scope pairs
    obtain ⟨w,seen,good⟩ := pass q (fun a ha => List.mem_filter.mpr (scope a ha)) pairs
    have found := List.mem_filter.mp seen
    exact ⟨w,found.1,found.2,good⟩
  · intro pass q scope pairs
    obtain ⟨w,seen,fit,good⟩ := pass q (fun a ha => List.mem_filter.mp (scope a ha)) pairs
    exact ⟨w,List.mem_filter.mpr ⟨seen,fit⟩,good⟩

theorem resolves_exact_when_small {d : Data} {t : Triple} {z : Witnesses}
    (width : (narrow d t z).1.2.1.length ≤ 3) : resolves d t z = true ↔ TailLift d t z := by
  rw [resolves,ite_eq_left width]
  exact (short_exact width).trans narrow_exact

theorem resolves_sound {d : Data} {t : Triple} {z : Witnesses} (pass : resolves d t z = true) : TailLift d t z := by
  by_cases width : (narrow d t z).1.2.1.length ≤ 3
  · exact (resolves_exact_when_small width).mp pass
  · exact tail_lift_of_covers (by simpa only [resolves,ite_eq_right width] using pass)

theorem resolves_of_covers {d : Data} {t : Triple} {z : Witnesses} (pass : Critical.covers d t z = true) :
    resolves d t z = true := by
  by_cases width : (narrow d t z).1.2.1.length ≤ 3
  · exact (resolves_exact_when_small width).mpr (tail_lift_of_covers pass)
  · simpa only [resolves,ite_eq_right width] using pass

theorem checks_tails_of_check_with {solve : Data → Triple → Witnesses → Bool}
    (sound : ∀ {d t z}, solve d t z = true → TailLift d t z)
    {d : Data} (passed : checkWith solve d = true) : ChecksTails d := by
  intro a ha b hb c hc triangle x hx y hy z hz privateSet
  have tested := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp passed a ha) b hb) c hc
  have newTriangle : Anchored.linked (trim d).2.1 (a,b,c) = true := triangle
  have all : (privatePool (trim d) (a,b,c)).all (fun x => (privatePool (trim d) (b,a,c)).all fun y =>
      (privatePool (trim d) (c,a,b)).all fun z => solve (trim d) (a,b,c) (x,y,z)) = true := by
    simpa only [checkTripleWith,newTriangle,Bool.not_true,Bool.false_or] using tested
  simp only [privateWitnesses,excludes,Bool.and_eq_true] at privateSet
  obtain ⟨⟨first,second⟩,third⟩ := privateSet
  have xLive : x ∈ privatePool (trim d) (a,b,c) :=
    List.mem_filter.mpr ⟨hx,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨first.1.1,second.1.2⟩,third.1.2⟩⟩
  have yLive : y ∈ privatePool (trim d) (b,a,c) :=
    List.mem_filter.mpr ⟨hy,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨second.1.1,first.1.2⟩,third.2⟩⟩
  have zLive : z ∈ privatePool (trim d) (c,a,b) :=
    List.mem_filter.mpr ⟨hz,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨third.1.1,first.2⟩,second.2⟩⟩
  exact sound (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all x xLive) y yLive) z zLive)

theorem checks_tails_of_check {d : Data} (passed : check d = true) : ChecksTails d :=
  checks_tails_of_check_with resolves_sound passed

theorem refined_with_project_exact {solve : Data → Triple → Witnesses → Bool}
    (sound : ∀ {d t z}, solve d t z = true → TailLift d t z)
    {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (nonempty : r.1 ≠ []) (pass : refinedWith solve s r = true) : Model (project s r) ↔ Model s :=
  project_exact_of_common unique used (critical_common_of_tails nonempty (checks_tails_of_check_with sound pass))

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

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail
