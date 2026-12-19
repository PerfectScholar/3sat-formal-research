import ResidualJointPivotImplication
import ResidualConsequenceClosureNative
import ResidualPhaseNarrowAffineNative
import BinaryCoreBarrier

namespace CanonicalResidual.ProjectionWidth.BinaryAffine

open Cslib.Logic.PL
open Unate (flip)
open ConsequenceClosure (signedNames shortWords)

abbrev Lit := Literal Nat

def binaryCore (f : CNF Nat) : CNF Nat := f.filter fun r => decide (r.length ≤ 2)

def boundary (f : CNF Nat) : List Lit := signedNames f.distinctVars

def summary (base : CNF Nat) (names : List Lit) : CNF Nat :=
  (shortWords names 2).filter fun r => JointPivot.implies (base,[r])

def blocked (table : CNF Nat) (pins : List Lit) : Bool :=
  table.any fun r => r.all fun l => pins.contains (flip l)

theorem binaryCore_width (f : CNF Nat) : ∀ r ∈ binaryCore f, r.length ≤ 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem flip_involutive (l : Lit) : flip (flip l) = l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem pins_miss (r : Clause Nat) (a : Nat → Bool) :
    BoundaryStates.Fits a (r.map flip) ↔ r.eval a = false := by
  rw [Unate.clause_failed]
  have opposite (l : Lit) : a (flip l).1 = (flip l).2 ↔ l.eval a = false := by
    obtain ⟨v,b⟩ := l
    cases b <;> cases h : a v <;> simp [Unate.flip,Literal.eval,h]
  constructor
  · exact fun fit l used => (opposite l).mp (fit _ (List.mem_map_of_mem used))
  · intro fail l used
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
    exact (opposite t).mpr (fail t ht)

theorem summary_blocks_iff {base : CNF Nat} (width : ∀ r ∈ base, r.length ≤ 2)
    {names pins : List Lit} (closed : ∀ l ∈ pins, flip l ∈ names) :
    blocked (summary base names) pins = true ↔
      ¬ ∃ a : Nat → Bool, base.eval a = true ∧ BoundaryStates.Fits a pins := by
  constructor
  · intro hit
    rintro ⟨a,live,fit⟩
    obtain ⟨r,present,cut⟩ := List.any_eq_true.mp hit
    have entails := (JointPivot.implies_spec base [r] width).mp (List.mem_filter.mp present).2 a live
    have good := (CNF.eval_eq_true_iff ..).mp entails r (by simp)
    have miss := (pins_miss r a).mp (fun l hl => by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
      exact fit _ (List.contains_iff_mem.mp (List.all_eq_true.mp cut k hk)))
    exact Bool.false_ne_true (miss.symm.trans good)
  · intro no
    apply Bool.eq_true_of_not_eq_false
    intro miss
    apply no
    apply BoundaryStates.extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority base width)
    intro check size included
    by_contra cannot
    let r : Clause Nat := check.map flip
    have listed : r ∈ shortWords names 2 := ConsequenceClosure.mem_shortWords.mpr
      ⟨by simpa only [r,List.length_map] using size,fun l hl => by
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
        exact closed k (included k hk)⟩
    have passes : JointPivot.implies (base,[r]) = true := (JointPivot.implies_spec base [r] width).mpr (by
      intro a yes
      apply (CNF.eval_eq_true_iff ..).mpr
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      cases value : r.eval a
      · have all := (pins_miss r a).mpr value
        have same : r.map flip = check := by
          simp [r,List.map_map,Function.comp_def,flip_involutive]
        rw [same] at all
        exact (cannot ⟨a,yes,all⟩).elim
      · rfl)
    have found : blocked (summary base names) pins = true := List.any_eq_true.mpr
      ⟨r,List.mem_filter.mpr ⟨listed,passes⟩,List.all_eq_true.mpr (fun l hl => by
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
        exact List.contains_iff_mem.mpr (by rw [flip_involutive]; exact included k hk))⟩
    rw [miss] at found
    exact Bool.false_ne_true found

def localTest (table : CNF Nat) (p r : Clause Nat) : Bool :=
  p.all fun l => blocked table (l :: r.map flip)

theorem localTest_exact {base : CNF Nat} (width : ∀ q ∈ base, q.length ≤ 2)
    {names : List Lit} {p r : Clause Nat} (old : ∀ l ∈ p, flip l ∈ names)
    (target : r ⊆ names) : localTest (summary base names) p r = true ↔
      ∀ a : Nat → Bool, base.eval a = true → p.eval a = true → r.eval a = true := by
  have character (l : Lit) (hl : l ∈ p) := summary_blocks_iff width
    (names := names) (pins := l :: r.map flip) (by
      intro k used
      rcases List.mem_cons.mp used with rfl | fromTarget
      · exact old _ hl
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp fromTarget
        rw [flip_involutive]
        exact target ht)
  rw [localTest,List.all_eq_true]
  refine ⟨?_,?_⟩
  · intro fits a live pTrue
    cases rTrue : r.eval a
    · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp pTrue
      have remainder := (pins_miss r a).mpr rTrue
      exact ((character l hl).mp (fits l hl) ⟨a,live,fun k hk =>
        (List.mem_cons.mp hk).elim (fun eq => eq.symm ▸ yes) (remainder k)⟩).elim
    · rfl
  · intro valid l hl
    apply (character l hl).mpr
    rintro ⟨a,live,fit⟩
    have pTrue := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,fit l List.mem_cons_self⟩
    have no := (pins_miss r a).mp (fun k hk => fit k (List.mem_cons_of_mem _ hk))
    exact Bool.false_ne_true (no.symm.trans (valid a live pTrue))

abbrev Context := CNF Nat × CNF Nat

def setup (f : CNF Nat) : Context := (f,summary (binaryCore f) (boundary f))

def candidates (f : CNF Nat) : CNF Nat := shortWords (boundary f) 3

def accepted (ctx : Context) (r : Clause Nat) : Bool :=
  ctx.1.any fun p => localTest ctx.2 p r

def facts (f : CNF Nat) : CNF Nat := (candidates f).filter (accepted (setup f))

theorem facts_exact {f : CNF Nat} {r : Clause Nat} : r ∈ facts f ↔
    r.length ≤ 3 ∧ r ⊆ boundary f ∧ ∃ p ∈ f, ∀ a : Nat → Bool,
      (binaryCore f).eval a = true → p.eval a = true → r.eval a = true := by
  have old (p : Clause Nat) (hp : p ∈ f) : ∀ l ∈ p, flip l ∈ boundary f := by
    intro l hl
    apply ConsequenceClosure.signedNames_mem.mpr
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨p,hp,l.2,hl⟩)
  simp only [facts,List.mem_filter,candidates,ConsequenceClosure.mem_shortWords,accepted,setup,List.any_eq_true]
  refine ⟨fun ⟨⟨wide,target⟩,p,hp,pass⟩ => ⟨wide,target,p,hp,?_⟩,?_⟩
  · exact (localTest_exact (binaryCore_width f) (old p hp) target).mp pass
  · rintro ⟨wide,target,p,hp,holds⟩
    exact ⟨⟨wide,target⟩,p,hp,(localTest_exact (binaryCore_width f) (old p hp) target).mpr holds⟩

def strengthen (f : CNF Nat) : CNF Nat := f ++ facts f

theorem strengthen_exact (f : CNF Nat) (a : Nat → Bool) :
    (strengthen f).eval a = true ↔ f.eval a = true := by
  rw [strengthen,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun ha => ⟨ha,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩⟩
  obtain ⟨_,_,p,hp,valid⟩ := facts_exact.mp hr
  have fromInput := (CNF.eval_eq_true_iff ..).mp ha
  exact valid a ((CNF.eval_eq_true_iff ..).mpr (fun q hq => fromInput q (List.mem_filter.mp hq).1)) (fromInput p hp)

def reject (f : CNF Nat) : Bool := AffineCertificate.reject (strengthen f)

theorem reject_sound {f : CNF Nat} (h : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  exact AffineCertificate.reject_sound h ⟨a,(strengthen_exact f a).mpr ha⟩

def refute (f : CNF Nat) : Option Bool :=
  if reject f then some true else NarrowAffine.refute f

theorem refute_exact {f : CNF Nat} {b : Bool} (h : refute f = some b) :
    b = true ↔ ¬ f.Satisfiable := by
  unfold refute at h
  split at h
  · rename_i yes
    cases Option.some.inj h
    exact ⟨fun _ => reject_sound yes,fun _ => rfl⟩
  · exact NarrowAffine.partial_exact h

end CanonicalResidual.ProjectionWidth.BinaryAffine

#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.summary_blocks_iff
#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.localTest_exact
#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.facts_exact
#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.refute_exact
