import ResidualFourCubeRelativeFrame

/-! Recognize an exact ternary summary on the models of a binary frame. -/
namespace CanonicalResidual.FourCube.Relative

open Cslib.Logic.PL
open BoundaryStates (Fits)

set_option maxHeartbeats 900000
set_option maxRecDepth 10000

def thinFacts (q : Quad) : Term :=
  (signedAlphabet (names q)).filter fun l => !Ternary.admits q l.1 (!l.2)

theorem thin_facts_exact (q : Quad) (a : Nat → Bool) :
    Fits a (thinFacts q) ↔ ∀ v ∈ names q, Ternary.thin (mask q v (a v)) = true := by
  constructor
  · intro fits v live
    change Ternary.admits q v (a v) = true
    cases ok : Ternary.admits q v (a v)
    · have hit : (v,!a v) ∈ thinFacts q := List.mem_filter.mpr
        ⟨(signed_alphabet_exact _ _).mpr live,by simp [ok]⟩
      have bad := fits (v,!a v) hit
      change a v = !a v at bad
      cases h : a v <;> simp [h] at bad
    · rfl
  · intro allows l hl
    obtain ⟨listed,excluded⟩ := List.mem_filter.mp hl
    have seen := (signed_alphabet_exact _ _).mp listed
    by_contra h
    have unwanted : a l.1 = !l.2 := Bool.eq_not_of_ne h
    have yes := allows l.1 seen
    change Ternary.admits q l.1 (a l.1) = true at yes
    have impossible : Ternary.admits q l.1 (!l.2) = false := by
      simpa only [Bool.not_eq_true'] using excluded
    rw [unwanted,impossible] at yes
    contradiction

def allDenied (h : CNF Nat) (q : Quad) : Bool :=
  q.1.any fun l => q.2.1.any fun m => q.2.2.1.any fun n => q.2.2.2.any fun o =>
    satUnder h [flip l,flip m,flip n,flip o]

private theorem false_binding {t : Term} {a : Nat → Bool} (no : ¬ Fits a t) :
    ∃ l ∈ t, a (flip l).1 = (flip l).2 := by
  by_contra none
  apply no
  intro l hl
  by_contra wrong
  exact none ⟨l,hl,Bool.eq_not_of_ne wrong⟩

theorem all_denied_exact {h : CNF Nat} (width : ∀ r ∈ h,r.length ≤ 2) (q : Quad) :
    allDenied h q = true ↔ ∃ a : Nat → Bool, h.eval a = true ∧ ¬ Models q a := by
  simp only [allDenied,List.any_eq_true]
  constructor
  · rintro ⟨l,hl,m,hm,n,hn,o,ho,pass⟩
    obtain ⟨a,yes,pins⟩ := (sat_under_exact width _).mp pass
    refine ⟨a,yes,?_⟩
    rintro ⟨t,ht,fit⟩
    have nope (k : Lit) (hit : k ∈ t) (pin : flip k ∈ [flip l,flip m,flip n,flip o]) : False := by
      have value := fit k hit
      have fixed := pins (flip k) pin
      change a k.1 = !k.2 at fixed
      have wrong := value.symm.trans fixed
      cases h : k.2 <;> simp [h] at wrong
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact nope l hl (by simp)
    · exact nope m hm (by simp)
    · exact nope n hn (by simp)
    · exact nope o ho (by simp)
  · rintro ⟨a,model,none⟩
    have miss (t : Term) (ht : t ∈ terms q) : ¬ Fits a t := fun fit => none ⟨t,ht,fit⟩
    obtain ⟨l,hl,lf⟩ := false_binding (miss q.1 (by simp [terms]))
    obtain ⟨m,hm,mf⟩ := false_binding (miss q.2.1 (by simp [terms]))
    obtain ⟨n,hn,nf⟩ := false_binding (miss q.2.2.1 (by simp [terms]))
    obtain ⟨o,ho,ofl⟩ := false_binding (miss q.2.2.2 (by simp [terms]))
    refine ⟨l,hl,m,hm,n,hn,o,ho,(sat_under_exact width _).mpr ⟨a,model,?_⟩⟩
    intro binding listed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact lf
    · exact mf
    · exact nf
    · exact ofl

def thinTerm (q : Quad) (t : Term) : Term :=
  t.filter fun l => Ternary.admits q l.1 (!l.2)

def thinQuad (q : Quad) : Quad :=
  (thinTerm q q.1,thinTerm q q.2.1,thinTerm q q.2.2.1,thinTerm q q.2.2.2)

private theorem thin_term_exact {q : Quad} {a : Nat → Bool} {t : Term} (part : t ∈ terms q)
    (admitted : ∀ v ∈ names q, Ternary.thin (mask q v (a v)) = true) :
    Fits a (thinTerm q t) ↔ Fits a t := by
  constructor
  · intro good l used
    by_contra wrong
    have hit : Ternary.admits q l.1 (!l.2) = true := by
      have okay := admitted l.1 (name_mem part used)
      change Ternary.admits q l.1 (a l.1) = true at okay
      rwa [Bool.eq_not_of_ne (show a l.1 ≠ l.2 from wrong)] at okay
    exact wrong (good l (List.mem_filter.mpr ⟨used,hit⟩))
  · intro fit l hl
    exact fit l (List.mem_filter.mp hl).1

theorem thin_models {q : Quad} {a : Nat → Bool}
    (admitted : ∀ v ∈ names q, Ternary.thin (mask q v (a v)) = true) :
    Models (thinQuad q) a ↔ Models q a := by
  have termsEq : terms (thinQuad q) = (terms q).map (thinTerm q) := rfl
  simp only [Models,termsEq,List.mem_map]
  constructor
  · rintro ⟨_,⟨t,used,rfl⟩,fit⟩
    exact ⟨t,used,(thin_term_exact used admitted).mp fit⟩
  · rintro ⟨t,used,fit⟩
    exact ⟨_,⟨t,used,rfl⟩,(thin_term_exact used admitted).mpr fit⟩

def obstruction (p : Input) : Bool :=
  (terms p.2).all (fun t => !conflict t) &&
    allDenied (p.1 ++ units (thinFacts p.2)) (thinQuad p.2)

theorem obstruction_exact {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 2) :
    obstruction p = true ↔ (∀ t ∈ terms p.2, conflict t = false) ∧
      ∃ a : Nat → Bool, p.1.eval a = true ∧
        (∀ v ∈ names p.2, Ternary.thin (mask p.2 v (a v)) = true) ∧ ¬ Models p.2 a := by
  have widthThin : ∀ r ∈ p.1 ++ units (thinFacts p.2), r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with base | pins
    · exact width r base
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp pins
      simp
  rw [obstruction,Bool.and_eq_true,List.all_eq_true,all_denied_exact widthThin]
  simp only [Bool.not_eq_true',CNF.eval_append,Bool.and_eq_true,units_exact,thin_facts_exact,and_assoc]
  constructor
  · rintro ⟨live,a,model,thin,no⟩
    exact ⟨live,a,model,thin,fun fit => no ((thin_models thin).mpr fit)⟩
  · rintro ⟨live,a,model,thin,no⟩
    exact ⟨live,a,model,thin,fun fit => no ((thin_models thin).mp fit)⟩

theorem relative_no_ternary {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 2)
    (bad : obstruction (p.1,closed p) = true) (g : CNF Nat)
    (small : ∀ r ∈ g, r.length ≤ 3) (scope : g.vars ⊆ visible p) :
    ¬ ∀ a, p.1.eval a = true → (g.eval a = true ↔ Models p.2 a) := by
  intro representation
  obtain ⟨live,a,model,admitted,none⟩ := (obstruction_exact (p := (p.1,closed p)) width).mp bad
  have satisfies : g.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases off : r.eval a
    · have hits (t : Term) (ht : t ∈ terms (closed p)) : ∃ l ∈ r,l ∈ t := by
        have on := live t ht
        rw [closed_terms] at ht
        obtain ⟨orig,used,rfl⟩ := List.mem_map.mp ht
        have consistent : satUnder p.1 orig = true := by
          rw [close_conflict width] at on
          simpa using on
        have visibleIn (l : Lit) (hl : l ∈ r) : l.1 ∈ visible p := by
          rcases l with ⟨v,b⟩
          exact scope (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)
        apply relative_entails_hits width consistent visibleIn model off
        intro b hb fit
        exact (CNF.eval_eq_true_iff ..).mp ((representation b hb).mpr ⟨orig,used,fit⟩) r hr
      exact (Ternary.thin_short_misses admitted off (small r hr) hits).elim
    · rfl
  exact none ((closed_exact width a model).mpr ((representation a model).mp satisfies))

theorem relative_summary_exact {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 2)
    (good : obstruction (p.1,closed p) = false) (a : Nat → Bool) (model : p.1.eval a = true) :
    (Ternary.summary (closed p)).eval a = true ↔ Models p.2 a := by
  refine (Ternary.summary_exact_on a (fun no live thin => ?_)).trans (closed_exact width a model)
  have bad := (obstruction_exact (p := (p.1,closed p)) width).mpr ⟨live,a,model,thin,no⟩
  rw [good] at bad
  contradiction

def binary (h : CNF Nat) : Bool := h.all fun r => decide (r.length ≤ 2)

theorem binary_exact (h : CNF Nat) : binary h = true ↔ ∀ r ∈ h,r.length ≤ 2 := by
  simp [binary,List.all_eq_true]

def synth (p : Input) : Option (CNF Nat) :=
  if binary p.1 then
    if satUnder p.1 [] then
      let q := closed p
      if obstruction (p.1,q) then none else some (Ternary.summary q)
    else some []
  else none

theorem synth_exact {p : Input} {g : CNF Nat} (hit : synth p = some g) :
    (∀ r ∈ g,r.length ≤ 3) ∧ (g.vars ⊆ visible p) ∧
      ∀ a, p.1.eval a = true → (g.eval a = true ↔ Models p.2 a) := by
  cases bin : binary p.1
  · simp [synth,bin] at hit
  · have width := (binary_exact _).mp bin
    cases on : satUnder p.1 []
    · have eq : g = [] := by simpa [synth,bin,on,eq_comm] using hit
      subst g
      refine ⟨fun _ hr => (List.not_mem_nil hr).elim,
        fun _ hv => (List.not_mem_nil hv).elim,fun a model => ?_⟩
      have impossible := (sat_under_exact width []).mpr ⟨a,model,by simp [Fits]⟩
      rw [on] at impossible
      contradiction
    · cases bad : obstruction (p.1,closed p)
      · have eq : Ternary.summary (closed p) = g := by simpa [synth,bin,on,bad] using hit
        rw [← eq]
        exact ⟨Ternary.summary_width _,fun _ hv => closed_scope on (Ternary.summary_scope hv),
          relative_summary_exact width bad⟩
      · simp [synth,bin,on,bad] at hit

theorem decline_no_ternary {p : Input} (binaryOK : binary p.1 = true) (declined : synth p = none)
    (g : CNF Nat) (small : ∀ r ∈ g, r.length ≤ 3) (scope : g.vars ⊆ visible p) :
    ¬ ∀ a, p.1.eval a = true → (g.eval a = true ↔ Models p.2 a) := by
  cases on : satUnder p.1 []
  · simp [synth,binaryOK,on] at declined
  · cases bad : obstruction (p.1,closed p)
    · simp [synth,binaryOK,on,bad] at declined
    · exact relative_no_ternary ((binary_exact _).mp binaryOK) bad g small scope

end CanonicalResidual.FourCube.Relative
