import ResidualScopeFormulaHull
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
import CslibFrontier.Logics.Propositional.CNF.Restrict

/-! The XOR of three falsifying cubes can be checked without materializing any of them. -/
namespace CanonicalResidual.PinSummary.ClauseHull.Formula

open Cslib.Logic.PL Cslib.Complexity
open AffineUnionRecognition (Closed InCover xorThree)

abbrev Lit := Literal Nat
abbrev Triple := Clause Nat × Clause Nat × Clause Nat

def badBit (r : Clause Nat) (v : Nat) : Bool := !(r.contains (v,true))

private theorem badBit_lit {r : Clause Nat} (clean : taut r = false) {l : Lit}
    (used : l ∈ r) : badBit r l.1 = !l.2 := by
  obtain ⟨v,b⟩ := l
  cases b
  · have no : (v,true) ∉ r := by
      intro has
      have yes : taut r = true := List.any_eq_true.mpr
        ⟨(v,false),used,List.contains_iff_mem.mpr has⟩
      rw [clean] at yes
      contradiction
    simp [badBit,no]
  · simp [badBit,used]

theorem bad_by_names {r : Clause Nat} (clean : taut r = false) (a : Nat → Bool) :
    a ∈ bad r ↔ ∀ v, hasName r v = true → a v = badBit r v := by
  rw [bad_iff]
  constructor
  · intro no v seen
    obtain ⟨l,used,rfl⟩ := mem_names.mp (hasName_iff.mp seen)
    exact (no l used).trans (badBit_lit clean used).symm
  · intro no l used
    exact (no l.1 (hasName_iff.mpr (mem_names.mpr ⟨l,used,rfl⟩))).trans (badBit_lit clean used)

def tripleBit (t : Triple) (v : Nat) : Bool :=
  xorThree (badBit t.1) (badBit t.2.1) (badBit t.2.2) v

def commonPins (t : Triple) : Clause Nat :=
  (t.1.filter (fun l => hasName t.2.1 l.1 && hasName t.2.2 l.1)).map (fun l => (l.1,tripleBit t l.1))

def Fixes (a : Nat → Bool) (pins : Clause Nat) : Prop := ∀ l ∈ pins, a l.1 = l.2

theorem commonPins_exact (t : Triple) (a : Nat → Bool) :
    Fixes a (commonPins t) ↔
      ∀ v, hasName t.1 v = true → hasName t.2.1 v = true →
        hasName t.2.2 v = true → a v = tripleBit t v := by
  constructor
  · intro pins v h₁ h₂ h₃
    obtain ⟨l,used,rfl⟩ := mem_names.mp (hasName_iff.mp h₁)
    exact pins (l.1,tripleBit t l.1)
      (List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨used,by simp [h₂,h₃]⟩,rfl⟩)
  · intro known l used
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp used
    obtain ⟨seen,hits⟩ := List.mem_filter.mp inside
    have ⟨h₂,h₃⟩ := Bool.and_eq_true_iff.mp hits
    exact known p.1 (hasName_iff.mpr (mem_names.mpr ⟨p,seen,rfl⟩)) h₂ h₃

private theorem fillParity : ∀ p q r a b c d : Bool,
    (p = true → q = true → r = true → d = ((a ^^ b) ^^ c)) →
      (((if p then a else (d ^^ b) ^^ c) ^^
        (if p && !q then (d ^^ a) ^^ c else b)) ^^
        (if p && q && !r then (d ^^ a) ^^ b else c)) = d := by
  decide

theorem triple_projection (t : Triple) (d : Nat → Bool)
    (h₁ : taut t.1 = false) (h₂ : taut t.2.1 = false) (h₃ : taut t.2.2 = false) :
    (∃ a ∈ bad t.1, ∃ b ∈ bad t.2.1, ∃ c ∈ bad t.2.2, xorThree a b c = d) ↔
      Fixes d (commonPins t) := by
  rw [commonPins_exact]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,rfl⟩ v p q r
    simp only [xorThree,tripleBit,(bad_by_names h₁ a).mp ha v p,(bad_by_names h₂ b).mp hb v q,
      (bad_by_names h₃ c).mp hc v r]
  · intro values
    let a (v : Nat) := if hasName t.1 v then badBit t.1 v else (d v ^^ badBit t.2.1 v) ^^ badBit t.2.2 v
    let b (v : Nat) := if hasName t.1 v && !hasName t.2.1 v then
      (d v ^^ badBit t.1 v) ^^ badBit t.2.2 v else badBit t.2.1 v
    let c (v : Nat) := if hasName t.1 v && hasName t.2.1 v && !hasName t.2.2 v then
      (d v ^^ badBit t.1 v) ^^ badBit t.2.1 v else badBit t.2.2 v
    refine ⟨a,(bad_by_names h₁ a).mpr (fun v h => by simp [a,h]),b,
      (bad_by_names h₂ b).mpr (fun v h => by simp [b,h]),c,
      (bad_by_names h₃ c).mpr (fun v h => by simp [c,h]),?_⟩
    exact funext fun v => fillParity _ _ _ _ _ _ _ (values v)

theorem not_closed_iff_triple (f : CNF Nat) (clean : ∀ r ∈ f, taut r = false) :
    ¬ Closed f ↔ ∃ r ∈ f, ∃ s ∈ f, ∃ t ∈ f,
      ∃ d : Nat → Bool, f.eval d = true ∧ Fixes d (commonPins (r,s,t)) := by
  classical
  constructor
  · intro no
    unfold Closed at no
    push Not at no
    obtain ⟨a,b,c,ha,hb,hc,notIn⟩ := no
    obtain ⟨r,hr,hr'⟩ := (cover_row f a).mp ha
    obtain ⟨s,hs,hs'⟩ := (cover_row f b).mp hb
    obtain ⟨t,ht,ht'⟩ := (cover_row f c).mp hc
    exact ⟨r,hr,s,hs,t,ht,xorThree a b c,Bool.eq_true_of_not_eq_false notIn,
      (triple_projection (r,s,t) _ (clean r hr) (clean s hs) (clean t ht)).mp ⟨a,hr',b,hs',c,ht',rfl⟩⟩
  · rintro ⟨r,hr,s,hs,t,ht,d,yes,fixed⟩ closed
    obtain ⟨a,ha,b,hb,c,hc,eq⟩ :=
      (triple_projection (r,s,t) d (clean r hr) (clean s hs) (clean t ht)).mpr fixed
    have fail := closed a b c ((cover_row f a).mpr ⟨r,hr,ha⟩)
      ((cover_row f b).mpr ⟨s,hs,hb⟩) ((cover_row f c).mpr ⟨t,ht,hc⟩)
    rw [eq] at fail
    exact Bool.false_ne_true (fail.symm.trans yes)

def unitPins (pins : Clause Nat) : CNF Nat := pins.map (fun l => [l])

theorem eval_unitPins (pins : Clause Nat) (a : Nat → Bool) :
    (unitPins pins).eval a = true ↔ Fixes a pins := by
  rw [unitPins,CNF.eval_map_eq_true_iff]
  simp [Fixes]

theorem restrict_two {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) {v : Nat}
    (shared : common f v = true) (b : Bool) :
    ∀ r ∈ f.restrict v b, r.length ≤ 2 := by
  intro r used
  obtain ⟨s,present,avoid,rfl⟩ := CNF.mem_restrict.mp used
  obtain ⟨l,seen,name⟩ := mem_names.mp (common_iff.mp shared s present)
  have has : (v,!b) ∈ s := by
    obtain ⟨x,bit⟩ := l
    change x = v at name
    subst x
    cases b <;> cases bit <;> simp_all
  have short : (s.filter (· ≠ (v,!b))).length < s.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨(v,!b),has,by simp⟩
  exact Nat.le_of_lt_succ (short.trans_le (width s present))

abbrev Prepared := (CNF Nat × Nat) × (CNF Nat × CNF Nat)

def prepare (f : CNF Nat) (v : Nat) : Prepared :=
  ((f,v),(f.restrict v false,f.restrict v true))

def tryPrepared (p : Prepared) (t : Triple) : Bool :=
  let cofactor := if tripleBit t p.1.2 then p.2.2 else p.2.1
  TwoSAT.solve (cofactor ++ unitPins (commonPins t))

theorem tryPrepared_formula (f : CNF Nat) (v : Nat) (t : Triple) :
    tryPrepared (prepare f v) t =
      TwoSAT.solve (f.restrict v (tripleBit t v) ++ unitPins (commonPins t)) := by
  cases h : tripleBit t v <;> simp [tryPrepared,prepare,h]

theorem tryTriple_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) {v : Nat}
    (shared : common f v = true) {r s t : Clause Nat} (hr : r ∈ f) (hs : s ∈ f) (ht : t ∈ f) :
    tryPrepared (prepare f v) (r,s,t) = true ↔
      ∃ d : Nat → Bool, f.eval d = true ∧ Fixes d (commonPins (r,s,t)) := by
  have narrow : ∀ a ∈ f.restrict v (tripleBit (r,s,t) v) ++ unitPins (commonPins (r,s,t)), a.length ≤ 2 := by
    intro a seen
    rcases List.mem_append.mp seen with old | unit
    · exact restrict_two width shared _ _ old
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
      simp
  rw [tryPrepared_formula,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right narrow]
  change (∃ d : Nat → Bool, _ ) ↔ _
  have pinned (d : Nat → Bool) (fix : Fixes d (commonPins (r,s,t))) : d v = tripleBit (r,s,t) v := by
    have all := common_iff.mp shared
    exact (commonPins_exact _ _).mp fix v
      (hasName_iff.mpr (all r hr)) (hasName_iff.mpr (all s hs)) (hasName_iff.mpr (all t ht))
  exact exists_congr (fun d => by
    simp only [CNF.eval_append,Bool.and_eq_true,eval_unitPins]
    exact and_congr_left (fun fix => by rw [CNF.eval_restrict_of_eq (pinned d fix)]))

end CanonicalResidual.PinSummary.ClauseHull.Formula
