import ResidualPrivateXORProjection

/-! Repeated exact projection keeps old factors outside the next private scope. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineDenialFusion (Query)
open PrivateXORProjection (Triple Loads names hidden check factored Agrees)

abbrev State := Query × List Loads

def terms (l : Loads) : List (Clause Nat) := [l.1,l.2.1,l.2.2]

def Holds (s : State) (a : Assignment) : Prop :=
  AffineUnitPropagation.Holds s.1 a ∧ ∀ f ∈ s.2, PrivateXORProjection.factor f a = true

def Satisfiable (s : State) : Prop := ∃ a : Assignment, Holds s a

theorem factor_true (f : Loads) (a : Assignment) : PrivateXORProjection.factor f a = true ↔
    ∃ t ∈ terms f, ∀ l ∈ t, Literal.eval a l = true := by
  simp only [PrivateXORProjection.factor,Bool.or_eq_true,List.all_eq_true,terms,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ((left | mid) | right)
    · exact ⟨f.1,Or.inl rfl,left⟩
    · exact ⟨f.2.1,Or.inr (Or.inl rfl),mid⟩
    · exact ⟨f.2.2,Or.inr (Or.inr rfl),right⟩
  · rintro ⟨t,(rfl | rfl | rfl),on⟩
    · exact Or.inl (Or.inl on)
    · exact Or.inl (Or.inr on)
    · exact Or.inr on

def away (p : Triple × List Loads) : Bool := p.2.all fun f =>
  (terms f).all fun t => t.all fun l => !(names p.1).contains l.1

theorem away_exact {t : Triple} {fs : List Loads} : away (t,fs) = true ↔
    ∀ f ∈ fs, ∀ term ∈ terms f, ∀ l ∈ term, l.1 ∉ names t := by
  simp only [away,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨fun h f hf term ht l hl seen => h f hf term ht l hl (List.contains_iff_mem.mpr seen),
    fun h f hf term ht l hl seen => h f hf term ht l hl (List.contains_iff_mem.mp seen)⟩

theorem factors_agree {ts : Triple} {fs : List Loads} {a b : Assignment} (outside : away (ts,fs) = true)
    (agree : Agrees ts a b) : (∀ f ∈ fs, PrivateXORProjection.factor f a = true) ↔
      ∀ f ∈ fs, PrivateXORProjection.factor f b = true := by
  have fits := away_exact.mp outside
  have matching (f) (member : f ∈ fs) : PrivateXORProjection.factor f a = true ↔ PrivateXORProjection.factor f b = true := by
    rw [factor_true,factor_true]
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    have eq (l) (hl : l ∈ t) : l.eval a = l.eval b := by simp [Literal.eval,agree l.1 (fits f member t ht l hl)]
    exact ⟨fun all l hl => (eq l hl).symm.trans (all l hl),fun all l hl => (eq l hl).trans (all l hl)⟩
  exact ⟨fun h f hf => (matching f hf).mp (h f hf),fun h f hf => (matching f hf).mpr (h f hf)⟩

def enabled (s : State) : Bool := check s.1 && away (hidden s.1,s.2)

def project (s : State) : State := let p := factored s.1; ((p.1,p.2.1),p.2.2::s.2)

def step (s : State) : State := if enabled s then project s else s

theorem project_exact {s : State} (valid : enabled s = true) (a : Assignment) :
    Holds (project s) a ↔ ∃ b : Assignment, Agrees (hidden s.1) a b ∧ Holds s b := by
  obtain ⟨structural,scope⟩ := Bool.and_eq_true_iff.mp valid
  have certificate := PrivateXORProjection.factored_projection (q := s.1) structural a
  change ((factored s.1).1.Holds a ∧ (factored s.1).2.1.eval a = true) ∧
    (∀ f ∈ ((factored s.1).2.2::s.2), PrivateXORProjection.factor f a = true) ↔ _
  simp only [List.forall_mem_cons]
  constructor
  · rintro ⟨⟨board,plain⟩,this,others⟩
    obtain ⟨b,agree,hb⟩ := certificate.mp ⟨board,plain,this⟩
    exact ⟨b,agree,hb,(factors_agree scope agree).mp others⟩
  · rintro ⟨b,agree,hb,others⟩
    obtain ⟨board,plain,this⟩ := certificate.mpr ⟨b,agree,hb⟩
    exact ⟨⟨board,plain⟩,this,(factors_agree scope agree).mpr others⟩

theorem step_sat (s : State) : Satisfiable (step s) ↔ Satisfiable s := by
  by_cases ok : enabled s = true
  · rw [step,ite_eq_left ok]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,_,hb⟩ := (project_exact ok a).mp ha
      exact ⟨b,hb⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,(project_exact ok a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩
  · simp [step,ok]

theorem project_scope (s : State) : (project s).1.1.Sublist s.1.1 ∧ (project s).1.2.Sublist s.1.2 :=
  ⟨List.drop_sublist 1 _,List.filter_sublist⟩

theorem step_decreases {s : State} (h : step s ≠ s) : (step s).1.1.length < s.1.1.length := by
  have ok : enabled s = true := by
    by_contra no
    exact h (by simp [step,no])
  have checked : check s.1 = true := (Bool.and_eq_true_iff.mp ok).1
  have odd : (PrivateXORProjection.headRow s.1).rhs = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp checked).1).1).1).1
  have nonempty : s.1.1 ≠ [] := by
    intro empty
    simp [PrivateXORProjection.headRow,empty] at odd
  rw [step,ite_eq_left ok]
  change (s.1.1.drop 1).length < s.1.1.length
  have positive : 0 < s.1.1.length := List.length_pos_iff.mpr nonempty
  rw [List.length_drop]
  omega

def initial (q : Query) : State := (q,[])

def normalize (q : Query) : State := step^[q.1.length] (initial q)

theorem iterate_sat (s : State) (i : Nat) : Satisfiable (step^[i] s) ↔ Satisfiable s := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_sat,ih]

theorem normalize_sat (q : Query) : Satisfiable (normalize q) ↔ AffineClauseVolume.Satisfiable q := by
  simpa [normalize,initial,Satisfiable,Holds,AffineUnitPropagation.Holds,AffineClauseVolume.Satisfiable]
    using (iterate_sat (initial q) q.1.length)

theorem iterate_scope (q : Query) (i : Nat) :
    let s := step^[i] (initial q)
    s.1.1.Sublist q.1 ∧ s.1.2.Sublist q.2 ∧ s.2.length ≤ i ∧
      ∀ f ∈ s.2, ∃ r : Query, r.1.Sublist q.1 ∧ r.2.Sublist q.2 ∧ f = (factored r).2.2 := by
  induction i with
  | zero => exact ⟨List.Sublist.refl _,List.Sublist.refl _,le_rfl,by simp [initial]⟩
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    let s := step^[i] (initial q)
    obtain ⟨F,C,n,past⟩ : s.1.1.Sublist q.1 ∧ s.1.2.Sublist q.2 ∧ s.2.length ≤ i ∧
      ∀ f ∈ s.2, ∃ r : Query, r.1.Sublist q.1 ∧ r.2.Sublist q.2 ∧ f = (factored r).2.2 := ih
    by_cases ok : enabled s = true
    · change (step s).1.1.Sublist q.1 ∧ (step s).1.2.Sublist q.2 ∧ (step s).2.length ≤ i+1 ∧ _
      rw [step,ite_eq_left ok]
      exact ⟨(project_scope s).1.trans F,(project_scope s).2.trans C,Nat.succ_le_succ n,fun f hf =>
        (List.mem_cons.mp hf).elim (fun h => ⟨s.1,F,C,h⟩) (past f)⟩
    · change (step s).1.1.Sublist q.1 ∧ (step s).1.2.Sublist q.2 ∧ (step s).2.length ≤ i+1 ∧ _
      rw [step,ite_eq_right ok]
      exact ⟨F,C,n.trans (Nat.le_succ i),past⟩

private theorem fixed_after (s : State) (i : Nat) (cap : s.1.1.length ≤ i) : step (step^[i] s) = step^[i] s := by
  induction i generalizing s with
  | zero =>
    change step s = s
    by_contra changes
    have h := step_decreases changes
    omega
  | succ i ih =>
    by_cases isFixed : step s = s
    · rw [Function.iterate_fixed isFixed]
      exact isFixed
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have short := step_decreases isFixed; omega)

theorem normalize_fixed (q : Query) : step (normalize q) = normalize q := fixed_after _ _ le_rfl

end CanonicalResidual.PhaseJoin.SharedXORFactors

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.project_exact
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.iterate_scope
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.normalize_fixed
