import ResidualPhaseBinarySubstitutionNative
import ResidualPureSweep

/-! Simultaneously substitute positive witnesses through a protected exterior. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.BinarySubstitution (Bridge)

abbrev Rule := Option (Literal Nat)
abbrev Table := List (Nat × Option Rule)

def positive (r : Clause Nat) : Bool := r.all Prod.snd

def pool (f : CNF Nat) : List Nat := CNF.distinctVars (f.filter positive)

def purePos (f : CNF Nat) (v : Nat) : Bool := f.all (fun r => !r.contains (v,false))

def suitable (p : List Nat) (f : CNF Nat) (v : Nat) (b : Bridge) : Bool :=
  (b.1 == (v,false)) && !(p.contains b.2.1) && BinarySubstitution.valid f b

def chooseRule (p : List Nat) (f : CNF Nat) (v : Nat) : Option Rule :=
  if purePos f v then some none else
    ((BinarySubstitution.candidates f).find? (suitable p f v)).map (fun b => some b.2)

def lookup (t : Table) (v : Nat) : Option Rule :=
  ((t.find? (fun p => p.1 == v)).map Prod.snd).getD none

def plans (f : CNF Nat) : Table :=
  let p := pool f
  p.map fun v => (v,chooseRule p f v)

def releases (t : Table) (l : Literal Nat) : Bool :=
  match lookup t l.1 with
  | none => false
  | some none => true
  | some (some _) => !l.2

def translate (t : Table) (l : Literal Nat) : Literal Nat :=
  match lookup t l.1 with
  | some (some q) => q
  | _ => l

def keep (t : Table) (r : Clause Nat) : Bool := !r.any (releases t)

def rewrite (t : Table) (f : CNF Nat) : CNF Nat :=
  (f.filter (keep t)).map (List.map (translate t))

def contract (f : CNF Nat) : CNF Nat := rewrite (plans f) f

def cleanup (f : CNF Nat) : CNF Nat := PureSweep.sweep (contract f)

def Valid (f : CNF Nat) (t : Table) : Prop :=
  ∀ v k, lookup t v = some k → match k with
  | none => ∀ r ∈ f, (v,false) ∉ r
  | some q => lookup t q.1 = none ∧ BinarySubstitution.valid f ((v,false),q) = true

theorem purePos_iff {f : CNF Nat} {v : Nat} : purePos f v = true ↔ ∀ r ∈ f, (v,false) ∉ r := by
  simp [purePos,← Bool.not_eq_true]

theorem suitable_iff {p : List Nat} {f : CNF Nat} {v : Nat} {b : Bridge} :
    suitable p f v b = true ↔ b.1 = (v,false) ∧ b.2.1 ∉ p ∧ BinarySubstitution.valid f b = true := by
  simp [suitable,Bool.and_eq_true,← Bool.not_eq_true,and_assoc]

theorem lookup_plans {f : CNF Nat} {v : Nat} :
    lookup (plans f) v = if v ∈ pool f then chooseRule (pool f) f v else none := by
  classical
  cases h : (pool f).find? (· == v) with
  | none =>
    have away : v ∉ pool f := fun inside => by
      have off := List.find?_eq_none.mp h v inside
      simp at off
    simp [plans,lookup,List.find?_map,h,away]
  | some x =>
    have seen : (x == v) = true := List.find?_some (p := fun n : Nat => n == v) h
    have same : x = v := beq_iff_eq.mp seen
    subst x
    have inside := List.mem_of_find?_eq_some h
    simp [plans,lookup,List.find?_map,h,inside]

theorem alias_found {f : CNF Nat} {v : Nat} {q : Literal Nat}
    (inPool : v ∈ pool f) (h : suitable (pool f) f v ((v,false),q) = true) :
    ∃ r : Literal Nat, lookup (plans f) v = some (some r) := by
  have valid := (suitable_iff.mp h).2.2
  have edge := (BinarySubstitution.valid_iff.mp valid).1.2
  have listed := BinarySubstitution.member_candidates edge
  have notPure : purePos f v ≠ true := by
    intro yes
    rcases BinarySubstitution.present_iff.mp edge with lr | rl
    · exact purePos_iff.mp yes _ lr (by simp)
    · exact purePos_iff.mp yes _ rl (by simp)
  rw [lookup_plans,ite_eq_left inPool,chooseRule,ite_eq_right notPure]
  cases found : (BinarySubstitution.candidates f).find? (suitable (pool f) f v) with
  | none => exact (List.find?_eq_none.mp found _ listed h).elim
  | some b => exact ⟨b.2,rfl⟩

theorem plans_valid (f : CNF Nat) : Valid f (plans f) := by
  intro v k h
  rw [lookup_plans] at h
  by_cases inPool : v ∈ pool f
  · rw [ite_eq_left inPool,chooseRule] at h
    by_cases pure : purePos f v = true
    · rw [ite_eq_left pure] at h
      obtain rfl := Option.some.inj h
      exact purePos_iff.mp pure
    · rw [ite_eq_right pure] at h
      cases found : (BinarySubstitution.candidates f).find? (suitable (pool f) f v) with
      | none => simp [found] at h
      | some b =>
        have rule : some b.2 = k := by simpa [found] using h
        obtain ⟨head,out,valid⟩ := suitable_iff.mp (List.find?_some found)
        rw [← rule]
        exact ⟨by simp [lookup_plans,out],by simpa [← head] using valid⟩
  · simp [inPool] at h

theorem keep_iff {t : Table} {r : Clause Nat} :
    keep t r = true ↔ ∀ l ∈ r, releases t l = false := by
  simp [keep,← Bool.not_eq_true,List.any_eq_true]

def restore (t : Table) (a : Nat → Bool) (v : Nat) : Bool :=
  match lookup t v with
  | none => a v
  | some none => true
  | some (some q) => q.eval a

private theorem kept_literal {t : Table} (a : Nat → Bool)
    {l : Literal Nat} (keepLit : releases t l = false) :
    (translate t l).eval a = l.eval (restore t a) := by
  obtain ⟨v,b⟩ := l
  cases selected : lookup t v with
  | none => simp [translate,restore,Literal.eval,selected]
  | some k =>
    cases k with
    | none => simp [releases,selected] at keepLit
    | some q =>
      cases b <;> simp [releases,selected] at keepLit ⊢
      simp [translate,restore,Literal.eval,selected]

private theorem dropped_true {f : CNF Nat} {t : Table} (valid : Valid f t) (a : Nat → Bool)
    {r : Clause Nat} (hr : r ∈ f) (drop : keep t r = false) : r.eval (restore t a) = true := by
  have present : ∃ l ∈ r, releases t l = true := by
    simpa [keep,List.any_eq_true] using drop
  obtain ⟨⟨v,b⟩,hl,hit⟩ := present
  cases selected : lookup t v with
  | none => simp [releases,selected] at hit
  | some rule =>
    cases rule with
    | none =>
      have yes : b = true := by
        cases b
        · exact (valid v none selected r hr hl).elim
        · rfl
      subst b
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),hl,by simp [restore,selected]⟩
    | some q =>
      have no : b = false := by simpa [releases,selected] using hit
      subst b
      obtain ⟨outside,check⟩ := valid v (some q) selected
      have necessity := (BinarySubstitution.valid_iff.mp check).2 r hr hl
      have fixed : restore t a q.1 = a q.1 := by simp [restore,outside]
      cases e : q.eval a with
      | false => exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),hl,by simp [restore,selected,e]⟩
      | true => exact (Clause.eval_eq_true_iff ..).mpr ⟨q,necessity,by
          simpa only [fixed] using beq_iff_eq.mp e⟩

theorem kept_evaluation {t : Table} (a : Nat → Bool)
    {r : Clause Nat} (hr : keep t r = true) : Clause.eval a (r.map (translate t)) = true ↔
      r.eval (restore t a) = true := by
  simp only [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨u,used,bit⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    have value := kept_literal a (keep_iff.mp hr l hl)
    exact ⟨l,hl,beq_iff_eq.mp (value.symm.trans (beq_iff_eq.mpr bit))⟩
  · rintro ⟨l,hl,bit⟩
    have value := kept_literal a (keep_iff.mp hr l hl)
    exact ⟨translate t l,List.mem_map_of_mem hl,beq_iff_eq.mp (value.trans (beq_iff_eq.mpr bit))⟩

theorem edge_enforces {f : CNF Nat} {a : Nat → Bool} {v : Nat} {q : Literal Nat}
    (edge : BinarySubstitution.present f ((v,false),q) = true)
    (model : f.eval a = true) (take : a v = true) : q.eval a = true := by
  rcases BinarySubstitution.present_iff.mp edge with one | two
  · simpa [Clause.eval_cons,Literal.eval,take] using (CNF.eval_eq_true_iff ..).mp model _ one
  · simpa [Clause.eval_cons,Literal.eval,take] using (CNF.eval_eq_true_iff ..).mp model _ two

theorem rewrite_projects {f : CNF Nat} {t : Table} (valid : Valid f t) (a : Nat → Bool) :
    (rewrite t f).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v, lookup t v = none → b v = a v) ∧ f.eval b = true := by
  constructor
  · intro model
    refine ⟨restore t a,fun v off => by simp [restore,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    cases h : keep t r
    · exact dropped_true valid a hr h
    · exact (kept_evaluation a h).mp ((CNF.eval_eq_true_iff ..).mp model _
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,h⟩)))
  · rintro ⟨b,agree,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q hq
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hr,hkeep⟩ := List.mem_filter.mp used
    apply (kept_evaluation a hkeep).mpr
    obtain ⟨⟨v,s⟩,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ hr)
    refine (Clause.eval_eq_true_iff ..).mpr ⟨(v,s),hl,?_⟩
    have release := keep_iff.mp hkeep (v,s) hl
    cases marked : lookup t v with
    | none => simpa [restore,marked,← agree v marked] using value
    | some rule =>
      cases rule with
      | none =>
        have allowed : (v,false) ∉ r := valid v none marked r hr
        cases s
        · exact (allowed hl).elim
        · simp [restore,marked]
      | some l =>
        obtain ⟨off,check⟩ := valid v (some l) marked
        cases s
        · simp [releases,marked] at release
        · have trueL := edge_enforces (BinarySubstitution.valid_iff.mp check).1.2 model value
          change (b l.1 == l.2) = true at trueL
          simpa [restore,marked,Literal.eval,← agree l.1 off] using trueL

theorem contract_sat (f : CNF Nat) : (contract f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,model⟩ := (rewrite_projects (plans_valid f) a).mp h
    exact ⟨b,model⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(rewrite_projects (plans_valid f) b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem contract_width {f : CNF Nat} {n : Nat} (width : ∀ r ∈ f, r.length ≤ n) :
    ∀ r ∈ contract f, r.length ≤ n := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simpa using width q (List.mem_filter.mp hq).1

theorem contract_rows (f : CNF Nat) : (contract f).length ≤ f.length := by
  change ((f.filter (keep (plans f))).map (List.map (translate (plans f)))).length ≤ f.length
  simpa using List.length_filter_le (p := keep (plans f)) f

theorem pool_iff {f : CNF Nat} {v : Nat} : v ∈ pool f ↔
    ∃ r ∈ f, positive r = true ∧ (v,true) ∈ r := by
  constructor
  · intro live
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
    obtain ⟨source,pos⟩ := List.mem_filter.mp hr
    have yes : b = true := List.all_eq_true.mp pos (v,b) hl
    exact ⟨r,source,pos,yes ▸ hl⟩
  · rintro ⟨r,hr,pos,lit⟩
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_filter.mpr ⟨hr,pos⟩,true,lit⟩)

theorem contract_lit_origin {f : CNF Nat} {r : Clause Nat} (hr : r ∈ contract f)
    {l : Literal Nat} (hl : l ∈ r) :
    (lookup (plans f) l.1 = none ∧ ∃ q ∈ f, l ∈ q) ∨
      ∃ v, lookup (plans f) v = some (some l) := by
  obtain ⟨q,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  have okay := keep_iff.mp (List.mem_filter.mp used).2 x hx
  cases h : lookup (plans f) x.1 with
  | none =>
    exact .inl ⟨by simp [translate,h],q,(List.mem_filter.mp used).1,by simpa [translate,h] using hx⟩
  | some rule =>
    cases rule with
    | none => simp [releases,h] at okay
    | some y => exact .inr ⟨x.1,by simp [translate,h]⟩

theorem contract_absent {f : CNF Nat} {v : Nat} {rule : Rule} (known : lookup (plans f) v = some rule) :
    v ∉ (contract f).vars := by
  intro active
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp active
  rcases contract_lit_origin hr hl with ⟨free,_⟩ | ⟨u,selected⟩
  · change lookup (plans f) v = none at free
    simp [known] at free
  · have free := ((plans_valid f) u _ selected).1
    change lookup (plans f) v = none at free
    simp [known] at free

theorem cleanup_sat (f : CNF Nat) : (cleanup f).Satisfiable ↔ f.Satisfiable :=
  (PureSweep.sweep_sat (contract f)).trans (contract_sat f)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch
