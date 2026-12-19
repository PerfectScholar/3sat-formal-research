import ResidualColourPaletteBoundaryGateBackbone
import ResidualAutarkyProfileNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Cones

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open AutarkyWidth (Autarky)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

abbrev Bank := Backbone.Bank
abbrev Rows := GuardImplicationTable.Rows
abbrev Context := Rows × CNF Nat
abbrev Setup := Context × Clause Nat
abbrev Probe := Context × Literal Nat
abbrev Test := (Rows × Literal Nat) × Clause Nat
abbrev Paint := (Rows × Clause Nat) × Literal Nat

def board (f : CNF Nat) : CNF Nat := f.filter Backbone.short

def wide (f : CNF Nat) : CNF Nat := f.filter fun c => !Backbone.short c

def setup (f : CNF Nat) : Setup :=
  (((GuardImplicationTable.build (board f)).2,wide f),GuardImplicationTable.vertices f)

def reach (t : Rows) (p l : Literal Nat) : Bool := GuardImplicationTable.path t p l

def clash (q : Rows × Literal Nat) : Bool := reach q.1 q.2 (flip q.2)

def touch (q : Test) : Bool := q.2.any fun l =>
  reach q.1.1 q.1.2 l || reach q.1.1 q.1.2 (flip l)

def hit (q : Test) : Bool := q.2.any fun l => reach q.1.1 q.1.2 l

def falsified (q : Test) : Bool := q.2.all fun l =>
  reach q.1.1 q.1.2 (flip l) || clash (q.1.1,l)

def safe (q : Probe) : Bool := !(clash (q.1.1,q.2)) &&
  q.1.2.all fun c => !(touch ((q.1.1,q.2),c)) || hit ((q.1.1,q.2),c)

def blocked (q : Probe) : Bool := clash (q.1.1,q.2) ||
  q.1.2.any fun c => falsified ((q.1.1,q.2),c)

def accepted (s : Setup) : Clause Nat := s.2.filter fun p => safe (s.1,p)

def paint (q : Paint) : List Nat :=
  (q.1.2.filter fun l => reach q.1.1 q.2 l).map Prod.fst

def domains (s : Setup) : List Nat := (accepted s).flatMap fun p => paint ((s.1.1,s.2),p)

def denials (s : Setup) : CNF Nat := (s.2.filter fun p => blocked (s.1,p)).map fun p => [flip p]

def reduceWith (q : Bank × Setup) : Bank :=
  denials q.2 :: q.1.map (UniformAutarky.erase (domains q.2))

def reduce (b : Bank) : Bank := reduceWith (b,setup b.flatten)

def runBank (b : Bank) : Option Bool := (Backbone.runBank (reduce b)).orElse fun _ => Backbone.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

private theorem flip_negate (l : Literal Nat) : flip l = Std.Sat.Literal.negate l := rfl

private theorem flip_flip (l : Literal Nat) : flip (flip l) = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem flip_true_iff (a : Nat → Bool) (l : Literal Nat) :
    a (flip l).1 = (flip l).2 ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨v,s⟩
  change a v = !s ↔ a v ≠ s
  cases s <;> cases a v <;> decide

private abbrev table (f : CNF Nat) :=
  GuardImplicationTable.collect (GuardImplicationTable.graph (board f))

private theorem reach_exact (f : CNF Nat) (p l : Literal Nat) :
    reach (table f) p l = true ↔ GuardImplicationTable.Path (board f) p l :=
  GuardImplicationTable.path_exact (board f) p l

private theorem consistent {f : CNF Nat} {p l : Literal Nat}
    (ok : clash (table f,p) = false)
    (h : reach (table f) p l = true) (g : reach (table f) p (flip l) = true) : False := by
  have back := CNF.reach_negate ((reach_exact f p (flip l)).mp g)
  have route : GuardImplicationTable.Path (board f) l (flip p) := by
    simpa only [← flip_negate,flip_flip] using back
  exact Bool.false_ne_true (ok.symm.trans ((reach_exact f p (flip p)).mpr
    (((reach_exact f p l).mp h).trans route)))

private theorem paid_value {f : CNF Nat} {p l : Literal Nat} (ok : clash (table f,p) = false)
    (h : reach (table f) p l = true) : reach (table f) p (l.1,true) = l.2 := by
  rcases l with ⟨v,s⟩
  cases s
  · apply Bool.eq_false_iff.mpr
    exact fun both => consistent ok h both
  · exact h

private theorem on_domain {f : CNF Nat} {p l : Literal Nat}
    (present : l.1 ∈ f.vars) (h : reach (table f) p l = true) :
    l.1 ∈ (paint ((table f,GuardImplicationTable.vertices f),p)).toFinset := by
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr
    ⟨l,List.mem_filter.mpr ⟨(GuardImplicationTable.vertices_mem f l).mpr present,h⟩,rfl⟩

private theorem binary_partner {f : CNF Nat} {c : Clause Nat} {l : Literal Nat}
    (seen : c ∈ board f) (used : l ∈ c) :
    ∃ m ∈ c,(board f).Implies (flip l) m := by
  have small : c.length ≤ 2 := of_decide_eq_true (List.mem_filter.mp seen).2
  have pair : ∃ m ∈ c,∀ x ∈ c,x = l ∨ x = m := by
    rcases c with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩
    · simp at used
    · obtain rfl := List.mem_singleton.mp used
      exact ⟨l,by simp,by simp⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact ⟨v,by simp,by simp⟩
      · exact ⟨u,by simp,by simp [or_comm]⟩
    · simp at small
  obtain ⟨m,hm,all⟩ := pair
  exact ⟨m,hm,c,seen,by simpa only [← flip_negate,flip_flip] using used,hm,
    by simpa only [← flip_negate,flip_flip] using all⟩

theorem safe_autarky {f : CNF Nat} {p : Literal Nat} (allow : safe ((setup f).1,p) = true) :
    Autarky f (paint (((setup f).1.1,(setup f).2),p)).toFinset (fun v => reach (table f) p (v,true)) := by
  change (!clash (table f,p) && _) = true at allow
  obtain ⟨consistentSeed,wideRows⟩ := Bool.and_eq_true_iff.mp allow
  have ok : clash (table f,p) = false := by simpa using consistentSeed
  change (wide f).all (fun c => !touch ((table f,p),c) || hit ((table f,p),c)) = true at wideRows
  intro c hc touched
  obtain ⟨l,hl,marked⟩ := touched
  obtain ⟨s,hs,sgn⟩ := List.mem_map.mp (List.mem_toFinset.mp marked)
  have got : reach (table f) p l = true ∨ reach (table f) p (flip l) = true := by
    have live := (List.mem_filter.mp hs).2
    rcases s with ⟨v,a⟩
    rcases l with ⟨w,b⟩
    change v = w at sgn
    subst w
    cases a <;> cases b
    · exact Or.inl live
    · exact Or.inr live
    · exact Or.inr live
    · exact Or.inl live
  have pay (m : Literal Nat) (hm : m ∈ c) (yes : reach (table f) p m = true) :
      m.1 ∈ (paint (((setup f).1.1,(setup f).2),p)).toFinset ∧
        reach (table f) p (m.1,true) = m.2 :=
    ⟨on_domain (CNF.mem_vars.mpr ⟨c,hc,m.2,hm⟩) yes,paid_value ok yes⟩
  by_cases small : Backbone.short c = true
  · rcases got with same | opposite
    · exact ⟨l,hl,pay l hl same⟩
    · obtain ⟨m,hm,arc⟩ := binary_partner (List.mem_filter.mpr ⟨hc,small⟩) hl
      exact ⟨m,hm,pay m hm ((reach_exact f p m).mpr (((reach_exact ..).mp opposite).tail arc))⟩
  · have used : c ∈ wide f := List.mem_filter.mpr ⟨hc,by simp [Bool.eq_false_iff.mpr small]⟩
    have meets : touch ((table f,p),c) = true :=
      List.any_eq_true.mpr ⟨l,hl,Bool.or_eq_true_iff.mpr got⟩
    have paid := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp wideRows c used)).resolve_left
      (by simp [meets])
    obtain ⟨m,hm,on⟩ := List.any_eq_true.mp paid
    exact ⟨m,hm,pay m hm on⟩

private theorem denial_exact {f : CNF Nat} (live : (board f).Satisfiable) (p l : Literal Nat) :
    (clash (table f,p) || (reach (table f) p (flip l) || clash (table f,l))) = true ↔
      ∀ a,(board f).eval a = true → a p.1 = p.2 → a l.1 ≠ l.2 := by
  have thin : ∀ c ∈ board f,c.length ≤ 2 := fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2
  have good : GuardImplicationTable.conflict (board f) (table f) = false :=
    Bool.eq_false_iff.mpr fun h => (GuardImplicationTable.conflict_exact thin).mp h live
  have query := GuardImplicationTable.precedes_exact thin p (flip l)
  simpa only [GuardImplicationTable.precedes,GuardImplicationTable.build,good,Bool.false_or,
    ← flip_negate,flip_flip,clash,reach,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm,
    GuardAnchorOrder.Precedes,Literal.eval_eq_true_iff,flip_true_iff] using query

theorem blocked_exact {f : CNF Nat} (live : (board f).Satisfiable) (p : Literal Nat) :
    blocked ((setup f).1,p) = true ↔
      (∀ a,(board f).eval a = true → a p.1 ≠ p.2) ∨
      (∃ c ∈ wide f,∀ a,(board f).eval a = true → a p.1 = p.2 → c.eval a = false) := by
  have self : clash (table f,p) = true ↔ ∀ a,(board f).eval a = true → a p.1 ≠ p.2 := by
    rw [← show (clash (table f,p) || (reach (table f) p (flip p) || clash (table f,p))) =
        clash (table f,p) by simp [clash],denial_exact live]
    exact ⟨fun h a ha hp => h a ha hp hp,fun h a ha _ => h a ha⟩
  change (clash (table f,p) || (wide f).any (fun c => falsified ((table f,p),c))) = true ↔ _
  cases clashBit : clash (table f,p)
  · simp only [Bool.false_or,List.any_eq_true]
    have fails (l : Literal Nat) :
        (reach (table f) p (flip l) || clash (table f,l)) = true ↔
          ∀ a,(board f).eval a = true → a p.1 = p.2 → a l.1 ≠ l.2 := by
      simpa only [clashBit,Bool.false_or] using denial_exact live p l
    have rowCheck (c : Clause Nat) :
        falsified ((table f,p),c) = true ↔
          ∀ a,(board f).eval a = true → a p.1 = p.2 → c.eval a = false := by
      unfold falsified
      simp only [List.all_eq_true,fails]
      constructor
      · intro h a ha hp
        apply Bool.eq_false_iff.mpr
        rintro yes
        obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
        exact h l hl a ha hp on
      · intro h l hl a ha hp on
        have yes := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,on⟩
        rw [h a ha hp] at yes
        cases yes
    have compatibility : ¬ (∀ a,(board f).eval a = true → a p.1 ≠ p.2) :=
      fun h => Bool.false_ne_true (clashBit.symm.trans (self.mpr h))
    simp only [compatibility,false_or,rowCheck]
  · simp only [Bool.true_or]
    exact ⟨fun _ => Or.inl (self.mp clashBit),fun _ => True.intro⟩

theorem blocked_forces {f : CNF Nat} {p : Literal Nat} (reject : blocked ((setup f).1,p) = true)
    {a : Nat → Bool} (model : f.eval a = true) : a (flip p).1 = (flip p).2 := by
  have base : (board f).eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun c hc => (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1)
  apply (flip_true_iff _ _).mpr
  intro hp
  rcases (blocked_exact ⟨a,base⟩ p).mp reject with bad | ⟨c,hc,wideBad⟩
  · exact bad a base hp
  · have yes := (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1
    rw [wideBad a base hp] at yes
    cases yes

theorem denials_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (denials (setup f)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  exact (Clause.eval_eq_true_iff ..).mpr ⟨flip p,by simp,blocked_forces (List.mem_filter.mp hp).2 model⟩

private theorem erase_batch_sat (f : CNF Nat) (ps : Clause Nat)
    (allowed : ∀ p ∈ ps,safe ((setup f).1,p) = true) {g : CNF Nat} (sub : g ⊆ f) :
    (UniformAutarky.erase (ps.flatMap fun p => paint (((setup f).1.1,(setup f).2),p)) g).Satisfiable ↔
      g.Satisfiable := by
  induction ps generalizing g with
  | nil =>
    change (UniformAutarky.erase [] g).Satisfiable ↔ g.Satisfiable
    have same : UniformAutarky.erase [] g = g := by
      apply List.filter_eq_self.mpr
      intro r _
      simp only [Bool.not_eq_true',← Bool.not_eq_true,UniformAutarky.touches_iff,
        List.toFinset_nil,Finset.notMem_empty,and_false,exists_false,not_false_eq_true]
    rw [same]
  | cons p ps ih =>
    rw [List.flatMap_cons,AutarkyProfile.erase_append]
    exact (ih (fun t ht => allowed t (List.mem_cons_of_mem p ht))
      (fun _ hr => sub (UniformAutarky.mem_erase.mp hr).1)).trans
      (UniformAutarky.erase_prescribed_sat (value := fun v => reach (table f) p (v,true))
        (fun r hr => safe_autarky (allowed p List.mem_cons_self) r (sub hr)))

theorem domains_sat (f : CNF Nat) :
    (UniformAutarky.erase (domains (setup f)) f).Satisfiable ↔ f.Satisfiable :=
  erase_batch_sat f _ (fun _ hp => (List.mem_filter.mp hp).2) (fun _ r => r)

private theorem erase_flatten (ds : List Nat) (b : Bank) :
    (b.map (UniformAutarky.erase ds)).flatten = UniformAutarky.erase ds b.flatten := by
  induction b with
  | nil => rfl
  | cons f b ih =>
    simp only [List.map_cons,List.flatten_cons,ih]
    simp [UniformAutarky.erase,List.filter_append]

theorem reduce_formula (b : Bank) :
    (reduce b).flatten = denials (setup b.flatten) ++ UniformAutarky.erase (domains (setup b.flatten)) b.flatten := by
  unfold reduce reduceWith
  rw [List.flatten_cons,erase_flatten]

theorem reduce_row_budget (b : Bank) :
    (reduce b).flatten.length ≤ b.flatten.length + 2 * (CNF.numVars b.flatten) := by
  have units : (denials (setup b.flatten)).length ≤ (GuardImplicationTable.vertices b.flatten).length := by
    unfold denials
    rw [List.length_map]
    exact List.length_filter_le ..
  have retained := (UniformAutarky.erase_sublist (domains (setup b.flatten)) b.flatten).length_le
  rw [GuardImplicationTable.vertices_size] at units
  rw [reduce_formula,List.length_append]
  omega

theorem reduce_sat (b : Bank) : CNF.Satisfiable (reduce b).flatten ↔ CNF.Satisfiable b.flatten := by
  rw [reduce_formula]
  constructor
  · rintro ⟨a,model⟩
    rw [CNF.eval_append] at model
    exact (domains_sat b.flatten).mp ⟨a,(Bool.and_eq_true_iff.mp model).2⟩
  · rintro ⟨a,model⟩
    have stays : (UniformAutarky.erase (domains (setup b.flatten)) b.flatten).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun c hc => (CNF.eval_eq_true_iff ..).mp model c
        (UniformAutarky.mem_erase.mp hc).1)
    exact ⟨a,by simp [CNF.eval_append,denials_model model,stays]⟩

theorem run_bank_exact {b : Bank} {r : Bool} (found : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases first : Backbone.runBank (reduce b) with
  | none => exact Backbone.run_bank_exact (by simpa [runBank,first] using found)
  | some hit =>
    have answer : hit = r := by simpa [runBank,first] using found
    subst hit
    exact (Backbone.run_bank_exact first).trans (reduce_sat b)

theorem run_exact {q : Input} {r : Bool} (found : run q = some r) : r = true ↔ Feasible q := by
  obtain ⟨b,made,done⟩ := Option.bind_eq_some_iff.mp found
  exact (run_bank_exact done).trans (Leaves.compile_exact made)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Cones
