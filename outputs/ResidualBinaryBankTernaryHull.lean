import ResidualBinaryBankFactoring
import ResidualPhaseHornHull

/-! Recognize width-three projections of up to four binary banks by shared
binary implication tables and streamed denial queries. -/
namespace CanonicalResidual.BinaryBankHull.TernaryHull

open Cslib.Logic.PL
open PairProjectionSupport (lists mem_lists alphabet mem_alphabet)
open Factoring (Chart table consequences widthOK width_exact)
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

def chart (fs : Banks) : Chart := table (catalogue fs) fs

def supported (ch : Chart) (r : Clause Nat) : Bool :=
  let parts := lists 2 r
  ch.all fun entry => parts.any fun q => entry.2.contains q

theorem supported_exact {fs : Banks} (wide : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2)
    {r : Clause Nat} (scope : ∀ l ∈ r,l.1 ∈ names fs) :
    supported (chart fs) r = true ↔ ∀ a : Nat → Bool, Models fs a → r.eval a = true := by
  have row (f : CNF Nat) (used : f ∈ fs) (q : Clause Nat) :
      q ∈ consequences (catalogue fs) f ↔
        (q.length ≤ 2 ∧ ∀ l ∈ q,l.1 ∈ names fs) ∧ BinarySubclause.Entails f q := by
    rw [consequences,List.mem_filter,mem_catalogue,JointPivot.implies_spec _ _ (wide f used)]
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,BinarySubclause.Entails]
  have offer (f : CNF Nat) (used : f ∈ fs) :
      (lists 2 r).any (fun q => (consequences (catalogue fs) f).contains q) = true ↔
        BinarySubclause.Entails f r := by
    rw [BinarySubclause.entailment_has_binary_subclause (wide f used) r]
    simp only [List.any_eq_true,List.contains_iff_mem,mem_lists,row f used]
    exact ⟨fun ⟨q,⟨size,sub⟩,_,forces⟩ => ⟨q,size,sub,forces⟩,
      fun ⟨q,size,sub,forces⟩ => ⟨q,⟨size,sub⟩,⟨size,fun _ h => scope _ (sub h)⟩,forces⟩⟩
  simp only [supported,chart,table,List.all_map,List.all_eq_true,Function.comp_apply]
  constructor
  · rintro checked a ⟨f,used,model⟩
    exact (offer f used).mp (checked f used) a model
  · intro all f used
    exact (offer f used).mpr fun a af => all a ⟨f,used,af⟩

def emit (p : Clause Nat × Chart) : CNF Nat := (lists 3 p.1).filter (supported p.2)

def input (fs : Banks) : Clause Nat × Chart := (alphabet (names fs),chart fs)

def hull (fs : Banks) : CNF Nat := emit (input fs)

theorem mem_hull {fs : Banks} (wide : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) {r : Clause Nat} :
    r ∈ hull fs ↔ r.length ≤ 3 ∧ (∀ l ∈ r,l.1 ∈ names fs) ∧
      ∀ a : Nat → Bool, Models fs a → r.eval a = true := by
  have listed : r ∈ lists 3 (alphabet (names fs)) ↔ r.length ≤ 3 ∧ (∀ l ∈ r,l.1 ∈ names fs) := by
    rw [mem_lists]
    exact and_congr_right fun _ => ⟨fun h _ hl => mem_alphabet.mp (h hl),
      fun h _ hl => mem_alphabet.mpr (h _ hl)⟩
  simp only [hull,emit,input,List.mem_filter,listed]
  constructor
  · rintro ⟨⟨size,scope⟩,hit⟩
    exact ⟨size,scope,(supported_exact wide scope).mp hit⟩
  · rintro ⟨size,scope,hit⟩
    exact ⟨⟨size,scope⟩,(supported_exact wide scope).mpr hit⟩

theorem hull_forward {fs : Banks} (wide : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2)
    {a : Nat → Bool} (model : Models fs a) : (hull fs).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun _ hr => ((mem_hull wide).mp hr).2.2 a model

def Representable (fs : Banks) : Prop := ∃ g : CNF Nat,
  (∀ r ∈ g,r.length ≤ 3) ∧ g.vars ⊆ names fs ∧
  ∀ a : Nat → Bool,g.eval a = true ↔ Models fs a

theorem representable_iff {fs : Banks} (wide : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) :
    Representable fs ↔ ∀ a,(hull fs).eval a = true → Models fs a := by
  constructor
  · rintro ⟨g,small,scope,meaning⟩ a all
    apply (meaning a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    apply (CNF.eval_eq_true_iff ..).mp all
    exact (mem_hull wide).mpr ⟨small r used,fun l hl =>
      scope (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩),
      fun b model => (CNF.eval_eq_true_iff ..).mp ((meaning b).mpr model) r used⟩
  · intro back
    refine ⟨hull fs,fun r hr => ((mem_hull wide).mp hr).1,?_,fun a => ⟨back a,hull_forward wide⟩⟩
    intro v used
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
    exact ((mem_hull wide).mp hr).2.1 (v,b) hl

abbrev Context := Banks × (Chart × CNF Nat)
abbrev Query := Context × Clause Nat

def prepare (fs : Banks) (p : Clause Nat × Chart) : Context := (fs,p.2,emit p)

def shortCut (ch : Chart) (r : Clause Nat) : Bool :=
  (lists 3 r).any (supported ch)

def blocked (ch : Chart) (r : Clause Nat) : Bool := !Unate.consistent r || shortCut ch r

theorem blocked_append {ch : Chart} {r : Clause Nat} (cut : blocked ch r = true) (s : Clause Nat) :
    blocked ch (r ++ s) = true := by
  unfold blocked at cut ⊢
  rw [Bool.or_eq_true] at cut ⊢
  rcases cut with inconsistent | certified
  · left
    cases good : Unate.consistent (r ++ s)
    · rfl
    · have valid : Unate.consistent r = true := by
        apply (Unate.consistent_spec r).mpr
        intro l hl opposite
        exact (Unate.consistent_spec _).mp good l (List.mem_append_left _ hl)
          (List.mem_append_left _ opposite)
      simp [valid] at inconsistent
  · right
    obtain ⟨q,kept,checked⟩ := List.any_eq_true.mp certified
    obtain ⟨size,sub⟩ := (mem_lists _ _ _).mp kept
    exact List.any_eq_true.mpr ⟨q,(mem_lists _ _ _).mpr ⟨size,fun _ h => List.mem_append_left _ (sub h)⟩,checked⟩

def leaf (p : Query) : Option Bool :=
  if blocked p.1.2.1 p.2 then some false
  else HornHull.query p.1.2.2 p.2

private theorem denied_consistent {a : Nat → Bool} {r : Clause Nat} (no : r.eval a = false) :
    Unate.consistent r = true := by
  apply (Unate.consistent_spec r).mpr
  intro l hl both
  have opposite := Unate.clause_failed.mp no (Unate.flip l) both
  rw [Unate.eval_flip,Unate.clause_failed.mp no l hl] at opposite
  contradiction

theorem leaf_sound {fs : Banks} (wide : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) {r : Clause Nat}
    (scope : ∀ l ∈ r,l.1 ∈ names fs) {b : Bool}
    (got : leaf ((fs,chart fs,hull fs),r) = some b) :
    b = true ↔ ∃ a : Nat → Bool,(hull fs).eval a = true ∧ r.eval a = false := by
  unfold leaf at got
  split at got
  · next guard =>
    have bad : b = false := (Option.some.inj got).symm
    refine ⟨fun h => Bool.false_ne_true (bad.symm.trans h) |>.elim,?_⟩
    rintro ⟨a,good,no⟩
    rw [blocked,denied_consistent no,Bool.not_true,Bool.false_or] at guard
    obtain ⟨q,used,ok⟩ := List.any_eq_true.mp guard
    obtain ⟨size,sub⟩ := (mem_lists _ _ _).mp used
    have localScope (l : Literal Nat) (hl : l ∈ q) := scope l (sub hl)
    have kept := (mem_hull wide).mpr ⟨size,localScope,(supported_exact wide localScope).mp ok⟩
    have yes := (CNF.eval_eq_true_iff ..).mp good q kept
    have never : Clause.eval a q = false := Unate.clause_failed.mpr fun l hl => Unate.clause_failed.mp no l (sub hl)
    exact (Bool.false_ne_true (never.symm.trans yes)).elim
  · next no =>
    have valid : Unate.consistent r = true := by
      unfold blocked at no
      cases h : Unate.consistent r <;> simp_all
    exact HornHull.query_sound valid got

def merge (ans : List (Option Bool)) : Option Bool :=
  if ans.contains (some true) then some true else
    if ans.all (· == some false) then some false else none

theorem merge_true (ans : List (Option Bool)) : merge ans = some true ↔ some true ∈ ans := by
  by_cases h : some true ∈ ans
  · simp [merge,h]
  · simp only [merge,List.contains_iff_mem,h,ite_false,iff_false]
    split <;> decide

theorem merge_false (ans : List (Option Bool)) : merge ans = some false ↔ ∀ x ∈ ans,x = some false := by
  have clean : ans.all (· == some false) = true ↔ ∀ x ∈ ans,x = some false := by
    simp [List.all_eq_true]
  by_cases h : some true ∈ ans
  · have cannot : ¬ ∀ x ∈ ans,x = some false := fun all => by have eq := all _ h; simp at eq
    simp [merge,h,cannot]
  · simp only [merge,List.contains_iff_mem,h,ite_false,← clean]
    cases ans.all (· == some false) <;> simp

def descend (p : Query) (r : Clause Nat) : Query :=
  ((p.1.1.tail,p.1.2),p.2 ++ r)

def scan : Nat → Query → Option Bool
  | 0,p => leaf p
  | n+1,p =>
    if blocked p.1.2.1 p.2 then some false else
      merge ((p.1.1.headD [[]]).map fun r => scan n (descend p r))

private theorem mem_disjunction_succ {n : Nat} {fs : Banks} {r : Clause Nat} :
    r ∈ JointPhaseCover.disjunction (n+1) fs ↔
      ∃ l ∈ fs.headD [[]],∃ t ∈ JointPhaseCover.disjunction n fs.tail,l ++ t = r := by
  simp [JointPhaseCover.disjunction,CrossingProjection.resolve]

theorem scan_members (n : Nat) (p : Query) :
    (scan n p = some true ↔ ∃ r ∈ JointPhaseCover.disjunction n p.1.1,
      leaf (p.1,p.2 ++ r) = some true) ∧
    (scan n p = some false ↔ ∀ r ∈ JointPhaseCover.disjunction n p.1.1,
      leaf (p.1,p.2 ++ r) = some false) := by
  induction n generalizing p with
  | zero => simp [scan,JointPhaseCover.disjunction]
  | succ n ih =>
    rw [scan]
    split
    · rename_i done
      have all (r : Clause Nat) : leaf (p.1,p.2 ++ r) = some false := by
        unfold leaf
        exact ite_eq_left (blocked_append done r)
      constructor
      · constructor
        · intro bad
          cases bad
        · rintro ⟨r,_,bad⟩
          rw [all r] at bad
          cases bad
      · exact ⟨fun _ r _ => all r,fun _ => rfl⟩
    · rw [merge_true,merge_false]
      constructor
      · constructor
        · intro yes
          obtain ⟨l,hl,hit⟩ := List.mem_map.mp yes
          obtain ⟨t,ht,leafYes⟩ := (ih (descend p l)).1.mp hit
          exact ⟨l ++ t,mem_disjunction_succ.mpr ⟨l,hl,t,ht,rfl⟩,by
            simpa only [descend,List.append_assoc,leaf] using leafYes⟩
        · rintro ⟨r,hr,found⟩
          obtain ⟨l,hl,t,ht,rfl⟩ := mem_disjunction_succ.mp hr
          apply List.mem_map.mpr
          exact ⟨l,hl,(ih (descend p l)).1.mpr ⟨t,ht,by
            simpa only [descend,List.append_assoc,leaf] using found⟩⟩
      · constructor
        · intro all r hr
          obtain ⟨l,hl,t,ht,rfl⟩ := mem_disjunction_succ.mp hr
          have good := (ih (descend p l)).2.mp (all _ (List.mem_map_of_mem hl)) t ht
          simpa only [descend,List.append_assoc,leaf] using good
        · intro all k hk
          obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
          apply (ih (descend p l)).2.mpr
          intro t ht
          simpa only [descend,List.append_assoc,leaf] using
            (all _ (mem_disjunction_succ.mpr ⟨l,hl,t,ht,rfl⟩))

private theorem disjunction_source (n : Nat) {fs : Banks} {r : Clause Nat}
    (used : r ∈ JointPhaseCover.disjunction n fs) :
    ∀ l ∈ r, ∃ f ∈ fs,∃ q ∈ f,l ∈ q := by
  induction n generalizing fs r with
  | zero =>
    have eq : r = [] := List.mem_singleton.mp used
    subst r
    simp
  | succ n ih =>
    obtain ⟨h,hh,t,ht,rfl⟩ := mem_disjunction_succ.mp used
    intro l hl
    rcases List.mem_append.mp hl with left | right
    · cases fs with
      | nil =>
        have eq : h = [] := List.mem_singleton.mp hh
        subst h
        cases left
      | cons f fs =>
        exact ⟨f,List.mem_cons_self,h,hh,left⟩
    · obtain ⟨f,hf,q,hq,lq⟩ := ih ht l right
      exact ⟨f,List.mem_of_mem_tail hf,q,hq,lq⟩

private theorem disjunction_scope {fs : Banks} {r : Clause Nat}
    (used : r ∈ JointPhaseCover.disjunction 4 fs) : ∀ l ∈ r,l.1 ∈ names fs := by
  intro l hl
  obtain ⟨f,hf,q,hq,has⟩ := disjunction_source 4 used l hl
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,List.mem_flatten.mpr ⟨f,hf,hq⟩,l.2,has⟩)

theorem scan_sound {fs : Banks} (small : fs.length ≤ 4)
    (wide : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) {b : Bool}
    (found : scan 4 ((fs,chart fs,hull fs),[]) = some b) :
    b = true ↔ ¬ Representable fs := by
  have noRow (a : Nat → Bool) (r : Clause Nat) (hr : r ∈ JointPhaseCover.disjunction 4 fs)
      (no : r.eval a = false) : ¬ Models fs a := by
    intro yes
    have all := (JointPhaseCover.disjunction_eval 4 fs small a).mpr yes
    exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp all r hr))
  cases b with
  | true =>
    obtain ⟨r,hr,hit⟩ := (scan_members 4 ((fs,chart fs,hull fs),[])).1.mp found
    simp only [List.nil_append] at hit
    obtain ⟨a,good,no⟩ := (leaf_sound wide (disjunction_scope hr) hit).mp rfl
    exact ⟨fun _ rep => noRow a r hr no ((representable_iff wide).mp rep a good),fun _ => rfl⟩
  | false =>
    refine ⟨fun impossible => (Bool.false_ne_true impossible).elim,fun fails => ?_⟩
    apply False.elim
    apply fails
    apply (representable_iff wide).mpr
    intro a yes
    apply (JointPhaseCover.disjunction_eval 4 fs small a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    apply Bool.eq_true_of_not_eq_false
    intro no
    have hit := (scan_members 4 ((fs,chart fs,hull fs),[])).2.mp found r hr
    simp only [List.nil_append] at hit
    exact Bool.false_ne_true ((leaf_sound wide (disjunction_scope hr) hit).mpr ⟨a,yes,no⟩)

def valid (fs : Banks) : Bool :=
  decide (fs.length ≤ 4) && fs.all (widthOK 2)

theorem valid_exact (fs : Banks) :
    valid fs = true ↔ fs.length ≤ 4 ∧ ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,width_exact]

def check (fs : Banks) : Option Bool :=
  if valid fs then scan 4 (prepare fs (input fs),[]) else none

theorem check_sound {fs : Banks} {b : Bool} (got : check fs = some b) :
    b = true ↔ ¬ Representable fs := by
  unfold check at got
  split at got
  · rename_i ok
    have known := (valid_exact fs).mp ok
    exact scan_sound known.1 known.2 got
  · contradiction

def keep (ctx : Context) : Option (CNF Nat) :=
  if scan 4 (ctx,[]) == some false then some ctx.2.2 else none

def synth (fs : Banks) : Option (CNF Nat) :=
  if valid fs then keep (prepare fs (input fs)) else none

theorem synth_exact {fs : Banks} {g : CNF Nat} (hit : synth fs = some g) :
    (∀ r ∈ g,r.length ≤ 3) ∧ g.vars ⊆ names fs ∧
    ∀ a : Nat → Bool,g.eval a = true ↔ Models fs a := by
  classical
  unfold synth keep at hit
  split at hit
  · rename_i ok
    split at hit
    · rename_i yes
      have actual : g = hull fs := (Option.some.inj hit).symm
      subst g
      have known := (valid_exact fs).mp ok
      have decid := scan_sound known.1 known.2 (beq_iff_eq.mp yes)
      have rep : Representable fs := by by_contra no; exact Bool.false_ne_true (decid.mpr no)
      refine ⟨fun _ hr => ((mem_hull known.2).mp hr).1,?_,fun a =>
        ⟨(representable_iff known.2).mp rep a,hull_forward known.2⟩⟩
      intro v hv
      obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hv
      exact ((mem_hull known.2).mp hr).2.1 (v,b) used
    · contradiction
  · contradiction

theorem synth_of_checked {fs : Banks} (hit : check fs = some false) : synth fs = some (hull fs) := by
  unfold check at hit
  split at hit
  · rename_i ok
    unfold synth keep
    rw [ite_eq_left ok,ite_eq_left (beq_iff_eq.mpr hit)]
    rfl
  · contradiction

end CanonicalResidual.BinaryBankHull.TernaryHull
