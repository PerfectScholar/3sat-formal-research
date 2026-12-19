import ModThreeMixedPairFeedback

/-! In a mutually exclusive scope, each positive sum is a choice of one
label. A group of demands shares that choice via an intersection. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveChoice

open Cslib.Logic.PL Cslib.Complexity
open PairMasks (bit seed)
open CoordinateMasks (active coordinates value_active)
open Signatures (Trace trace prepare prepare_exact)
open PinSummary.ExteriorScope
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)
open PairHull.FeedbackPairs (context)
open Relative.Feedback (State setup)

set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

abbrev Scope := List Nat
abbrev Demands := List Scope

def Exclusive (xs : Scope) (a : Nat → Bool) : Prop :=
  ∀ i ∈ xs,∀ j ∈ xs,a i = true → a j = true → i = j

def Hits (xs : Scope) (a : Nat → Bool) : Prop := ∃ i ∈ xs,a i = true

def check (o : Oracle) (xs : Scope) : Bool :=
  xs.all fun i => xs.all fun j => (i == j) || clauseCheck o [(i,false),(j,false)]

theorem check_exact {g : CNF Nat} (thin : ∀ c ∈ g,c.length ≤ 2) (xs : Scope) :
    check (GuardImplicationTable.build g) xs = true ↔ ∀ a : Nat → Bool,g.eval a = true → Exclusive xs a := by
  simp only [check,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro facts a ha i hi j hj yi yj
    rcases facts i hi j hj with equal | proved
    · exact equal
    · have yes := (clauseCheck_exact thin [(i,false),(j,false)] (by simp)).mp proved a ha
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,yi,yj] at yes
  · intro facts i hi j hj
    by_cases equal : i = j
    · exact Or.inl equal
    · apply Or.inr
      apply (clauseCheck_exact thin [(i,false),(j,false)] (by simp)).mpr
      intro a ha
      cases yi : a i <;> cases yj : a j <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,yi,yj]
      exact equal (facts a ha i hi j hj yi yj)

def labels (ds : Demands) : Scope := ds.flatten.dedup

def intersection (xs : Scope) (ds : Demands) : Scope :=
  xs.filter fun i => ds.all fun d => d.contains i

theorem mem_labels {ds : Demands} {i : Nat} : i ∈ labels ds ↔ ∃ x ∈ ds,i ∈ x := by
  simp only [labels,List.mem_dedup,List.mem_flatten]

theorem mem_intersection {ds : Demands} {xs : Scope} {i : Nat} :
    i ∈ intersection xs ds ↔ i ∈ xs ∧ ∀ d ∈ ds,i ∈ d := by
  simp only [intersection,List.mem_filter,List.all_eq_true,List.contains_iff_mem]

theorem shared_choice {ds : Demands} (nonempty : ds ≠ []) (a : Nat → Bool) (unique : Exclusive (labels ds) a) :
    Hits (intersection (labels ds) ds) a ↔ ∀ d ∈ ds,Hits d a := by
  constructor
  · rintro ⟨i,hi,yes⟩ d hd
    exact ⟨i,(mem_intersection.mp hi).2 d hd,yes⟩
  · intro each
    obtain ⟨x,hx⟩ : ∃ x,x ∈ ds := List.exists_mem_of_ne_nil ds nonempty
    obtain ⟨i,hi,yes⟩ := each x hx
    have inPool : i ∈ labels ds := mem_labels.mpr ⟨x,hx,hi⟩
    refine ⟨i,mem_intersection.mpr ⟨inPool,?_⟩,yes⟩
    intro d hd
    obtain ⟨j,hj,active⟩ := each d hd
    have equal := unique i inPool j (mem_labels.mpr ⟨d,hd,hj⟩) yes active
    exact equal.symm ▸ hj

def compress (o : Oracle) (ds : Demands) : Option Scope :=
  let xs := labels ds
  if check o xs then some (intersection xs ds) else none

theorem compress_exact {g : CNF Nat} {ds : Demands} {xs : Scope} (thin : ∀ c ∈ g,c.length ≤ 2)
    (nonempty : ds ≠ []) (hit : compress (GuardImplicationTable.build g) ds = some xs)
    (a : Nat → Bool) (ha : g.eval a = true) : Hits xs a ↔ ∀ d ∈ ds,Hits d a := by
  unfold compress at hit
  dsimp only at hit
  split at hit
  · rename_i verified
    cases hit
    exact shared_choice nonempty a ((check_exact thin (labels ds)).mp verified a ha)
  · contradiction

theorem compress_complete {g : CNF Nat} {ds : Demands} (thin : ∀ c ∈ g,c.length ≤ 2)
    (known : ∀ a : Nat → Bool,g.eval a = true → Exclusive (labels ds) a) :
    compress (GuardImplicationTable.build g) ds = some (intersection (labels ds) ds) := by
  have yes := (check_exact thin (labels ds)).mpr known
  simp only [compress,yes,ite_true]

def accept (o : Oracle) (xs : Scope) : Bool := xs.any fun i => !clauseCheck o [(i,false)]

private theorem pin_exact {g : CNF Nat} (thin : ∀ c ∈ g,c.length ≤ 2) (i : Nat) :
    (!clauseCheck (GuardImplicationTable.build g) [(i,false)]) = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ a i = true := by
  classical
  have iff := clauseCheck_exact thin [(i,false)] (by simp)
  constructor
  · intro no
    by_contra absent
    have entailed : clauseCheck (GuardImplicationTable.build g) [(i,false)] = true := by
      apply iff.mpr
      intro a ha
      cases val : a i
      · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,val]
      · exact (absent ⟨a,ha,val⟩).elim
    rw [entailed] at no
    contradiction
  · rintro ⟨a,ha,on⟩
    cases h : clauseCheck (GuardImplicationTable.build g) [(i,false)]
    · rfl
    · have yes := iff.mp h a ha
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,on] at yes

theorem accept_exact {g : CNF Nat} (thin : ∀ c ∈ g,c.length ≤ 2) (xs : Scope) :
    accept (GuardImplicationTable.build g) xs = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ Hits xs a := by
  rw [accept,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,pass⟩
    obtain ⟨a,ha,yes⟩ := (pin_exact thin i).mp pass
    exact ⟨a,ha,i,hi,yes⟩
  · rintro ⟨a,ha,i,hi,yes⟩
    exact ⟨i,hi,(pin_exact thin i).mpr ⟨a,ha,yes⟩⟩

def ports (r : Row) : Scope := (active r.coeffs 0).map Prod.snd

def isSelector (r : Row) : Bool := (r.rhs == 0) && (active r.coeffs 0).all fun p => p.1 == 1

def scopeFor (n : Nat) (base : System) (c : Clause Nat) : Scope := c.flatMap fun l => ports (literal n base l)

def usable (n : Nat) (base : System) (c : Clause Nat) : Bool :=
  Decidable.decide (c.length ≤ 2) && c.all fun l => isSelector (literal n base l)

private theorem bits_under_exclusive {xs : Scope} {a : Nat → Bool} (distinct : xs.Nodup) (once : Exclusive xs a) :
    (xs.map fun i => bit (a i)).sum = bit (xs.any a) := by
  induction xs with
  | nil => simp [bit]
  | cons i xs ih =>
    obtain ⟨absent,distinctTail⟩ := List.nodup_cons.mp distinct
    have preserved : Exclusive xs a := fun j hj k hk => once j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)
    simp only [List.map_cons,List.any_cons,List.sum_cons,ih distinctTail preserved]
    cases status : a i
    · simp [bit]
    · have emptyTail : xs.any a = false := by
        cases h : xs.any a
        · rfl
        · obtain ⟨j,hj,hit⟩ := List.any_eq_true.mp h
          exact (absent (once i List.mem_cons_self j (List.mem_cons_of_mem _ hj) status hit ▸ hj)).elim
      simp [bit,emptyTail]

theorem selector_value {n : Nat} {r : Row} (width : r.coeffs.length = n)
    (yes : isSelector r = true) (a : Nat → Bool) (once : Exclusive (ports r) a) :
    value r (seed n a) = bit ((ports r).any a) := by
  obtain ⟨zero,units⟩ := Bool.and_eq_true_iff.mp yes
  have distinct : (ports r).Nodup :=
    ((List.filter_sublist : (active r.coeffs 0).Sublist r.coeffs.zipIdx).map Prod.snd).nodup
      (List.nodup_zipIdx_map_snd r.coeffs)
  rw [value_active,beq_iff_eq.mp zero,sub_zero,← bits_under_exclusive distinct once]
  unfold ports
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have coeff := beq_iff_eq.mp (List.all_eq_true.mp units p hp)
  simp only [Function.comp_apply,coeff,one_mul,PairMasks.bit_at a (PairMasks.active_lt width hp)]

private theorem bits_every_clause {c : Clause Nat} (short : c.length ≤ 2) (test : Literal Nat → Bool) :
    (c.map (bit ∘ test)).sum - 1 ≠ (2 : F) ↔ c.any test = true := by
  have single : ∀ q : Bool,bit q - 1 ≠ (2 : F) ↔ q = true := by decide +kernel
  have pair : ∀ q r : Bool,bit q + bit r - 1 ≠ (2 : F) ↔ (q || r) = true := by decide +kernel
  rcases c with _ | ⟨l,_ | ⟨r,_ | ⟨k,ks⟩⟩⟩
  · change (0 : F)-1 ≠ 2 ↔ false = true
    decide +kernel
  · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Function.comp_apply,
      List.any_cons,List.any_nil,Bool.or_false] using single (test l)
  · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Function.comp_apply,
      List.any_cons,List.any_nil,Bool.or_false] using pair (test l) (test r)
  · simp at short

theorem selector_clause {n : Nat} {base : System} {c : Clause Nat} (w : Width n base)
    (ready : usable n base c = true) (a : Nat → Bool) (once : Exclusive (scopeFor n base c) a) :
    value (clause n base c) (seed n a) ≠ 2 ↔ Hits (scopeFor n base c) a := by
  obtain ⟨short,every⟩ := Bool.and_eq_true_iff.mp ready
  let test := fun l : Literal Nat => (ports (literal n base l)).any a
  have reading : c.map (fun l => value (literal n base l) (seed n a)) = c.map (bit ∘ test) := by
    apply List.map_congr_left
    intro l hl
    have sub : ports (literal n base l) ⊆ scopeFor n base c :=
      fun _ h => List.mem_flatMap.mpr ⟨l,hl,h⟩
    exact selector_value (literal_width w l) (List.all_eq_true.mp every l hl) a
      (fun i hi j hj => once i (sub hi) j (sub hj))
  rw [signed_clause_value w (seed n a) (of_decide_eq_true short),reading]
  refine (bits_every_clause (of_decide_eq_true short) test).trans ?_
  constructor
  · intro yes
    obtain ⟨l,hl,ltrue⟩ := List.any_eq_true.mp yes
    obtain ⟨i,hi,htrue⟩ := List.any_eq_true.mp ltrue
    exact ⟨i,List.mem_flatMap.mpr ⟨l,hl,hi⟩,htrue⟩
  · rintro ⟨i,hi,active⟩
    obtain ⟨l,hl,used⟩ := List.mem_flatMap.mp hi
    exact List.any_eq_true.mpr ⟨l,hl,List.any_eq_true.mpr ⟨i,used,active⟩⟩

def scopes (n : Nat) (base : System) (f : CNF Nat) : Demands := f.map (scopeFor n base)

def group (n : Nat) (base : System) (o : Oracle) (f : CNF Nat) : Option Scope :=
  if f.all (usable n base) then compress o (scopes n base f) else none

theorem group_exact {n : Nat} {base : System} {g f : CNF Nat} {xs : Scope} (w : Width n base)
    (thin : ∀ d ∈ g,d.length ≤ 2) (nonempty : f ≠ [])
    (hit : group n base (GuardImplicationTable.build g) f = some xs) (a : Nat → Bool) (ha : g.eval a = true) :
    Hits xs a ↔ ∀ d ∈ f,value (clause n base d) (seed n a) ≠ 2 := by
  unfold group at hit
  split at hit
  · rename_i ready
    have existsScope : scopes n base f ≠ [] := by
      intro nil
      exact nonempty (List.map_eq_nil_iff.mp nil)
    have good : Exclusive (labels (scopes n base f)) a := by
      unfold compress at hit
      dsimp only at hit
      split at hit
      · rename_i yes
        exact (check_exact thin _).mp yes a ha
      · contradiction
    refine (compress_exact thin existsScope hit a ha).trans ?_
    simp only [scopes,List.forall_mem_map]
    refine forall₂_congr fun d hd => (selector_clause w (List.all_eq_true.mp ready d hd) a ?_).symm
    have sub : scopeFor n base d ⊆ labels (scopes n base f) :=
      fun _ hi => mem_labels.mpr ⟨_,List.mem_map.mpr ⟨d,hd,rfl⟩,hi⟩
    exact fun i hi j hj => good i (sub hi) j (sub hj)
  · contradiction

theorem group_complete {n : Nat} {base : System} {g f : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2)
    (objects : f.all (usable n base) = true)
    (known : ∀ a : Nat → Bool,g.eval a = true → Exclusive (labels (scopes n base f)) a) :
    group n base (GuardImplicationTable.build g) f =
      some (intersection (labels (scopes n base f)) (scopes n base f)) := by
  simp only [group,objects,ite_true]
  exact compress_complete thin known

def finish (n : Nat) (base : System) (s : State) : Option Bool :=
  if base.all PairMasks.available then
    let g := context (setup n base) s
    if s.2.isEmpty then some (TwoSAT.solve g) else
      let o := GuardImplicationTable.build g
      (group n base o s.2).map (accept o)
  else none

theorem finish_with_choice {n : Nat} {base : System} {s : State} {xs : Scope}
    (thin : base.all PairMasks.available = true) (waiting : s.2 ≠ [])
    (hit : group n base (GuardImplicationTable.build (context (setup n base) s)) s.2 = some xs) :
    finish n base s = some (accept (GuardImplicationTable.build (context (setup n base) s)) xs) := by
  have on : ¬ s.2.isEmpty = true := fun h => waiting (List.isEmpty_iff.mp h)
  simp only [finish,thin,ite_true,on,Bool.false_eq_true,ite_false,hit,Option.map_some]

theorem finish_exact {n : Nat} {base : System} {s : State} {b : Bool} (w : Width n base)
    (shape : s.1.Sublist (setup n base).1) (hit : finish n base s = some b) :
    b = true ↔ ∃ a : Nat → Bool,(∀ r ∈ base,value r (seed n a) ≠ 2) ∧ Relative.Feedback.Models n base s a := by
  let g := context (setup n base) s
  have thin : ∀ c ∈ g,c.length ≤ 2 := PairHull.FeedbackPairs.context_width shape
  unfold finish at hit
  split at hit
  · rename_i allSmall
    have core (a : Nat → Bool) : (PairMasks.Contract.core base).eval a = true ↔
        ∀ r ∈ base,value r (seed n a) ≠ 2 := by
      rw [PairMasks.Contract.core,CNF.eval_flatMap_eq_true_iff]
      exact forall₂_congr fun r hr => PairMasks.rowsFor_eval (w r hr) (List.all_eq_true.mp allSmall r hr) a
    have evaluated (a : Nat → Bool) : g.eval a = true ↔
        (∀ r ∈ base,value r (seed n a) ≠ 2) ∧ s.1.eval a = true := by
      change CNF.eval a (PairMasks.Contract.core base ++ s.1) = true ↔ _
      rw [CNF.eval_append,Bool.and_eq_true,core a]
    dsimp only at hit
    split at hit
    · rename_i already
      have ans : TwoSAT.solve g = b := Option.some.inj hit
      rw [← ans,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right thin]
      apply exists_congr
      intro a
      have vacuous : ∀ c ∈ s.2,value (clause n base c) (seed n a) ≠ 2 := by
        rw [List.isEmpty_iff.mp already]
        simp
      simpa only [Relative.Feedback.Models,and_iff_left vacuous] using evaluated a
    · rename_i waiting
      have nonempty : s.2 ≠ [] := fun h => waiting (List.isEmpty_iff.mpr h)
      obtain ⟨xs,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
      refine (accept_exact thin xs).trans (exists_congr fun a => ?_)
      constructor
      · rintro ⟨ha,yes⟩
        obtain ⟨baseOk,storeOk⟩ := (evaluated a).mp ha
        exact ⟨baseOk,storeOk,(group_exact w thin nonempty chosen a ha).mp yes⟩
      · rintro ⟨baseOk,storeOk,sideOk⟩
        have ha := (evaluated a).mpr ⟨baseOk,storeOk⟩
        exact ⟨ha,(group_exact w thin nonempty chosen a ha).mpr sideOk⟩
  · contradiction

def firstPass (n : Nat) (base : System) (f : CNF Nat) : Option Bool :=
  let side := AliasResolution.rewriteSide n base f
  finish n base (PairHull.FeedbackPairs.close (setup n base) side)

theorem firstPass_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : firstPass n (coordinates n (trace n sys)) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ ModThreeDense.MixedMasks.forms n (trace n sys) f,
      value r (seed n a) ≠ 2 := by
  let base := coordinates n (trace n sys)
  let side := AliasResolution.rewriteSide n base f
  have shape := PairHull.FeedbackPairs.round_shape (setup n base) side side.length
  have w := PairMasks.coordinate_width n sys
  apply (finish_exact w shape.1 hit).trans
  apply exists_congr
  intro a
  simp only [ModThreeDense.MixedMasks.forms,List.forall_mem_append,List.forall_mem_map]
  apply and_congr_right
  intro guard
  exact (PairHull.FeedbackPairs.round_exact w side side.length a guard).trans
    (AliasResolution.rewrite_exact w f (seed n a) guard)

def verdict (n : Nat) (ps : Trace) (f : CNF Nat) : Option Bool :=
  (firstPass n (coordinates n ps) f).orElse fun _ => PairHull.FeedbackPairs.verdict n ps f

theorem verdict_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : verdict n (trace n sys) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ ModThreeDense.MixedMasks.forms n (trace n sys) f,
      value r (seed n a) ≠ 2 := by
  unfold verdict at hit
  cases fresh : firstPass n (coordinates n (trace n sys)) f with
  | none => exact PairHull.FeedbackPairs.verdict_exact (by simpa only [fresh,Option.orElse_none] using hit)
  | some v =>
    have eq : v = b := by simpa only [fresh,Option.orElse_some,Option.some.injEq] using hit
    subst b
    exact firstPass_exact fresh

def solve (q : Problem) : Option Bool :=
  if ModThreeDense.checks q.1 && checkSide q.1.width q.2 then
    (prepare q.1).elim (some false) (fun ps => verdict q.1.width ps q.2)
  else none

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) : b = true ↔ Sat q := by
  unfold solve at hit
  split at hit
  · rename_i good
    obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp good
    have width : Width q.1.width q.1.rows := by
      simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using hw
    rw [prepare_exact q.1 width] at hit
    by_cases possible : ModThreeDense.decide q.1 = true
    · have feasible := ((ModThreeDense.decide_exact q.1).mp possible).2
      have actual : verdict q.1.width (trace q.1.width q.1.rows) q.2 = some b := by
        simpa [possible] using hit
      exact (verdict_exact actual).trans
        (ModThreeDense.MixedMasks.forms_exact width feasible ((checkSide_exact _ _).mp hs))
    · have eq : b = false := by simpa [possible,eq_comm] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,m,_⟩ =>
        possible ((ModThreeDense.decide_exact q.1).mpr ⟨width,seed q.1.width a,by simp [seed],m⟩))
  · contradiction

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveChoice
