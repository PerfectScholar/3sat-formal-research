import ResidualPhaseGate

/-! Certify selections that preserve a model and compose them in dependency order. -/
namespace CanonicalResidual.PhaseJoin.Choice

open Cslib.Logic.PL
open Bucket (Query names)
open Gate (Binding Probe Ports Ordered writes value fill applyBinding)

def allRows (net : Network) : CNF Nat := net.flatMap fun f => f.1 ++ f.2.flatten

private theorem preserves_rows {net : Network} {a b : Nat → Bool} (model : eval net a = true)
    (safe : ∀ r ∈ allRows net, r.eval a = true → r.eval b = true) : eval net b = true := by
  apply List.all_eq_true.mpr
  intro f used
  have ok := List.all_eq_true.mp model f used
  simp only [evalFactor,Bool.and_eq_true,List.any_eq_true] at ok ⊢
  have keep (g : CNF Nat) (rows : g ⊆ f.1 ++ f.2.flatten) (yes : g.eval a = true) : g.eval b = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => safe r
      (List.mem_flatMap.mpr ⟨f,used,rows hr⟩) ((CNF.eval_eq_true_iff ..).mp yes r hr)
  obtain ⟨head,g,branch,pass⟩ := ok
  exact ⟨keep f.1 (fun _ hr => List.mem_append_left _ hr) head,g,branch,
    keep g (fun _ hr => List.mem_append_right _ (List.mem_flatten.mpr ⟨g,branch,hr⟩)) pass⟩

def freeOf (v : Nat) (bit : Bool) (r : Clause Nat) : Bool := !(r.contains (v,!bit))

def guardHit (p : Probe) (x y : Bool) (r : Clause Nat) : Bool :=
  r.contains (p.2.1,x) || r.contains (p.2.2,y)

def retains (p : Probe) (x y bit : Bool) : Bool :=
  (allRows p.1.1).all fun r => freeOf p.1.2 bit r || guardHit p x y r

def pureAt (q : Query) (bit : Bool) : Bool := (allRows q.1).all (freeOf q.2 bit)

private theorem row_preserves {a : Nat → Bool} {r : Clause Nat} {v : Nat} {bit : Bool}
    (yes : r.eval a = true) (freed : freeOf v bit r = true) :
    r.eval (Function.update a v bit) = true := by
  obtain ⟨⟨w,s⟩,member,holds⟩ := (Clause.eval_eq_true_iff ..).mp yes
  refine (Clause.eval_eq_true_iff ..).mpr ⟨(w,s),member,?_⟩
  by_cases atPivot : w = v
  · subst w
    have sign : s = bit := by
      by_contra off
      have opposite : s = !bit := by cases s <;> cases bit <;> simp_all
      have no : (v,!bit) ∉ r := by simpa [freeOf,List.contains_iff_mem] using freed
      exact no (opposite ▸ member)
    simp [sign]
  · simpa only [Function.update_of_ne atPivot] using holds

theorem pure_safe {q : Query} {bit : Bool} (scan : pureAt q bit = true)
    {a : Nat → Bool} (model : eval q.1 a = true) : eval q.1 (Function.update a q.2 bit) = true :=
  preserves_rows model fun r seen yes => row_preserves yes (List.all_eq_true.mp scan r seen)

private theorem retain_safe {p : Probe} {bit : Bool} {a : Nat → Bool} (left : p.2.1 < p.1.2)
    (right : p.2.2 < p.1.2) (scan : retains p (a p.2.1) (a p.2.2) bit = true)
    (model : eval p.1.1 a = true) : eval p.1.1 (Function.update a p.1.2 bit) = true := by
  apply preserves_rows model
  intro r seen yes
  have check := List.all_eq_true.mp scan r seen
  simp only [Bool.or_eq_true,guardHit] at check
  rcases check with freed | guardTrue | guardTrue
  · exact row_preserves yes freed
  · exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(p.2.1,a p.2.1),List.contains_iff_mem.mp guardTrue,Function.update_of_ne left.ne bit a⟩
  · exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(p.2.2,a p.2.2),List.contains_iff_mem.mp guardTrue,Function.update_of_ne right.ne bit a⟩

def safeAt (p : Probe) (x y bit : Bool) : Bool := Gate.blocked p x y (!bit) || retains p x y bit

private theorem safeAt_sound {p : Probe} {bit : Bool} {a : Nat → Bool} (left : p.2.1 < p.1.2)
    (right : p.2.2 < p.1.2) (checked : safeAt p (a p.2.1) (a p.2.2) bit = true)
    (model : eval p.1.1 a = true) : eval p.1.1 (Function.update a p.1.2 bit) = true := by
  simp only [safeAt,Bool.or_eq_true] at checked
  rcases checked with impossible | retainsAll
  · have blocked := Gate.blocked_sound model impossible
    have bitEq : a p.1.2 = bit := by cases h : a p.1.2 <;> cases bit <;> simp_all
    rwa [← bitEq,Function.update_eq_self]
  · exact retain_safe left right retainsAll model

def covers (p : Probe) (x y : Bool) : Bool := safeAt p x y false || safeAt p x y true

def accepts (p : Probe) : Bool :=
  (decide (p.2.1 < p.2.2) && decide (p.2.2 < p.1.2)) &&
    ((covers p false false && covers p false true) && (covers p true false && covers p true true))

def binding (p : Probe) : Binding := (p.1.2,p.2,Gate.rows fun x y => !safeAt p x y false)

def constant (v : Nat) (b : Bool) : Binding := (v,(0,0),Gate.rows fun _ _ => b)

structure Certified (net : Network) (g : Binding) : Prop where
  left_le : g.2.1.1 ≤ g.1
  right_le : g.2.1.2 ≤ g.1
  reads_lower : ∀ a b : Nat → Bool, (∀ w < g.1, a w = b w) → value g a = value g b
  preserves : ∀ a, eval net a = true → eval net (applyBinding a g) = true

theorem constant_certified {q : Query} {bit : Bool} (hit : pureAt q bit = true) :
    Certified q.1 (constant q.2 bit) := by
  refine ⟨Nat.zero_le _,Nat.zero_le _,fun a b _ => ?_,fun a ha => ?_⟩
  · simp [constant,value]
  · simpa [applyBinding,constant,value] using pure_safe hit ha

theorem binding_certified {p : Probe} (hit : accepts p = true) : Certified p.1.1 (binding p) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨ports,right⟩,⟨c00,c01⟩,⟨c10,c11⟩⟩ := hit
  have left := ports.trans right
  refine ⟨left.le,right.le,fun a b same => ?_,fun a model => ?_⟩
  · simp only [binding,value,same _ left,same _ right]
  · have covered (x y : Bool) : covers p x y = true := by
      cases x <;> cases y
      · exact c00
      · exact c01
      · exact c10
      · exact c11
    simp only [applyBinding,binding,value,Gate.read_rows]
    cases h : safeAt p (a p.2.1) (a p.2.2) false
    · have yes : safeAt p (a p.2.1) (a p.2.2) true = true := by
        simpa [covers,h] using covered (a p.2.1) (a p.2.2)
      exact safeAt_sound left right yes model
    · exact safeAt_sound left right h model

theorem refine_forced {p : Probe} (old : Gate.accepted p = true) : accepts p = true := by
  simp only [Gate.accepted,accepts,Bool.and_eq_true] at old ⊢
  have add (x y : Bool) (checked : Gate.complete p x y = true) : covers p x y = true := by
    simp only [Gate.complete,Bool.or_eq_true] at checked
    rcases checked with low | high
    · simp [covers,safeAt,low]
    · simp [covers,safeAt,high]
  exact ⟨old.1,⟨add _ _ old.2.1.1,add _ _ old.2.1.2⟩,⟨add _ _ old.2.2.1,add _ _ old.2.2.2⟩⟩

private theorem earlier_not_written {g : Binding} {rest : List Binding}
    (after : ∀ h ∈ rest, g.1 ≤ h.1) {v : Nat} (off : v < g.1) : v ∉ writes (g::rest) := by
  intro written
  obtain ⟨h,seen,eq⟩ := List.mem_map.mp written
  rcases List.mem_cons.mp seen with rfl | later
  · omega
  · have le := after h later
    omega

theorem fill_congr {net : Network} {gs : List Binding} (order : Ordered gs)
    (cert : ∀ g ∈ gs, Certified net g) {a b : Nat → Bool}
    (same : ∀ w, w ∉ writes gs → a w = b w) : fill gs a = fill gs b := by
  induction gs generalizing a b with
  | nil => exact funext fun w => same w List.not_mem_nil
  | cons g rest ih =>
    have oc := List.pairwise_cons.mp order
    have bit := (cert g List.mem_cons_self).reads_lower a b (fun w lo => same w (earlier_not_written oc.1 lo))
    apply ih oc.2 (fun h seen => cert h (List.mem_cons_of_mem _ seen))
    intro w outside
    by_cases samePivot : w = g.1
    · simpa [applyBinding,samePivot] using bit
    · simp only [applyBinding,Function.update_of_ne samePivot]
      exact same w fun found => (List.mem_cons.mp found).elim samePivot outside

theorem fill_preserves {net : Network} {gs : List Binding} (cert : ∀ g ∈ gs, Certified net g)
    {a : Nat → Bool} (model : eval net a = true) : eval net (fill gs a) = true := by
  induction gs generalizing a with
  | nil => exact model
  | cons g rest ih =>
    exact ih (fun h seen => cert h (List.mem_cons_of_mem _ seen)) ((cert g List.mem_cons_self).preserves a model)

theorem residual_exact {net : Network} {gs : List Binding} (order : Ordered gs)
    (cert : ∀ g ∈ gs, Certified net g) (a : Nat → Bool) :
    Gate.residual net gs a = true ↔ ∃ b : Nat → Bool, (∀ w, w ∉ writes gs → b w = a w) ∧ eval net b = true := by
  constructor
  · exact fun tested => ⟨fill gs a,fun _ => Gate.fill_outside a,tested⟩
  · rintro ⟨b,agrees,model⟩
    have same := fill_congr order cert (fun w off => (agrees w off).symm)
    rw [Gate.residual,same]
    exact fill_preserves cert model

def choose (q : Query) : Option Ports := (Gate.pairs (names q.1)).find? fun p => accepts (q,p)

def offer (q : Query) : List Binding :=
  if pureAt q false then [constant q.2 false] else
    if pureAt q true then [constant q.2 true] else (choose q).elim [] (fun p => [binding (q,p)])

theorem offer_shape (q : Query) :
    offer q = [] ∨ ∃ g, offer q = [g] ∧ g.1 = q.2 ∧ Certified q.1 g := by
  by_cases low : pureAt q false = true
  · exact .inr ⟨_,by simp [offer,low],rfl,constant_certified low⟩
  by_cases high : pureAt q true = true
  · exact .inr ⟨_,by simp [offer,low,high],rfl,constant_certified high⟩
  cases h : choose q with
  | none => exact .inl (by simp [offer,low,high,h])
  | some p => exact .inr ⟨_,by simp [offer,low,high,h],rfl,
      binding_certified (List.find?_some (p := fun p => accepts (q,p)) h)⟩

def discover (net : Network) : List Binding := (Gate.orderedNames net).flatMap fun v => offer (net,v)

theorem discover_ordered (net : Network) : Ordered (discover net) := by
  apply Gate.ordered_flatMap _ _ (List.pairwise_insertionSort (r := (· ≤ ·)) (names net))
  · intro v
    rcases offer_shape (net,v) with empty | ⟨g,one,_,_⟩ <;> simp [*]
  · intro v g found
    change g ∈ offer (net,v) at found
    rcases offer_shape (net,v) with empty | ⟨h,one,eq,_⟩
    · simp [empty] at found
    · have same : g = h := by simpa [one] using found
      exact same ▸ eq

theorem discover_certified {net : Network} {g : Binding} (seen : g ∈ discover net) : Certified net g := by
  obtain ⟨v,_,found⟩ := List.mem_flatMap.mp seen
  rcases offer_shape (net,v) with empty | ⟨h,one,_,cert⟩
  · simp [empty] at found
  · have same : g = h := by simpa [one] using found
    exact same ▸ cert

end CanonicalResidual.PhaseJoin.Choice

#print axioms CanonicalResidual.PhaseJoin.Choice.binding_certified
#print axioms CanonicalResidual.PhaseJoin.Choice.refine_forced
#print axioms CanonicalResidual.PhaseJoin.Choice.residual_exact
#print axioms CanonicalResidual.PhaseJoin.Choice.discover_certified
