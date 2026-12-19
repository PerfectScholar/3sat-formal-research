import ResidualAffineFrameHullExact

namespace CanonicalResidual.AffineFrameConsequences.Compact

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope

set_option maxRecDepth 19500
set_option maxHeartbeats 3550000

abbrev Binary (f : CNF Nat) := ∀ r ∈ f,r.length ≤ 2
abbrev O := GuardImplicationTable.Oracle

def forced (o : O) (u : Nat) (b : Bool) : Bool :=
  GuardImplicationTable.precedes o (u,!b) (u,b)

theorem forced_exact {f : CNF Nat} (thin : Binary f) (u : Nat) (b : Bool) :
    forced (GuardImplicationTable.build f) u b = true ↔
      ∀ a, f.eval a = true → a u = b := by
  rw [forced,GuardImplicationTable.precedes_exact thin]
  constructor
  · intro h a model
    by_contra wrong
    have opposite : a u = !b := Bool.eq_not_of_ne wrong
    exact wrong ((Literal.eval_eq_true_iff ..).mp
      (h a model ((Literal.eval_eq_true_iff ..).mpr opposite)))
  · intro h a model _
    exact (Literal.eval_eq_true_iff ..).mpr (h a model)

def fixed (o : O) (u : Nat) : Option Bool :=
  if forced o u true then some true else if forced o u false then some false else none

theorem fixed_some {f : CNF Nat} (thin : Binary f) {u : Nat} {b : Bool}
    (hit : fixed (GuardImplicationTable.build f) u = some b) :
    ∀ a, f.eval a = true → a u = b := by
  unfold fixed at hit
  split at hit
  next a =>
    obtain rfl := (Option.some.inj hit).symm
    exact (forced_exact thin _ _).mp a
  next _ =>
    split at hit
    next a =>
      obtain rfl := (Option.some.inj hit).symm
      exact (forced_exact thin _ _).mp a
    · contradiction

theorem fixed_of_forced {f : CNF Nat} (thin : Binary f) (live : f.Satisfiable)
    {u : Nat} {b : Bool} (known : ∀ a, f.eval a = true → a u = b) :
    fixed (GuardImplicationTable.build f) u = some b := by
  have yes := (forced_exact thin u b).mpr known
  cases b
  · have notTrue : forced (GuardImplicationTable.build f) u true = false := by
      apply Bool.eq_false_of_not_eq_true
      intro wrong
      obtain ⟨a,model⟩ := live
      exact Bool.false_ne_true ((known a model).symm.trans ((forced_exact thin u true).mp wrong a model))
    simp [fixed,notTrue,yes]
  · simp [fixed,yes]

def linked (o : O) (u v : Nat) (b : Bool) : Bool :=
  GuardImplicationTable.precedes o (u,true) (v,!b) &&
    GuardImplicationTable.precedes o (v,!b) (u,true)

theorem linked_exact {f : CNF Nat} (thin : Binary f) (u v : Nat) (b : Bool) :
    linked (GuardImplicationTable.build f) u v b = true ↔
      ∀ a, f.eval a = true → a u + a v = b := by
  rw [linked,Bool.and_eq_true,GuardImplicationTable.precedes_exact thin,
    GuardImplicationTable.precedes_exact thin]
  constructor
  · rintro ⟨uv,vu⟩ a model
    have fw := uv a model
    have bw := vu a model
    cases x : a u <;> cases y : a v <;> cases b <;> simp_all [Bool.add_eq_xor]
  · intro eq
    constructor <;> intro a model pin
    all_goals
      have got := eq a model
      cases x : a u <;> cases y : a v <;> cases b <;> simp_all [Bool.add_eq_xor]

def related (o : O) (u v : Nat) : Bool := linked o u v false || linked o u v true

theorem related_exact {f : CNF Nat} (thin : Binary f) (u v : Nat) :
    related (GuardImplicationTable.build f) u v = true ↔
      ∃ b,∀ a, f.eval a = true → a u + a v = b := by
  rw [related,Bool.or_eq_true,linked_exact thin,linked_exact thin]
  exact ⟨fun h => h.elim (⟨false,·⟩) (⟨true,·⟩),fun ⟨b,h⟩ => by cases b <;> tauto⟩

theorem related_self {f : CNF Nat} (thin : Binary f) (v : Nat) :
    related (GuardImplicationTable.build f) v v = true := by
  apply (related_exact thin v v).mpr
  exact ⟨false,fun a _ => by cases a v <;> rfl⟩

theorem related_symm {f : CNF Nat} (thin : Binary f) {u v : Nat}
    (h : related (GuardImplicationTable.build f) u v = true) :
    related (GuardImplicationTable.build f) v u = true := by
  obtain ⟨b,eq⟩ := (related_exact thin u v).mp h
  exact (related_exact thin v u).mpr ⟨b,fun a ha => (add_comm ..).trans (eq a ha)⟩

theorem related_trans {f : CNF Nat} (thin : Binary f) {u v w : Nat}
    (left : related (GuardImplicationTable.build f) u v = true)
    (right : related (GuardImplicationTable.build f) v w = true) :
    related (GuardImplicationTable.build f) u w = true := by
  obtain ⟨b,eq⟩ := (related_exact thin u v).mp left
  obtain ⟨c,other⟩ := (related_exact thin v w).mp right
  refine (related_exact thin u w).mpr ⟨b+c,fun a ha => ?_⟩
  rw [← eq a ha,← other a ha]
  cases a u <;> cases a v <;> cases a w <;> rfl

def root (o : O) (names : List Nat) (u : Nat) : Nat :=
  ((names.find? (related o u))).getD u

theorem root_valid {f : CNF Nat} (thin : Binary f) {u : Nat} (used : u ∈ f.distinctVars) :
    root (GuardImplicationTable.build f) f.distinctVars u ∈ f.distinctVars ∧
      related (GuardImplicationTable.build f) u (root (GuardImplicationTable.build f) f.distinctVars u) = true := by
  unfold root
  cases hit : f.distinctVars.find? (related (GuardImplicationTable.build f) u) with
  | some v =>
    exact ⟨List.mem_of_find?_eq_some hit,List.find?_some hit⟩
  | none =>
    exact False.elim ((List.find?_eq_none.mp hit) u used (related_self thin u))

theorem roots_agree {f : CNF Nat} (thin : Binary f) {u v : Nat}
    (vLive : v ∈ f.distinctVars)
    (relation : related (GuardImplicationTable.build f) u v = true) :
    root (GuardImplicationTable.build f) f.distinctVars u =
      root (GuardImplicationTable.build f) f.distinctVars v := by
  have equal : f.distinctVars.find? (related (GuardImplicationTable.build f) u) =
      f.distinctVars.find? (related (GuardImplicationTable.build f) v) := by
    apply List.find?_congr
    intro x _
    exact Bool.eq_iff_iff.mpr
      ⟨related_trans thin (related_symm thin relation),related_trans thin relation⟩
  unfold root
  rw [equal]
  cases hit : f.distinctVars.find? (related (GuardImplicationTable.build f) v) with
  | some v => rfl
  | none =>
    exact ((List.find?_eq_none.mp hit) v vLive (related_self thin v)).elim

def sign (o : O) (u v : Nat) : Bool := !linked o u v false

theorem sign_exact {f : CNF Nat} (thin : Binary f) {u v : Nat}
    (linked' : related (GuardImplicationTable.build f) u v = true) :
    ∀ a, f.eval a = true → a u + a v = sign (GuardImplicationTable.build f) u v := by
  cases phase : linked (GuardImplicationTable.build f) u v false
  · have other : linked (GuardImplicationTable.build f) u v true = true := by
      simpa [related,phase] using linked'
    simpa [sign,phase] using (linked_exact thin u v true).mp other
  · simpa [sign,phase] using (linked_exact thin u v false).mp phase

def emit (o : O) (names : List Nat) (u : Nat) : XORSAT.System :=
  match fixed o u with
  | some b => [⟨[u],b⟩]
  | none =>
    let v := root o names u
    if u == v then [] else [⟨[u,v],sign o u v⟩]

def build (f : CNF Nat) : XORSAT.System :=
  let o := GuardImplicationTable.build f
  if o.1 then [⟨[],true⟩] else f.distinctVars.flatMap (emit o f.distinctVars)

private theorem emit_count (o : O) (names : List Nat) (u : Nat) : (emit o names u).length ≤ 1 := by
  cases h : fixed o u <;> simp only [emit,h]
  · split <;> simp
  · simp

theorem build_count (f : CNF Nat) : (build f).length ≤ max 1 f.numVars := by
  simp only [build]
  split
  · exact le_max_left ..
  next _ =>
    have count : (f.distinctVars.flatMap (emit (GuardImplicationTable.build f) f.distinctVars)).length ≤
        f.distinctVars.length*1 := List.length_flatMap_le (fun u _ => emit_count _ _ u)
    exact (by simpa only [Nat.mul_one,CNF.length_distinctVars] using count : _ ≤ f.numVars).trans
      (le_max_right ..)

theorem build_count_sat {f : CNF Nat} (thin : Binary f) (live : f.Satisfiable) :
    (build f).length ≤ f.numVars := by
  have ok : (GuardImplicationTable.build f).1 = false :=
    Bool.eq_false_of_not_eq_true (fun bad => (GuardImplicationTable.conflict_exact thin).mp bad live)
  have count := List.length_flatMap_le (l := f.distinctVars)
    (fun u _ => emit_count (GuardImplicationTable.build f) f.distinctVars u)
  simpa only [build,ok,Bool.false_eq_true,ite_false,Nat.mul_one,CNF.length_distinctVars] using count

theorem emit_sound {f : CNF Nat} (thin : Binary f) {u : Nat} (used : u ∈ f.distinctVars)
    {r : Eqn} (hr : r ∈ emit (GuardImplicationTable.build f) f.distinctVars u) :
    r ∈ hull f := by
  cases fixedAt : fixed (GuardImplicationTable.build f) u with
  | some b =>
    obtain rfl := List.mem_singleton.mp (by simpa only [emit,fixedAt] using hr)
    exact (hull_iff thin _).mpr ⟨by simp,by simpa [CNF.mem_distinctVars] using used,
      fun a model => by simpa [AffineEquation.Holds] using fixed_some thin fixedAt a model⟩
  | none =>
    simp only [emit,fixedAt] at hr
    split at hr
    · exact (List.not_mem_nil hr).elim
    next _ =>
      obtain rfl := List.mem_singleton.mp hr
      have v := root_valid thin used
      apply (hull_iff thin _).mpr
      refine ⟨by simp,?_,fun a model => ?_⟩
      · simp [CNF.mem_distinctVars.mp used,CNF.mem_distinctVars.mp v.1]
      · simpa [AffineEquation.Holds] using sign_exact thin v.2 a model

private theorem build_missing_dead {f : CNF Nat} (thin : Binary f)
    (stopped : (GuardImplicationTable.build f).1 = true) : ¬ f.Satisfiable :=
  (GuardImplicationTable.conflict_exact thin).mp stopped

theorem build_sub {f : CNF Nat} (thin : Binary f) : build f ⊆ hull f := by
  intro r seen
  simp only [build] at seen
  split at seen
  next stopped =>
    obtain rfl := List.mem_singleton.mp seen
    exact (hull_iff thin _).mpr ⟨by simp,by simp,fun a model =>
      (build_missing_dead thin stopped ⟨a,model⟩).elim⟩
  · obtain ⟨u,used,hr⟩ := List.mem_flatMap.mp seen
    exact emit_sound thin used hr

private theorem emitted_read {f : CNF Nat} {a : Nat → Bool}
    (healthy : (GuardImplicationTable.build f).1 = false) (holds : (build f).Holds a)
    {u : Nat} (used : u ∈ f.distinctVars) :
    (emit (GuardImplicationTable.build f) f.distinctVars u).Holds a := by
  intro e hr
  apply holds
  simp only [build,healthy,Bool.false_eq_true,ite_false]
  exact List.mem_flatMap.mpr ⟨u,used,hr⟩

theorem build_exact {f : CNF Nat} (thin : Binary f) (a : Nat → Bool) :
    (build f).Holds a ↔ (hull f).Holds a := by
  refine ⟨?_,fun full e hr => full e (build_sub thin hr)⟩
  intro reduced
  cases healthy : (GuardImplicationTable.build f).1
  case false =>
    obtain ⟨base,baseModel⟩ : f.Satisfiable := by
      by_contra no
      exact Bool.false_ne_true (healthy.symm.trans ((GuardImplicationTable.conflict_exact thin).mpr no))
    have reads (u : Nat) (used : u ∈ f.distinctVars) {b : Bool}
        (h : fixed (GuardImplicationTable.build f) u = some b) : a u = b := by
      have e := emitted_read healthy reduced used ⟨[u],b⟩ (by simp [emit,h])
      simpa [AffineEquation.Holds] using e
    have equation (u : Nat) (used : u ∈ f.distinctVars)
        (openAt : fixed (GuardImplicationTable.build f) u = none) :
        a u + a (root (GuardImplicationTable.build f) f.distinctVars u) =
          base u + base (root (GuardImplicationTable.build f) f.distinctVars u) := by
      let r := root (GuardImplicationTable.build f) f.distinctVars u
      by_cases same : u = r
      · have zero (b : Bool) : b+b = false := by cases b <;> rfl
        change a u + a r = base u + base r
        rw [same,zero,zero]
      · have row := emitted_read healthy reduced used
          ⟨[u,r],sign (GuardImplicationTable.build f) u r⟩ (by simp [emit,openAt,r,same])
        have bit : a u + a r = sign (GuardImplicationTable.build f) u r := by
          simpa [AffineEquation.Holds] using row
        exact bit.trans (sign_exact thin (root_valid thin used).2 base baseModel).symm
    intro e inside
    obtain ⟨few,scope,law⟩ := (hull_iff thin e).mp inside
    rcases e with ⟨vs,b⟩
    rcases vs with _ | ⟨u,_ | ⟨v,tail⟩⟩
    · exact law base baseModel
    · have active : u ∈ f.distinctVars := CNF.mem_distinctVars.mpr (scope List.mem_cons_self)
      have unary : ∀ t, f.eval t = true → t u = b :=
        fun t model => by simpa [AffineEquation.Holds] using law t model
      simpa [AffineEquation.Holds] using reads u active (fixed_of_forced thin ⟨base,baseModel⟩ unary)
    · have empty : tail = [] := by simpa using few
      subst tail
      have uLive : u ∈ f.distinctVars := CNF.mem_distinctVars.mpr (scope (by simp))
      have vLive : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr (scope (by simp))
      have pair : ∀ t, f.eval t = true → t u + t v = b :=
        fun t model => by simpa [AffineEquation.Holds] using law t model
      have goal' : a u + a v = b := by
        cases ux : fixed (GuardImplicationTable.build f) u with
        | some bu =>
          have exactU := fixed_some thin ux
          have forceV (t : Nat → Bool) (model : f.eval t = true) : t v = base v := by
            have p := pair t model
            have q := pair base baseModel
            rw [exactU t model] at p
            rw [exactU base baseModel] at q
            exact add_left_cancel (p.trans q.symm)
          rw [reads u uLive ux,reads v vLive (fixed_of_forced thin ⟨base,baseModel⟩ forceV)]
          rw [← exactU base baseModel]
          exact pair base baseModel
        | none =>
          have vx : fixed (GuardImplicationTable.build f) v = none := by
            cases seen : fixed (GuardImplicationTable.build f) v with
            | none => rfl
            | some bv =>
              have exactV := fixed_some thin seen
              have forceU (t : Nat → Bool) (model : f.eval t = true) : t u = base u := by
                have p := pair t model
                have q := pair base baseModel
                rw [exactV t model] at p
                rw [exactV base baseModel] at q
                exact add_right_cancel (p.trans q.symm)
              rw [fixed_of_forced thin ⟨base,baseModel⟩ forceU] at ux
              contradiction
          have same := roots_agree thin vLive ((related_exact thin u v).mpr ⟨b,pair⟩)
          have left := equation u uLive ux
          have right := equation v vLive vx
          rw [← same] at right
          have flipCancel (p q d e r s : Bool) (hp : p+r = d+s) (hq : q+r = e+s) :
              p+q = d+e := by
            cases p <;> cases q <;> cases d <;> cases e <;> cases r <;> cases s <;>
              simp_all [Bool.add_eq_xor]
          exact (flipCancel _ _ _ _ _ _ left right).trans (pair base baseModel)
      simpa [AffineEquation.Holds] using goal'
  case true =>
    have bad : (⟨[],true⟩ : Eqn).Holds a := by
      apply reduced
      simp [build,healthy]
    simp [AffineEquation.Holds,Bool.zero_eq_false] at bad

theorem entails_all {f : CNF Nat} (thin : Binary f) (e : Eqn) (scope : e.vars ⊆ f.vars) :
    (∀ a, (build f).Holds a → e.Holds a) ↔ ∀ a, f.eval a = true → e.Holds a := by
  simpa only [build_exact thin] using hull_entails_exact thin e scope

#print axioms build_count
#print axioms build_count_sat
#print axioms build_sub
#print axioms build_exact
#print axioms entails_all

end CanonicalResidual.AffineFrameConsequences.Compact
