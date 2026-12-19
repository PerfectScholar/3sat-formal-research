import ResidualAffineClauseRepairNative
import ResidualAffineDenialFusionNative

/-! Test an exact affine replacement from the literal names of a falsifiable binary row. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin
open AffineRows (Eqn Equations)
open AffineClauseVolume (Satisfiable deny deny_exact)
open AffineWidthTwo (negate negate_exact implies implies_exact)
open AffineClauseLearning (compatible compatible_exact)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions translated)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods (linear_add)
local notation "lin" => GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear

abbrev Pair := Clause Nat × Clause Nat
abbrev Query := Equations × Pair
abbrev Hit := Clause Nat × Clause Nat × Eqn

def checks (q : Query) (e : Eqn) : Bool :=
  (implies (deny q.2.1 ++ q.1,negate e) && implies (deny q.2.2 ++ q.1,negate e)) &&
    !compatible (negate e :: q.1,q.2)

def candidates (r : Clause Nat) : Equations :=
  (AffineWidthTwo.supports (r.map Prod.fst)).flatMap AffineWidthTwo.alternatives

def replace (q : Query) : Option Eqn :=
  (candidates q.2.1 ++ candidates q.2.2).find? (checks q)

theorem checks_exact (q : Query) (e : Eqn) :
    checks q e = true ↔ ∀ a, q.1.Holds a → (e.Holds a ↔ q.2.1.eval a = true ∧ q.2.2.eval a = true) := by
  have left (r : Clause Nat) :
      implies (deny r ++ q.1,negate e) = true ↔ ∀ a, q.1.Holds a → e.Holds a → r.eval a = true := by
    rw [implies_exact]
    constructor
    · intro test a base eq
      by_contra no
      apply (negate_exact e a).mp (test a ?_) eq
      exact fun h used => (List.mem_append.mp used).elim ((deny_exact r a).mpr (Bool.eq_false_iff.mpr no) h) (base h)
    · intro test a whole
      apply (negate_exact e a).mpr
      intro yes
      have off := (deny_exact r a).mp (fun h used => whole h (List.mem_append_left _ used))
      have base : q.1.Holds a := fun h used => whole h (List.mem_append_right _ used)
      exact Bool.noConfusion (off.symm.trans (test a base yes))
  have right : (!compatible (negate e :: q.1,q.2)) = true ↔
      ∀ a, q.1.Holds a → q.2.1.eval a = true → q.2.2.eval a = true → e.Holds a := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    change (¬ compatible (negate e :: q.1,(q.2.1,q.2.2)) = true) ↔ _
    rw [compatible_exact]
    have split (a : Nat → Bool) : AffineSystem.Holds (negate e :: q.1) a ↔ ¬ e.Holds a ∧ q.1.Holds a := by
      simp only [AffineSystem.Holds,List.forall_mem_cons,negate_exact]
    constructor
    · intro test a base one two
      by_contra no
      exact test ⟨a,(split a).mpr ⟨no,base⟩,one,two⟩
    · rintro test ⟨a,whole,one,two⟩
      have ⟨no,base⟩ := (split a).mp whole
      exact no (test a base one two)
  simp only [checks,Bool.and_eq_true,left,right]
  exact ⟨fun ⟨⟨one,two⟩,back⟩ a base =>
      ⟨fun found => ⟨one a base found,two a base found⟩,fun ⟨x,y⟩ => back a base x y⟩,
    fun law => ⟨⟨fun a base yes => ((law a base).mp yes).1,
      fun a base yes => ((law a base).mp yes).2⟩,fun a base x y => (law a base).mpr ⟨x,y⟩⟩⟩

theorem replace_exact {q : Query} {e : Eqn} (found : replace q = some e) :
    ∀ a, q.1.Holds a → (e.Holds a ↔ q.2.1.eval a = true ∧ q.2.2.eval a = true) :=
  (checks_exact q e).mp (List.find?_some found)

private theorem cand_nil (r : Clause Nat) (b : Bool) : (⟨[],b⟩ : Eqn) ∈ candidates r := by
  refine List.mem_flatMap.mpr ⟨[],List.mem_cons_self,?_⟩
  cases b <;> simp [AffineWidthTwo.alternatives]

private theorem cand_one {r : Clause Nat} {l : Literal Nat} (used : l ∈ r) (b : Bool) :
    (⟨[l.1],b⟩ : Eqn) ∈ candidates r := by
  refine List.mem_flatMap.mpr ⟨[l.1],List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem used))),?_⟩
  cases b <;> simp [AffineWidthTwo.alternatives]

private theorem cand_two {r : Clause Nat} {l m : Literal Nat} (hl : l ∈ r) (hm : m ∈ r) (b : Bool) :
    (⟨[l.1,m.1],b⟩ : Eqn) ∈ candidates r := by
  refine List.mem_flatMap.mpr ⟨[l.1,m.1],List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨l.1,List.mem_map_of_mem hl,List.mem_map_of_mem (List.mem_map_of_mem hm)⟩)),?_⟩
  cases b <;> simp [AffineWidthTwo.alternatives]

theorem candidate_scope {r : Clause Nat} {e : Eqn} (used : e ∈ candidates r) :
    ∃ vs : List Nat, e.vars = vs ∧ vs.length ≤ 2 ∧ vs ⊆ r.map Prod.fst := by
  obtain ⟨vs,kind,h⟩ := List.mem_flatMap.mp used
  have eq : e.vars = vs := by
    rcases (show e = ⟨vs,false⟩ ∨ e = ⟨vs,true⟩ from by
      simpa [AffineWidthTwo.alternatives] using h) with rfl | rfl <;> rfl
  refine ⟨vs,eq,?_⟩
  rcases List.mem_cons.mp kind with rfl | kind
  · simp
  rcases List.mem_append.mp kind with one | two
  · obtain ⟨v,present,rfl⟩ := List.mem_map.mp one
    simpa using present
  · obtain ⟨v,hv,two⟩ := List.mem_flatMap.mp two
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp two
    simp [hv,hw]

theorem candidates_count (r : Clause Nat) :
    (candidates r).length = 2 * (1 + r.length + r.length ^ 2) := by
  simp [candidates,AffineWidthTwo.supports,AffineWidthTwo.alternatives,List.length_flatMap,
    Function.comp_def,List.map_const',List.sum_replicate,pow_two,Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm]
  omega

theorem pair_candidate_bound (r d : Clause Nat) (hr : r.length ≤ 2) (hd : d.length ≤ 2) :
    (candidates r ++ candidates d).length ≤ 28 := by
  rw [List.length_append,candidates_count,candidates_count]
  have r2 := Nat.pow_le_pow_left hr 2
  have d2 := Nat.pow_le_pow_left hd 2
  omega

private theorem xor_zero (a b : Bool) : a+b = false ↔ a=b := by cases a <;> cases b <;> decide

private theorem false_add (a : Bool) : false + a = a := by cases a <;> decide
private theorem add_false (a : Bool) : a + false = a := by cases a <;> decide

private theorem direction_add {F : Equations} {x y : Nat → Bool}
    (first : (directions F).Holds x) (second : (directions F).Holds y) :
    (directions F).Holds (fun v => x v + y v) := by
  intro e he
  have zero : e.rhs = false := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    rfl
  change lin e.vars (fun v => x v+y v) = e.rhs
  rw [linear_add,show lin e.vars x = e.rhs from first e he,
    show lin e.vars y = e.rhs from second e he,zero]
  decide

private theorem span_two (F : Equations) (vs : List Nat) (x y : Nat)
    (zero : ∀ t, (directions F).Holds t → t x = false → t y = false → lin vs t = false) :
    ∃ i j : Bool, ∀ t, (directions F).Holds t → lin vs t = ((i && t x) + (j && t y)) := by
  let D (a : Nat → Bool) := (directions F).Holds a
  have same (u v : Nat → Bool) (hu : D u) (hv : D v) (ex : u x = v x) (ey : u y = v y) :
      lin vs u = lin vs v := by
    have t := zero (fun w => u w+v w) (direction_add hu hv)
      ((xor_zero _ _).mpr ex) ((xor_zero _ _).mpr ey)
    rw [linear_add] at t
    exact (xor_zero _ _).mp t
  by_cases hasX : ∃ u, D u ∧ u x = true ∧ u y = false
  · obtain ⟨u,hu,ux,uy⟩ := hasX
    by_cases hasY : ∃ v, D v ∧ v x = false ∧ v y = true
    · obtain ⟨v,hv,vx,vy⟩ := hasY
      refine ⟨lin vs u,lin vs v,?_⟩
      intro t ht
      cases tx : t x <;> cases ty : t y
      · simpa only [tx,ty,Bool.and_false,false_add] using zero t ht tx ty
      · simpa only [tx,ty,Bool.and_false,Bool.and_true,false_add] using same t v ht hv (tx.trans vx.symm) (ty.trans vy.symm)
      · simpa only [tx,ty,Bool.and_false,Bool.and_true,add_false] using same t u ht hu (tx.trans ux.symm) (ty.trans uy.symm)
      · have mix := same t (fun w => u w+v w) ht (direction_add hu hv)
          (by rw [tx,ux,vx]; decide)
          (by rw [ty,uy,vy]; decide)
        simpa only [linear_add,tx,ty,Bool.and_true] using mix
    · refine ⟨lin vs u,false,?_⟩
      intro t ht
      have ty : t y = false := by
        by_contra miss
        have one := Bool.eq_true_of_not_eq_false miss
        cases hx : t x
        · exact hasY ⟨t,ht,hx,one⟩
        · apply hasY
          exact ⟨fun w => t w + u w,direction_add ht hu,
            by change t x+u x = false; rw [hx,ux]; decide,
            by change t y+u y = true; rw [one,uy]; decide⟩
      cases tx : t x
      · simpa only [tx,Bool.and_false,Bool.false_and,add_false] using zero t ht tx ty
      · simpa only [tx,Bool.and_true,Bool.false_and,add_false] using same t u ht hu (tx.trans ux.symm) (ty.trans uy.symm)
  · by_cases hasY : ∃ v, D v ∧ v x = false ∧ v y = true
    · obtain ⟨v,hv,vx,vy⟩ := hasY
      refine ⟨false,lin vs v,?_⟩
      intro t ht
      have tx : t x = false := by
        by_contra miss
        have one := Bool.eq_true_of_not_eq_false miss
        cases hy : t y
        · exact hasX ⟨t,ht,one,hy⟩
        · apply hasX
          exact ⟨fun w => t w + v w,direction_add ht hv,
            by change t x+v x = true; rw [one,vx]; decide,
            by change t y+v y = false; rw [hy,vy]; decide⟩
      cases ty : t y
      · simpa only [ty,Bool.and_false,Bool.false_and,false_add] using zero t ht tx ty
      · simpa only [ty,Bool.and_true,Bool.false_and,false_add] using same t v ht hv (tx.trans vx.symm) (ty.trans vy.symm)
    · have diagonal (t : Nat → Bool) (ht : D t) : t x = t y := by
        cases hx : t x <;> cases hy : t y
        · rfl
        · exact (hasY ⟨t,ht,hx,hy⟩).elim
        · exact (hasX ⟨t,ht,hx,hy⟩).elim
        · rfl
      by_cases live : ∃ u, D u ∧ u x = true
      · obtain ⟨u,hu,ux⟩ := live
        refine ⟨lin vs u,false,?_⟩
        intro t ht
        cases tx : t x
        · simpa only [tx,Bool.and_false,Bool.false_and,add_false] using zero t ht tx ((diagonal t ht).symm.trans tx)
        · have ex := tx.trans ux.symm
          simpa only [tx,Bool.and_true,Bool.false_and,add_false] using same t u ht hu ex
            ((diagonal t ht).symm.trans (ex.trans (diagonal u hu)))
      · refine ⟨false,false,?_⟩
        intro t ht
        have tx : t x = false := Bool.eq_false_iff.mpr (fun yes => live ⟨t,ht,yes⟩)
        simpa only [Bool.false_and,false_add] using zero t ht tx ((diagonal t ht).symm.trans tx)

private theorem factor_two {g : Equations} {r : Clause Nat} {e : Eqn} {a₀ : Nat → Bool}
    (base : g.Holds a₀) (rejected : r.eval a₀ = false)
    (forbidden : ∀ a, g.Holds a → r.eval a = false → ¬ e.Holds a)
    {l m : Literal Nat} (hl : l ∈ r) (hm : m ∈ r) (scope : ∀ k ∈ r, k.1 = l.1 ∨ k.1 = m.1) :
    ∃ p ∈ candidates r, ∀ a, g.Holds a → (p.Holds a ↔ e.Holds a) := by
  have v0 : lin e.vars a₀ = !e.rhs := (negate_exact e a₀).mpr (forbidden a₀ base rejected)
  have kernel (t : Nat → Bool) (hom : (directions g).Holds t) (x : t l.1 = false) (y : t m.1 = false) :
      lin e.vars t = false := by
    let b (v : Nat) := t v+a₀ v
    have clear : (fun v => b v+a₀ v) = t := by
      funext v
      dsimp only [b]
      cases t v <;> cases a₀ v <;> decide
    have inBoard := (translated g a₀ b base).mpr (clear.symm ▸ hom)
    have still : r.eval b = false := (Clause.eval_congr (fun k used => by
      have off : t k.1 = false := (scope k used).elim (fun eq => eq ▸ x) (fun eq => eq ▸ y)
      simp [b,off,← Bool.zero_eq_false])).trans rejected
    have rhs : lin e.vars b = !e.rhs := (negate_exact e b).mpr (forbidden b inBoard still)
    rw [show lin e.vars b = lin e.vars t + lin e.vars a₀ from linear_add _ _ _,v0] at rhs
    have cancel (x y : Bool) : x + y = y → x = false := by cases x <;> cases y <;> decide
    exact cancel _ _ rhs
  obtain ⟨i,j,coeff⟩ := span_two g e.vars l.1 m.1 kernel
  let vs := (if i then [l.1] else []) ++ if j then [m.1] else []
  let rhs := e.rhs + lin e.vars a₀ + lin vs a₀
  let p : Eqn := ⟨vs,rhs⟩
  refine ⟨p,?_,?_⟩
  · cases i <;> cases j
    · exact cand_nil r rhs
    · exact cand_one hm rhs
    · exact cand_one hl rhs
    · exact cand_two hl hm rhs
  · intro a model
    let t (v : Nat) := a v+a₀ v
    have hom : (directions g).Holds t := (translated g a₀ a base).mp model
    have test := coeff t hom
    have value : lin vs t = ((i && t l.1) + (j && t m.1)) := by
      cases i <;> cases j <;> simp only [vs,GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear,
        Bool.false_eq_true,ite_false,ite_true,List.nil_append,List.append_nil,List.cons_append,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Bool.false_and,Bool.true_and,false_add,add_false,Bool.zero_eq_false]
    rw [← value,linear_add,linear_add] at test
    change lin vs a = rhs ↔ lin e.vars a = e.rhs
    dsimp only [rhs]
    revert test
    generalize lin vs a = w
    generalize lin vs a₀ = x
    generalize lin e.vars a = y
    generalize lin e.vars a₀ = z
    cases w <;> cases x <;> cases y <;> cases z <;> cases e.rhs <;> decide

theorem candidate_of_denial {g : Equations} {r : Clause Nat} {e : Eqn} (thin : r.length ≤ 2)
    (denial : ∃ a, g.Holds a ∧ r.eval a = false)
    (forbidden : ∀ a, g.Holds a → r.eval a = false → ¬ e.Holds a) :
    ∃ p ∈ candidates r, ∀ a, g.Holds a → (p.Holds a ↔ e.Holds a) := by
  obtain ⟨a₀,base,bad⟩ := denial
  rcases r with _ | ⟨l,_ | ⟨m,more⟩⟩
  · exact ⟨⟨[],true⟩,cand_nil [] true,fun a model =>
      iff_of_false (by simp [AffineEquation.Holds]) (forbidden a model rfl)⟩
  · exact factor_two base bad forbidden (l := l) (m := l) List.mem_cons_self List.mem_cons_self (by simp)
  · have empty : more = [] := by simpa using thin
    subst more
    exact factor_two base bad forbidden (l := l) (m := m) List.mem_cons_self (by simp) (by
      intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl | rfl <;> simp)

theorem replace_complete {q : Query} (thin₁ : q.2.1.length ≤ 2) (thin₂ : q.2.2.length ≤ 2) :
    (replace q).isSome = true ↔
      ∃ e : Eqn, ∀ a, q.1.Holds a → (e.Holds a ↔ q.2.1.eval a = true ∧ q.2.2.eval a = true) := by
  constructor
  · intro yes
    obtain ⟨e,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨e,replace_exact hit⟩
  · rintro ⟨e,law⟩
    have hit (p : Eqn) (listed : p ∈ candidates q.2.1 ++ candidates q.2.2)
        (equiv : ∀ a, q.1.Holds a → (p.Holds a ↔ e.Holds a)) : (replace q).isSome = true := by
      have checks := (checks_exact q p).mpr fun a base => (equiv a base).trans (law a base)
      cases found : replace q with
      | some _ => rfl
      | none => exact (List.find?_eq_none.mp found p listed checks).elim
    by_cases left : ∃ a, q.1.Holds a ∧ q.2.1.eval a = false
    · obtain ⟨p,listed,eq⟩ := candidate_of_denial thin₁ left (fun a base f h => by
        have pass := ((law a base).mp h).1
        rw [f] at pass
        contradiction)
      exact hit p (List.mem_append_left _ listed) eq
    by_cases right : ∃ a, q.1.Holds a ∧ q.2.2.eval a = false
    · obtain ⟨p,listed,eq⟩ := candidate_of_denial thin₂ right (fun a base f h => by
        have pass := ((law a base).mp h).2
        rw [f] at pass
        contradiction)
      exact hit p (List.mem_append_right _ listed) eq
    · refine hit ⟨[],false⟩ (List.mem_append_left _ (cand_nil _ _)) (fun a base => ?_)
      exact iff_of_true (by simp [AffineEquation.Holds,← Bool.zero_eq_false]) ((law a base).mpr
        ⟨Bool.eq_true_of_not_eq_false (fun bad => left ⟨a,base,bad⟩),
        Bool.eq_true_of_not_eq_false (fun bad => right ⟨a,base,bad⟩)⟩)

def offer (s : State) (r d : Clause Nat) : Option (Clause Nat × Eqn) :=
  (replace (s.1,(r,d))).map fun e => (d,e)

def probe (s : State) (r : Clause Nat) : Option Hit :=
  (s.2.findSome? (offer s r)).map fun p => (r,p)

def select (s : State) : Option Hit := s.2.findSome? (probe s)

def absorb (s : State) (h : Hit) : State :=
  let g := h.2.2 :: s.1
  let f := Peel.remove (Peel.remove s.2 h.1) h.2.1
  (g,Peel.close (g,f))

def step (s : State) : State := (select s).elim s (absorb s)

def close (s : State) : State := step^[s.2.length] s

theorem select_spec {s : State} {h : Hit} (hit : select s = some h) :
    h.1 ∈ s.2 ∧ h.2.1 ∈ s.2 ∧ replace (s.1,(h.1,h.2.1)) = some h.2.2 := by
  obtain ⟨r,listed,choice⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨o,inner,rfl⟩ := Option.map_eq_some_iff.mp choice
  obtain ⟨d,listed',chosen⟩ := List.exists_of_findSome?_eq_some inner
  obtain ⟨e,exact_,eq⟩ := Option.map_eq_some_iff.mp chosen
  cases eq
  exact ⟨listed,listed',exact_⟩

theorem select_scope {s : State} {h : Hit} (hit : select s = some h) :
    h.2.2.vars.length ≤ 2 ∧ h.2.2.vars ⊆ s.2.vars := by
  obtain ⟨hr,hd,chosen⟩ := select_spec hit
  have candidates : h.2.2 ∈ candidates h.1 ++ candidates h.2.1 := List.mem_of_find?_eq_some chosen
  have names (r : Clause Nat) (used : r ∈ s.2) (seen : h.2.2 ∈ PairEquation.candidates r) :
      h.2.2.vars.length ≤ 2 ∧ h.2.2.vars ⊆ s.2.vars := by
    obtain ⟨v,same,short,sub⟩ := candidate_scope seen
    rw [same]
    refine ⟨short,fun x hx => ?_⟩
    obtain ⟨l,appears,rfl⟩ := List.mem_map.mp (sub hx)
    exact CNF.mem_vars.mpr ⟨r,used,l.2,appears⟩
  exact (List.mem_append.mp candidates).elim (names _ hr) (names _ hd)

private theorem cut_exact {f : CNF Nat} {r d : Clause Nat} (hr : r ∈ f) (hd : d ∈ f) (a : Nat → Bool) :
    f.eval a = true ↔ r.eval a = true ∧ d.eval a = true ∧ (Peel.remove (Peel.remove f r) d).eval a = true := by
  constructor
  · intro all
    have rows := (CNF.eval_eq_true_iff ..).mp all
    exact ⟨rows r hr,rows d hd,(CNF.eval_eq_true_iff ..).mpr
      (fun s used => rows s (List.mem_filter.mp (List.mem_filter.mp used).1).1)⟩
  · rintro ⟨one,two,still⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro t ht
    by_cases same : t = r
    · simpa [same] using one
    by_cases same' : t = d
    · simpa [same'] using two
    exact (CNF.eval_eq_true_iff ..).mp still t (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨ht,by simp [same]⟩,by simp [same']⟩)

theorem absorb_sat {s : State} {h : Hit} (found : select s = some h) :
    Satisfiable (absorb s h) ↔ Satisfiable s := by
  have ⟨hr,hd,hit⟩ := select_spec found
  let f := Peel.remove (Peel.remove s.2 h.1) h.2.1
  change Satisfiable (h.2.2 :: s.1,Peel.close (h.2.2 :: s.1,f)) ↔ Satisfiable s
  rw [Peel.close_sat (h.2.2 :: s.1,f)]
  apply exists_congr
  intro a
  have equiv := replace_exact hit a
  have split : AffineSystem.Holds (h.2.2 :: s.1) a ↔ h.2.2.Holds a ∧ s.1.Holds a := by
    simp only [AffineSystem.Holds,List.forall_mem_cons]
  change (AffineSystem.Holds (h.2.2 :: s.1) a ∧ f.eval a = true) ↔
    s.1.Holds a ∧ s.2.eval a = true
  rw [split,cut_exact hr hd]
  exact ⟨fun ⟨⟨eq,base⟩,rest⟩ => ⟨base,(equiv base).mp eq |>.1,(equiv base).mp eq |>.2,rest⟩,
    fun ⟨base,one,two,rest⟩ => ⟨⟨(equiv base).mpr ⟨one,two⟩,base⟩,rest⟩⟩

theorem step_sat (s : State) : Satisfiable (step s) ↔ Satisfiable s := by
  cases found : select s with
  | none => simp [step,found]
  | some h => simpa [step,found] using absorb_sat found

theorem absorb_sublist (s : State) (h : Hit) : (absorb s h).2.Sublist s.2 :=
  (Peel.close_sublist _).trans (List.filter_sublist.trans List.filter_sublist)

theorem step_sublist (s : State) : (step s).2.Sublist s.2 := by
  cases found : select s with
  | none => simp [step,found]
  | some h => simpa [step,found] using absorb_sublist s h

private theorem step_shrinks {s : State} {h : Hit} (hit : select s = some h) :
    (step s).2.length < s.2.length := by
  have gone : (Peel.remove s.2 h.1).length < s.2.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨h.1,(select_spec hit).1,by simp⟩
  have fewer : (absorb s h).2.Sublist (Peel.remove s.2 h.1) :=
    (Peel.close_sublist _).trans List.filter_sublist
  simpa [step,hit] using (fewer.length_le.trans_lt gone)

theorem close_stable (s : State) : select (close s) = none := by
  have stop (n : Nat) (t : State) (bound : t.2.length ≤ n) : select ((step^[n]) t) = none := by
    induction n generalizing t with
    | zero =>
      have empty : t.2 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
      simp [select,empty]
    | succ n ih =>
      cases hit : select t with
      | none =>
        have fixed : step t = t := by simp [step,hit]
        rw [Function.iterate_fixed fixed,hit]
      | some h =>
        rw [Function.iterate_succ_apply]
        exact ih _ (by have less := step_shrinks hit; omega)
  exact stop s.2.length s le_rfl

theorem no_remaining_pair_equation (s : State) {r d : Clause Nat}
    (hr : r ∈ (close s).2) (hd : d ∈ (close s).2)
    (small₁ : r.length ≤ 2) (small₂ : d.length ≤ 2) :
    ¬ ∃ e : Eqn, ∀ a, (close s).1.Holds a → (e.Holds a ↔ r.eval a = true ∧ d.eval a = true) := by
  have noFirst := List.findSome?_eq_none_iff.mp (close_stable s) r hr
  have noSecond : ((close s).2.findSome? (offer (close s) r)) = none := by
    simpa only [probe,Option.map_eq_none_iff] using noFirst
  have no := List.findSome?_eq_none_iff.mp noSecond d hd
  have failed : replace ((close s).1,(r,d)) = none := by
    simpa only [offer,Option.map_eq_none_iff] using no
  intro exists_
  have yes := (replace_complete (q := ((close s).1,(r,d))) small₁ small₂).mpr exists_
  simp [failed] at yes

theorem close_sat (s : State) : Satisfiable (close s) ↔ Satisfiable s := by
  have answer (n : Nat) : Satisfiable ((step^[n]) s) ↔ Satisfiable s := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_sat,ih]
  exact answer _

def attempt (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then JointHull.decidePrepared (close (Peel.afterProjection s)) else none

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  unfold attempt at hit
  split at hit
  · rename_i yes
    have thin : Thin s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp yes r used)
    exact (JointHull.decide_prepared_exact hit).trans ((close_sat _).trans (Peel.after_projection_sat thin))
  · contradiction

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation

