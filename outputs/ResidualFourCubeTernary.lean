import ResidualFourCubeNative
import ResidualThreeLiteralClosureNative

/-! A width-three obstruction for a union of four conjunctions of literals. -/
namespace CanonicalResidual.FourCube.Ternary

open Cslib.Logic.PL
open BoundaryStates (Fits)

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

abbrev Lit := Literal Nat

def thinMasks : List Mask :=
  [zero,(true,false,false,false),(false,true,false,false),(false,false,true,false),(false,false,false,true)]

def thin (m : Mask) : Bool := thinMasks.contains m

def weight (m : Mask) : Nat := m.1.toNat + m.2.1.toNat + m.2.2.1.toNat + m.2.2.2.toNat

theorem thin_exact (m : Mask) : thin m = true ↔ weight m ≤ 1 := by
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem weight_join (x y : Mask) : weight (join x y) ≤ weight x + weight y := by
  have bit (a b : Bool) : (a || b).toNat ≤ a.toNat + b.toNat := by
    cases a <;> cases b <;> decide
  have h₁ := bit x.1 y.1
  have h₂ := bit x.2.1 y.2.1
  have h₃ := bit x.2.2.1 y.2.2.1
  have h₄ := bit x.2.2.2 y.2.2.2
  simp only [weight,join]
  omega

def admits (q : Quad) (v : Nat) (b : Bool) : Bool := thin (mask q v b)

def obstruction (q : Quad) : Bool :=
  (terms q).all (fun t => !conflict t) &&
    (run ((names q).map (allowedColumn q (admits q)))).contains full

theorem obstruction_exact (q : Quad) : obstruction q = true ↔
    (∀ t ∈ terms q, conflict t = false) ∧
      ∃ a : Nat → Bool, (∀ v ∈ names q, thin (mask q v (a v)) = true) ∧ ¬ Models q a := by
  have nd : (names q).Nodup := CNF.nodup_distinctVars (terms q)
  rw [obstruction,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,run_exact,
    walk_assign q (admits q) nd]
  simp only [Bool.not_eq_true',admits,zero_join,eq_comm (a := full),failure_exact]

private theorem find_false_lit {t : Term} {a : Nat → Bool} (fails : ¬ Fits a t) :
    ∃ l ∈ t, a l.1 ≠ l.2 := by
  by_contra none
  exact fails fun l hl => Classical.not_not.mp (fun h => none ⟨l,hl,h⟩)

private theorem hit_all {q : Quad} {a : Nat → Bool} {ts : List Term}
    (source : ts ⊆ terms q) (no : ¬ Models q a) :
    ∃ r : Clause Nat, r.length ≤ ts.length ∧
      (∀ l ∈ r, (∃ t ∈ terms q, l ∈ t) ∧ a l.1 ≠ l.2) ∧
      (∀ t ∈ ts, ∃ l ∈ r, l ∈ t) := by
  induction ts with
  | nil => exact ⟨[],by simp⟩
  | cons t ts ih =>
    have used := source List.mem_cons_self
    obtain ⟨l,hl,off⟩ := find_false_lit (fun fit => no ⟨t,used,fit⟩)
    obtain ⟨r,small,lit,hits⟩ := ih (fun _ h => source (List.mem_cons_of_mem _ h))
    refine ⟨l::r,by simpa only [List.length_cons,Nat.add_le_add_iff_right] using small,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | later
      · exact ⟨⟨t,used,hl⟩,off⟩
      · exact lit b later
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | later
      · exact ⟨l,List.mem_cons_self,hl⟩
      · obtain ⟨m,hm,ms⟩ := hits s later
        exact ⟨m,List.mem_cons_of_mem _ hm,ms⟩

private def litMask (q : Quad) (l : Lit) : Mask := mask q l.1 (!l.2)

private theorem litMask_bits (q : Quad) (l : Lit) : litMask q l =
    (q.1.contains l,q.2.1.contains l,q.2.2.1.contains l,q.2.2.2.contains l) := by
  rcases l with ⟨n,b⟩
  simp only [litMask,mask,rejects,Bool.not_not]

private theorem count_lit (q : Quad) (l : Lit) :
    (terms q).countP (fun t => t.contains l) = weight (litMask q l) := by
  rw [litMask_bits]
  simp [terms,List.countP_cons,weight,Bool.toNat,Nat.add_comm,Nat.add_left_comm]

private theorem forced_short {q : Quad} {a : Nat → Bool}
    (excludes : (∀ t ∈ terms q, conflict t = false) → ¬ (∀ v ∈ names q, thin (mask q v (a v)) = true))
    (no : ¬ Models q a) :
    ∃ r : Clause Nat, r.length ≤ 3 ∧
      (∀ l ∈ r, (∃ t ∈ terms q, l ∈ t) ∧ a l.1 ≠ l.2) ∧
      ∀ t ∈ terms q, conflict t = false → ∃ l ∈ r, l ∈ t := by
  classical
  by_cases dead : ∃ t ∈ terms q, conflict t = true
  · let live := (terms q).filter fun t => !conflict t
    have small : live.length ≤ 3 := by
      obtain ⟨t,ht,off⟩ := dead
      have lt : (terms q).countP (fun t => !conflict t) < (terms q).length :=
        List.countP_lt_length_iff.mpr ⟨t,ht,by simp [off]⟩
      rw [List.countP_eq_length_filter] at lt
      change live.length < 4 at lt
      omega
    obtain ⟨r,len,lits,covers⟩ := hit_all (fun _ h => (List.mem_filter.mp h).1 :
      live ⊆ terms q) no
    exact ⟨r,len.trans small,lits,fun t ht on => covers t (List.mem_filter.mpr ⟨ht,by simp [on]⟩)⟩
  · have live : ∀ t ∈ terms q, conflict t = false := by
      intro t ht
      exact Bool.eq_false_iff.mpr (fun on => dead ⟨t,ht,on⟩)
    have fat : ∃ v ∈ names q, thin (mask q v (a v)) = false := by
      by_contra none
      have all (v : Nat) (hv : v ∈ names q) : thin (mask q v (a v)) = true := by
        cases eq : thin (mask q v (a v))
        · exact (none ⟨v,hv,eq⟩).elim
        · rfl
      exact excludes live all
    obtain ⟨v,hv,fat⟩ := fat
    let l : Lit := (v,!a v)
    have mEq : litMask q l = mask q v (a v) := by simp [l,litMask]
    have heavy : 1 < weight (litMask q l) := by
      rw [mEq]
      exact Nat.lt_of_not_ge (fun le => Bool.false_ne_true (fat.symm.trans ((thin_exact _).mpr le)))
    have found : ∃ t ∈ terms q, l ∈ t := by
      by_contra absent
      have all : ∀ t ∈ terms q, !(t.contains l) = true := by
        intro t ht
        simp [show l ∉ t from fun hl => absent ⟨t,ht,hl⟩]
      have cnt := (List.countP_eq_length (p := fun t : Term => !(t.contains l))).mpr all
      have split := List.length_eq_countP_add_countP (fun t : Term => t.contains l) (l := terms q)
      have bnot : (fun t : Term => decide (¬ t.contains l = true)) = (fun t => !t.contains l) := by
        funext t
        cases t.contains l <;> rfl
      rw [bnot,cnt,count_lit] at split
      omega
    let todo := (terms q).filter fun t => !t.contains l
    have size : todo.length ≤ 2 := by
      have split := List.length_eq_countP_add_countP (fun t : Term => t.contains l) (l := terms q)
      rw [count_lit,List.countP_eq_length_filter] at split
      change 4 = weight (litMask q l) + todo.length at split
      omega
    obtain ⟨r,len,lits,covers⟩ := hit_all (fun _ h => (List.mem_filter.mp h).1 :
      todo ⊆ terms q) no
    refine ⟨l::r,by simp only [List.length_cons]; omega,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | later
      · exact ⟨found,by change a v ≠ !a v; cases a v <;> decide⟩
      · exact lits b later
    · intro t ht _
      by_cases seen : l ∈ t
      · exact ⟨l,List.mem_cons_self,seen⟩
      · obtain ⟨m,hm,hit⟩ := covers t (List.mem_filter.mpr ⟨ht,by simp [seen]⟩)
        exact ⟨m,List.mem_cons_of_mem _ hm,hit⟩

private def rowMask (q : Quad) (r : Clause Nat) : Mask :=
  r.foldr (fun l s => join (litMask q l) s) zero

private theorem rowMask_spec (q : Quad) (r : Clause Nat) : rowMask q r =
    (r.any q.1.contains,r.any q.2.1.contains,r.any q.2.2.1.contains,r.any q.2.2.2.contains) := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    change join (litMask q l) (rowMask q ls) = _
    rw [ih,litMask_bits]
    rfl

private theorem rowMask_bound (q : Quad) (r : Clause Nat) (short : ∀ l ∈ r, weight (litMask q l) ≤ 1) :
    weight (rowMask q r) ≤ r.length := by
  induction r with
  | nil => change 0 ≤ 0; exact Nat.le_refl _
  | cons l ls ih =>
    have next := ih (fun _ h => short _ (List.mem_cons_of_mem _ h))
    have joined := weight_join (litMask q l) (rowMask q ls)
    have one := short l List.mem_cons_self
    change weight (join (litMask q l) (rowMask q ls)) ≤ ls.length+1
    omega

private theorem hitting_full (q : Quad) (r : Clause Nat)
    (hits : ∀ t ∈ terms q, ∃ l ∈ r,l ∈ t) : rowMask q r = full := by
  have put (t : Term) (ht : t ∈ terms q) : r.any t.contains = true := by
    obtain ⟨l,hl,hit⟩ := hits t ht
    exact List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr hit⟩
  rw [rowMask_spec,put q.1 (by simp [terms]),put q.2.1 (by simp [terms]),
    put q.2.2.1 (by simp [terms]),put q.2.2.2 (by simp [terms])]
  rfl

private theorem entails_hits {t : Term} {r : Clause Nat} {a : Nat → Bool}
    (live : conflict t = false) (off : r.eval a = false)
    (forces : ∀ b : Nat → Bool, Fits b t → r.eval b = true) : ∃ l ∈ r, l ∈ t := by
  classical
  by_contra none
  have has : ∃ b : Nat → Bool, Fits b t := by
    by_contra nope
    rw [← conflict_exact] at nope
    rw [live] at nope
    contradiction
  obtain ⟨b,fit⟩ := has
  let c (v : Nat) := if v ∈ r.map Prod.fst then a v else b v
  have model : Fits c t := by
    intro l hl
    by_cases used : l.1 ∈ r.map Prod.fst
    · obtain ⟨m,hm,eq⟩ := List.mem_map.mp used
      have miss : a m.1 ≠ m.2 := fun on => by
        have yes := (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,on⟩
        rw [off] at yes
        contradiction
      have agrees : a l.1 = l.2 := by
        by_contra disagree
        have eqLit : m = l := Prod.ext eq
          (((Bool.eq_not_of_ne miss.symm).trans (congrArg (fun v => !(a v)) eq)).trans
            (Bool.eq_not_of_ne (Ne.symm (show a l.1 ≠ l.2 from disagree))).symm)
        exact none ⟨m,hm,eqLit.symm ▸ hl⟩
      simpa only [c,ite_eq_left used] using agrees
    · simpa only [c,ite_eq_right used] using fit l hl
  obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp (forces c model)
  have seen : l.1 ∈ r.map Prod.fst := List.mem_map_of_mem hl
  have now : c l.1 = a l.1 := by
    change (if l.1 ∈ r.map Prod.fst then a l.1 else b l.1) = a l.1
    rw [ite_eq_left seen]
  have wrong : r.eval a = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,now.symm.trans hit⟩
  rw [off] at wrong
  contradiction

theorem thin_short_misses {q : Quad} {a : Nat → Bool} {r : Clause Nat}
    (allowed : ∀ v ∈ names q, thin (mask q v (a v)) = true)
    (off : r.eval a = false) (width : r.length ≤ 3) :
    ¬ ∀ t ∈ terms q, ∃ l ∈ r,l ∈ t := by
  intro hits
  have thinRow (l : Lit) (hl : l ∈ r) : weight (litMask q l) ≤ 1 := by
    by_cases used : l.1 ∈ names q
    · have mis : a l.1 ≠ l.2 := fun hit => by
        have yes := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,hit⟩
        rw [off] at yes
        contradiction
      rw [litMask,← Bool.eq_not_of_ne mis]
      exact (thin_exact _).mp (allowed _ used)
    · have absent (t : Term) (ht : t ∈ terms q) : t.contains l = false := by
        apply Bool.eq_false_iff.mpr
        exact fun seen => used (name_mem ht (List.contains_iff_mem.mp seen))
      rw [litMask_bits,absent q.1 (by simp [terms]),absent q.2.1 (by simp [terms]),
        absent q.2.2.1 (by simp [terms]),absent q.2.2.2 (by simp [terms])]
      decide
  have upper := (rowMask_bound q r thinRow).trans width
  rw [hitting_full q r hits] at upper
  exact (by decide : ¬ weight full ≤ 3) upper

theorem obstruction_no_ternary {q : Quad} (obstructed : obstruction q = true)
    (g : CNF Nat) (width : ∀ r ∈ g, r.length ≤ 3) :
    ¬ ∀ a, g.eval a = true ↔ Models q a := by
  intro represents
  obtain ⟨live,a,allowed,none⟩ := (obstruction_exact q).mp obstructed
  have every : g.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases state : r.eval a
    case true => rfl
    case false =>
      have hits (t : Term) (ht : t ∈ terms q) : ∃ l ∈ r, l ∈ t :=
        entails_hits (live t ht) state
          (fun b fit => (CNF.eval_eq_true_iff ..).mp ((represents b).mpr ⟨t,ht,fit⟩) r hr)
      exact (thin_short_misses allowed state (width r hr) hits).elim
  exact none ((represents a).mp every)

def summary (q : Quad) : CNF Nat :=
  (ThreeLiteralClosure.catalog (ThreeLiteralClosure.alphabet (terms q))).filter
    fun r => (terms q).all fun t => entails t r

theorem summary_width (q : Quad) : ∀ r ∈ summary q, r.length ≤ 3 :=
  fun _ h => ThreeLiteralClosure.catalog_wide_bound (List.nodup_dedup _) (List.mem_filter.mp h).1

theorem summary_exact_on {q : Quad} (a : Nat → Bool)
    (excludes : ¬ Models q a → (∀ t ∈ terms q, conflict t = false) →
      ¬ (∀ v ∈ names q, thin (mask q v (a v)) = true)) :
    (summary q).eval a = true ↔ Models q a := by
  constructor
  · intro model
    by_contra no
    obtain ⟨r,short,letters,hits⟩ := forced_short (excludes no) no
    let alphabet := ThreeLiteralClosure.alphabet (terms q)
    have scope : r ⊆ alphabet := fun l hl =>
      let ⟨⟨t,ht,hit⟩,_⟩ := letters l hl
      List.mem_dedup.mpr (List.mem_flatten.mpr ⟨t,ht,hit⟩)
    let row := ThreeLiteralClosure.ordered alphabet r
    have ins : row ∈ ThreeLiteralClosure.catalog alphabet :=
      List.mem_dedup.mpr (List.mem_map.mpr ⟨r,ThreeLiteralClosure.words_spec.mpr ⟨short,scope⟩,rfl⟩)
    have forced : ∀ t ∈ terms q, entails t row = true := by
      intro t ht
      apply (entails_exact t row).mpr
      intro b fit
      by_cases dead : conflict t = true
      · exact (((conflict_exact t).mp dead) ⟨b,fit⟩).elim
      · obtain ⟨l,hl,lt⟩ := hits t ht (Bool.eq_false_iff.mpr dead)
        exact (Clause.eval_eq_true_iff ..).mpr
          ⟨l,ThreeLiteralClosure.in_ordered.mpr ⟨scope hl,hl⟩,fit l lt⟩
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp model row (List.mem_filter.mpr ⟨ins,List.all_eq_true.mpr forced⟩))
    exact (letters l (ThreeLiteralClosure.in_ordered.mp hl).2).2 hit
  · rintro ⟨t,used,fit⟩
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (entails_exact _ _).mp (List.all_eq_true.mp (List.mem_filter.mp hr).2 t used) a fit)

theorem summary_exact {q : Quad} (good : obstruction q = false) (a : Nat → Bool) :
    (summary q).eval a = true ↔ Models q a :=
  summary_exact_on a (fun no live allowed => Bool.false_ne_true (good.symm.trans
    ((obstruction_exact q).mpr ⟨live,a,allowed,no⟩)))

theorem summary_scope {q : Quad} {v : Nat} (hv : v ∈ (summary q).vars) : v ∈ names q := by
  obtain ⟨r,hr,b,literal⟩ := CNF.mem_vars.mp hv
  have inAlphabet := ThreeLiteralClosure.catalog_scope (List.mem_filter.mp hr).1 literal
  obtain ⟨t,ht,hl⟩ := List.mem_flatten.mp (List.mem_dedup.mp inAlphabet)
  exact name_mem ht hl

def synth (q : Quad) : Option (CNF Nat) := if obstruction q then none else some (summary q)

theorem synth_exact {q : Quad} {g : CNF Nat} (hit : synth q = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ ∀ a, g.eval a = true ↔ Models q a := by
  cases h : obstruction q
  · have eq : summary q = g := by simpa [synth,h] using hit
    rw [← eq]
    exact ⟨summary_width q,summary_exact h⟩
  · simp [synth,h] at hit

theorem decline_no_ternary {q : Quad} (no : synth q = none) (g : CNF Nat)
    (width : ∀ r ∈ g, r.length ≤ 3) : ¬ ∀ a, g.eval a = true ↔ Models q a := by
  cases h : obstruction q
  · simp [synth,h] at no
  · exact obstruction_no_ternary h g width

end CanonicalResidual.FourCube.Ternary
