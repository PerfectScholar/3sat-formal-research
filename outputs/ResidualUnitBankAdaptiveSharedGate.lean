import ResidualUnitBankAdaptiveSymbolicBlockNative

/-! Reuse one eliminated name as a selector for the same two literals in
all wide clauses. A block of at least two names still shrinks the state. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate

open Cslib.Logic.PL
open TwoTerminal (Names)

set_option maxHeartbeats 1500000

abbrev Lit := Literal Nat
abbrev Pair := Lit × Lit
abbrev Offer := Names × CNF Nat

def wideRows (f : CNF Nat) : CNF Nat := f.filter fun r => decide (3 < r.length)

def sharedPair (f : CNF Nat) (p : Pair) : Bool :=
  (p.1.1 != p.2.1) && (wideRows f).all (fun r => r.contains p.1 && r.contains p.2)

def candidates (f : CNF Nat) : List Pair :=
  let r := (wideRows f).headD []
  r.flatMap fun l => r.map fun k => (l,k)

def choosePair (f : CNF Nat) : Option Pair := (candidates f).find? (sharedPair f)

def Supports (f : CNF Nat) (p : Pair) : Prop :=
  p.1.1 ≠ p.2.1 ∧ (wideRows f) ≠ [] ∧ ∀ r ∈ f,3 < r.length → p.1 ∈ r ∧ p.2 ∈ r

private theorem wide_mem {f : CNF Nat} {r : Clause Nat} :
    r ∈ wideRows f ↔ r ∈ f ∧ 3 < r.length := by simp [wideRows]

private theorem pair_test {f : CNF Nat} {p : Pair} :
    sharedPair f p = true ↔
      p.1.1 ≠ p.2.1 ∧ ∀ r ∈ f,3 < r.length → p.1 ∈ r ∧ p.2 ∈ r := by
  simp only [sharedPair,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨d,all⟩ => ⟨d,fun r hr h => all r (wide_mem.mpr ⟨hr,h⟩)⟩,
    fun ⟨d,all⟩ => ⟨d,fun r hr => all r (wide_mem.mp hr).1 (wide_mem.mp hr).2⟩⟩

theorem choose_pair_sound {f : CNF Nat} {p : Pair} (got : choosePair f = some p) : Supports f p := by
  have positive : wideRows f ≠ [] := by
    intro eq
    simp [choosePair,candidates,eq] at got
  obtain ⟨diff,all⟩ := pair_test.mp (List.find?_some (p := sharedPair f) got)
  exact ⟨diff,positive,all⟩

theorem choose_pair_none_iff (f : CNF Nat) : choosePair f = none ↔ ¬ ∃ p,Supports f p := by
  constructor
  · intro no
    rintro ⟨p,diff,positive,all⟩
    have there : p ∈ candidates f := by
      cases h : wideRows f with
      | nil => exact (positive h).elim
      | cons r tail =>
        have hr : r ∈ wideRows f := by simp [h]
        have both := all r (wide_mem.mp hr).1 (wide_mem.mp hr).2
        have listed : p ∈ r.flatMap (fun l => r.map (fun k => (l,k))) :=
          List.mem_flatMap.mpr ⟨p.1,both.1,List.mem_map.mpr ⟨p.2,both.2,Prod.eta p⟩⟩
        simpa [candidates,h] using listed
    exact (List.find?_eq_none.mp no p there) (pair_test.mpr ⟨diff,all⟩)
  · intro no
    cases h : choosePair f with
    | none => rfl
    | some p => exact (no ⟨p,choose_pair_sound h⟩).elim

def guard (z : Nat) (p : Pair) : Clause Nat := [(z,false),p.1,p.2]

def tailRow (p : Pair) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => l != p.1 && l != p.2

def shrink (z : Nat) (p : Pair) (r : Clause Nat) : Clause Nat :=
  if WidthThreeProjection.short r then r else (z,true) :: tailRow p r

def pack (f : CNF Nat) (z : Nat) (p : Pair) : CNF Nat := (guard z p :: f.map (shrink z p)).dedup

private theorem tail_mem {p : Pair} {r : Clause Nat} {l : Lit} :
    l ∈ tailRow p r ↔ l ∈ r ∧ l ≠ p.1 ∧ l ≠ p.2 := by
  simp [tailRow,Bool.and_eq_true,bne_iff_ne]

private theorem tail_size {p : Pair} {r : Clause Nat} (diff : p.1 ≠ p.2)
    (left : p.1 ∈ r) (right : p.2 ∈ r) (width : r.length ≤ 4) : (tailRow p r).length ≤ 2 := by
  let test := fun l : Lit => l != p.1 && l != p.2
  let taken := r.filter (fun l => !test l)
  have some : [p.1,p.2] ⊆ taken := by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> simp [taken,test,left,right]
  have unique : [p.1,p.2].Nodup := by simp [diff]
  have count : 2 ≤ taken.length := unique.length_le_of_subset some
  have split : (tailRow p r).length + taken.length = r.length := by
    change (r.filter test).length + (r.filter (fun l => !test l)).length = r.length
    have eq : (fun l => decide (¬ test l = true)) = (fun l => !test l) := by
      have bit : ∀ b : Bool, decide (¬ b = true) = !b := by decide
      exact funext (fun l => bit (test l))
    simpa only [List.countP_eq_length_filter,eq] using (List.length_eq_countP_add_countP test (l := r)).symm
  omega

private theorem pair_literals {f : CNF Nat} {p : Pair} (fit : Supports f p) :
    p.1 ∈ f.flatten ∧ p.2 ∈ f.flatten := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ fit.2.1
  obtain ⟨used,big⟩ := wide_mem.mp hr
  obtain ⟨left,right⟩ := fit.2.2 r used big
  exact ⟨List.mem_flatten.mpr ⟨r,used,left⟩,List.mem_flatten.mpr ⟨r,used,right⟩⟩

theorem pack_width {f : CNF Nat} {p : Pair} {z : Nat} (width : ∀ r ∈ f,r.length ≤ 4) (fit : Supports f p) :
    ∀ r ∈ pack f z p,r.length ≤ 3 := by
  intro r hr
  have listed := List.mem_dedup.mp hr
  rcases List.mem_cons.mp listed with rfl | tail
  · exact le_rfl
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp tail
    by_cases small : q.length ≤ 3
    · simp [shrink,WidthThreeProjection.short,small]
    · obtain ⟨left,right⟩ := fit.2.2 q hq (Nat.lt_of_not_ge small)
      have diff : p.1 ≠ p.2 := fun eq => fit.1 (congrArg Prod.fst eq)
      have rest := tail_size diff left right (width q hq)
      have h : WidthThreeProjection.short q = false := by simp [WidthThreeProjection.short,small]
      simp only [shrink,h,Bool.false_eq_true,ite_false,List.length_cons]
      omega

theorem pack_rows (f : CNF Nat) (z : Nat) (p : Pair) : (pack f z p).length ≤ f.length + 1 :=
  (List.dedup_sublist _).length_le.trans_eq (by simp)

theorem pack_names {f : CNF Nat} {z : Nat} {p : Pair} (fit : Supports f p)
    {v : Nat} (used : v ∈ (pack f z p).distinctVars) : v ∈ f.distinctVars ∨ v = z := by
  have orig {l : Lit} (found : l ∈ f.flatten) : l.1 ∈ f.distinctVars := by
    obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp found
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  rcases List.mem_cons.mp (List.mem_dedup.mp hr) with rfl | inMap
  · simp only [guard,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with id | id | id
    · exact Or.inr (congrArg Prod.fst id)
    · have eq : v = p.1.1 := congrArg Prod.fst id
      exact Or.inl (by rw [eq]; exact orig (pair_literals fit).1)
    · have eq : v = p.2.1 := congrArg Prod.fst id
      exact Or.inl (by rw [eq]; exact orig (pair_literals fit).2)
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inMap
    by_cases check : WidthThreeProjection.short q = true
    · have old : (v,b) ∈ q := by simpa [shrink,check] using hl
      exact Or.inl (orig (List.mem_flatten.mpr ⟨q,hq,old⟩))
    · have seen : (v,b) ∈ (z,true) :: tailRow p q := by simpa [shrink,check] using hl
      rcases List.mem_cons.mp seen with id | old
      · exact Or.inr (congrArg Prod.fst id)
      · exact Or.inl (orig (List.mem_flatten.mpr ⟨q,hq,(tail_mem.mp old).1⟩))

private theorem fresh_literal {f : CNF Nat} {z : Nat} {l : Lit} (fresh : z ∉ f.vars)
    (seen : l ∈ f.flatten) : l.1 ≠ z := by
  intro eq
  obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp seen
  exact fresh (eq ▸ CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

private theorem guard_value {z : Nat} {p : Pair} (a : Nat → Bool) (b : Bool)
    (left : p.1.1 ≠ z) (right : p.2.1 ≠ z) :
    (guard z p).eval (Function.update a z b) = true ↔
      b = false ∨ a p.1.1 = p.1.2 ∨ a p.2.1 = p.2.2 := by
  cases b <;> simp [guard,Clause.eval_cons,Clause.eval_nil,Literal.eval,Function.update_of_ne left,
    Function.update_of_ne right,Bool.or_eq_true]

theorem pack_exact {f : CNF Nat} {z : Nat} {p : Pair} (fit : Supports f p) (fresh : z ∉ f.vars)
    (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Bool,(pack f z p).eval (Function.update a z b) = true := by
  obtain ⟨lIn,kIn⟩ := pair_literals fit
  have leftAway := fresh_literal fresh lIn
  have rightAway := fresh_literal fresh kIn
  have rowAway (r : Clause Nat) (hr : r ∈ f) (l : Lit) (hl : l ∈ r) : l.1 ≠ z :=
    fresh_literal fresh (List.mem_flatten.mpr ⟨r,hr,hl⟩)
  constructor
  · intro model
    let b := p.1.eval a || p.2.eval a
    have gateOk := (guard_value a b leftAway rightAway).mpr (by
      cases h : b
      · exact Or.inl rfl
      · rcases Bool.or_eq_true_iff.mp (show (p.1.eval a || p.2.eval a) = true from h) with l | r
        · exact Or.inr (Or.inl ((Literal.eval_eq_true_iff ..).mp l))
        · exact Or.inr (Or.inr ((Literal.eval_eq_true_iff ..).mp r)))
    refine ⟨b,?_⟩
    rw [pack,WidthThreeProjection.dedup_eval,CNF.eval_cons,Bool.and_eq_true]
    refine ⟨gateOk,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro q seen
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
    obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
    by_cases small : WidthThreeProjection.short r = true
    · simpa [shrink,small] using
        (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Function.update_of_ne (rowAway r hr l hl) b a).trans ok⟩
    · simp only [shrink,small,Bool.false_eq_true,ite_false]
      apply (Clause.eval_eq_true_iff ..).mpr
      by_cases member : l = p.1 ∨ l = p.2
      · have yes : b = true := by
          rcases member with rfl | rfl
          · exact Bool.or_eq_true_iff.mpr (Or.inl ((Literal.eval_eq_true_iff ..).mpr ok))
          · exact Bool.or_eq_true_iff.mpr (Or.inr ((Literal.eval_eq_true_iff ..).mpr ok))
        exact ⟨(z,true),List.mem_cons_self,by simpa using yes⟩
      · have exclude := not_or.mp member
        exact ⟨l,List.mem_cons_of_mem _ (tail_mem.mpr ⟨hl,exclude.1,exclude.2⟩),
          (Function.update_of_ne (rowAway r hr l hl) b a).trans ok⟩
  · rintro ⟨b,model⟩
    rw [pack,WidthThreeProjection.dedup_eval,CNF.eval_cons,Bool.and_eq_true] at model
    have gateOk := (guard_value a b leftAway rightAway).mp model.1
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have shortened := (CNF.eval_eq_true_iff ..).mp model.2 _ (List.mem_map_of_mem hr)
    by_cases small : WidthThreeProjection.short r = true
    · have whole : r.eval (Function.update a z b) = true := by simpa [shrink,small] using shortened
      obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp whole
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Function.update_of_ne (rowAway r hr l hl) b a).symm.trans truth⟩
    · have big : 3 < r.length := Nat.lt_of_not_ge (fun w => small (decide_eq_true w))
      have packedRow : Clause.eval (Function.update a z b) ((z,true)::tailRow p r) = true := by
        simpa [shrink,small] using shortened
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp packedRow
      rcases List.mem_cons.mp hl with rfl | tail
      · have trueBit : b = true := by simpa using yes
        obtain ⟨lp,rp⟩ := fit.2.2 r hr big
        rcases gateOk with off | first | second
        · simp [trueBit] at off
        · exact (Clause.eval_eq_true_iff ..).mpr ⟨p.1,lp,first⟩
        · exact (Clause.eval_eq_true_iff ..).mpr ⟨p.2,rp,second⟩
      · have old := (tail_mem.mp tail).1
        exact (Clause.eval_eq_true_iff ..).mpr
          ⟨l,old,(Function.update_of_ne (rowAway r hr l old) b a).symm.trans yes⟩

theorem pack_sat {f : CNF Nat} {z : Nat} {p : Pair} (fit : Supports f p) (fresh : z ∉ f.vars) :
    (pack f z p).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(pack_exact fit fresh a).mpr ⟨a z,by simpa only [Function.update_eq_self] using ha⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,h⟩ := (pack_exact fit fresh a).mp ha
    exact ⟨Function.update a z b,h⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate
