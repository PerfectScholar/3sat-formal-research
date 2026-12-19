import ResidualBinarySaturationIncrementalGraph

/-! A cached implication table decides any list of pins by checking the
forward cones of the pinned literals for complementary values. -/
namespace CanonicalResidual.LocalBinary.Incremental

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Rows path conflict Oracle)

set_option maxHeartbeats 900000

theorem pins_extend_iff {f : CNF Nat} (width : Binary f) (pins : Clause Nat) :
    (∃ a : Nat → Bool, f.eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2) ↔
      f.Satisfiable ∧ ∀ l ∈ pins, ∀ r ∈ pins, ¬ Relation.ReflTransGen f.Implies l r.negate := by
  classical
  constructor
  · rintro ⟨a,model,fits⟩
    refine ⟨⟨a,model⟩,fun l hl r hr bad => ?_⟩
    exact ((holds_negate a r).mp (CNF.eval_of_reach model bad (fits l hl))) (fits r hr)
  · rintro ⟨⟨base,model⟩,safe⟩
    let keep (x : Lit) := ∃ l ∈ pins, Relation.ReflTransGen f.Implies l x
    have closed {x y : Lit} (hx : keep x) (arc : f.Implies x y) : keep y := by
      obtain ⟨l,hl,trace⟩ := hx
      exact ⟨l,hl,trace.tail arc⟩
    have consistent {x : Lit} (a : keep x) (b : keep x.negate) : False := by
      obtain ⟨l,hl,first⟩ := a
      obtain ⟨r,hr,second⟩ := b
      have back := CNF.reach_negate second
      rw [flip_flip] at back
      exact safe l hl r hr (first.trans back)
    let a (v : Nat) := if keep (v,true) then true else if keep (v,false) then false else base v
    have forced (x : Lit) (hx : keep x) : a x.1 = x.2 := by
      rcases x with ⟨v,b⟩
      cases b
      · have notOther : ¬ keep (v,true) := fun h => consistent hx h
        simp [a,hx,notOther]
      · simp [a,hx]
    have unchanged (x : Lit) (no : ¬ keep x.negate) (before : base x.1 = x.2) : a x.1 = x.2 := by
      by_cases h : keep x
      · exact forced x h
      · rcases x with ⟨v,b⟩
        cases b <;> simp_all [a,Std.Sat.Literal.negate]
    refine ⟨a,?_,fun l hl => forced l ⟨l,hl,.refl⟩⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨m,hm,works⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c hc)
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases hit : keep m.negate
    · have small := width c hc
      have partner : ∃ u ∈ c, ∀ x ∈ c, x = m ∨ x = u := by
        rcases c with _ | ⟨u, _ | ⟨v, _ | ⟨w,rest⟩⟩⟩
        · simp at hm
        · obtain rfl := List.mem_singleton.mp hm
          exact ⟨m,by simp,by simp⟩
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with rfl | rfl
          · exact ⟨v,by simp,by simp⟩
          · exact ⟨u,by simp,by simp [or_comm]⟩
        · simp at small
      obtain ⟨u,hu,all⟩ := partner
      have arc : f.Implies m.negate u :=
        ⟨c,hc,by rwa [flip_flip],hu,by simpa only [flip_flip] using all⟩
      exact ⟨u,hu,forced u (closed hit arc)⟩
    · exact ⟨m,hm,unchanged m hit works⟩

def Valid (o : Oracle) (f : CNF Nat) : Prop :=
  Records o.2 f.Implies ∧ (o.1 = true ↔ ¬ f.Satisfiable)

theorem conflict_from_records {f : CNF Nat} (width : Binary f) {rows : Rows}
    (known : Records rows f.Implies) : conflict f rows = true ↔ ¬ f.Satisfiable := by
  rw [CNF.not_satisfiable_iff_of_width_le_two width]
  unfold Records at known
  simp only [conflict,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,known]
  apply or_congr_right
  constructor
  · exact fun ⟨v,_,a,b⟩ => ⟨v,a,b⟩
  · rintro ⟨v,a,b⟩
    refine ⟨v,CNF.mem_distinctVars.mpr ?_,a,b⟩
    rcases a.cases_head with impossible | ⟨m,edge,_⟩
    · cases impossible
    · obtain ⟨c,hc,hv,_,_⟩ := edge
      exact CNF.mem_vars.mpr ⟨c,hc,false,hv⟩

def compatible (o : Oracle) (pins : Clause Nat) : Bool :=
  !o.1 && pins.all (fun l => pins.all fun r => !(path o.2 l r.negate))

theorem compatible_exact {f : CNF Nat} (width : Binary f) {o : Oracle} (known : Valid o f)
    (pins : Clause Nat) :
    compatible o pins = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ ∀ l ∈ pins,a l.1 = l.2 := by
  rw [pins_extend_iff width pins]
  simp only [compatible,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
  exact and_congr
    (Bool.eq_false_iff.trans ((not_congr known.2).trans not_not))
    (forall₂_congr fun l _ => forall₂_congr fun r _ => Bool.eq_false_iff.trans (not_congr (known.1 l r.negate)))

def tryCached (o : Oracle) : Clause Nat → Option (Clause Nat)
  | [a,b,c] =>
    if compatible o [a.negate,b.negate,c] then
      if compatible o [a.negate,c.negate,b] then
        if compatible o [b.negate,c.negate,a] then none else some [b,c]
      else some [a,c]
    else some [a,b]
  | _ => none

private theorem probe_same {f : CNF Nat} (width : Binary f) {o : Oracle} (known : Valid o f)
    (a b c : Lit) : compatible o [a.negate,b.negate,c] = LocalBinary.probe f a b c := by
  apply Bool.eq_iff_iff.mpr
  rw [compatible_exact width known,LocalBinary.probe_iff width]
  apply exists_congr
  intro x
  have fact (l : Lit) : Literal.eval x l = false ↔ ¬ x l.1 = l.2 :=
    Bool.eq_false_iff.trans (not_congr (Literal.eval_eq_true_iff x l))
  simp [holds_negate,Literal.eval_eq_true_iff,fact]

theorem tryCached_exact {f : CNF Nat} (width : Binary f) {o : Oracle} (known : Valid o f) (r : Clause Nat) :
    tryCached o r = LocalBinary.tryRow f r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> try rfl
  simp only [tryCached,LocalBinary.tryRow,LocalBinary.shorten,probe_same width known]

#print axioms pins_extend_iff
#print axioms compatible_exact
#print axioms tryCached_exact

end CanonicalResidual.LocalBinary.Incremental
