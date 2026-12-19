import ResidualPrivateXORProjection
import Mathlib.Data.Fintype.BigOperators

/-! A disjunction of independent positive conjunctions needs the entire clause product. -/
namespace CanonicalResidual.PhaseJoin.PrivateXORProjection

open Cslib.Logic.PL
open Cofactor (Assignment)
open scoped BigOperators

def GroupTrue (g : Finset Nat) (a : Assignment) : Prop := ∀ v ∈ g, a v = true

private noncomputable def zeroAt {I : Type} [Fintype I] (p : I → Nat) (v : Nat) : Bool := by
  classical exact decide (∀ i, v ≠ p i)

private theorem literal_of_change {c : Clause Nat} {a : Assignment} {v : Nat}
    (bad : c.eval a ≠ true) (good : c.eval (Function.update a v true) = true) : (v,true) ∈ c := by
  obtain ⟨⟨w,s⟩,member,hit⟩ := (Clause.eval_eq_true_iff ..).mp good
  change Function.update a v true w = s at hit
  by_cases eq : w = v
  · subst w
    simpa [← hit] using member
  · rw [Function.update_of_ne eq] at hit
    exact (bad ((Clause.eval_eq_true_iff ..).mpr ⟨(w,s),member,hit⟩)).elim

theorem product_clause_lower {I : Type} [Fintype I] [DecidableEq I]
    (groups : I → Finset Nat) (g : CNF Nat)
    (separate : ∀ i j, i ≠ j → Disjoint (groups i) (groups j))
    (exact : ∀ a : Assignment, g.eval a = true ↔ ∃ i, GroupTrue (groups i) a) :
    (∏ i, (groups i).card) ≤ g.length := by
  classical
  let patterns := Fintype.piFinset groups
  have index (p : I → Nat) (hp : p ∈ patterns) : ∀ i, p i ∈ groups i := Fintype.mem_piFinset.mp hp
  have no (p : I → Nat) (hp : p ∈ patterns) : g.eval (zeroAt p) ≠ true := by
    intro yes
    obtain ⟨i,all⟩ := (exact _).mp yes
    have must := all (p i) (index p hp i)
    simp only [zeroAt,decide_eq_true_eq] at must
    exact must i rfl
  have witness (p : I → Nat) (hp : p ∈ patterns) : ∃ c ∈ g, c.eval (zeroAt p) ≠ true := by
    have counter := mt (CNF.eval_eq_true_iff (zeroAt p) g).mpr (no p hp)
    obtain ⟨c,hc⟩ := not_forall.mp counter
    exact ⟨c,(not_imp.mp hc).1,(not_imp.mp hc).2⟩
  let chooseClause (p : I → Nat) : Clause Nat := if hp : p ∈ patterns then Classical.choose (witness p hp) else []
  have picked (p : I → Nat) (hp : p ∈ patterns) : chooseClause p ∈ g ∧ (chooseClause p).eval (zeroAt p) ≠ true :=
    by simpa [chooseClause,hp] using Classical.choose_spec (witness p hp)
  have carry (p : I → Nat) (hp : p ∈ patterns) (i : I) : (p i,true) ∈ chooseClause p := by
    have patched : GroupTrue (groups i) (Function.update (zeroAt p) (p i) true) := by
      intro v hv
      by_cases same : v = p i
      · simp [same]
      · rw [Function.update_of_ne same]
        simp only [zeroAt,decide_eq_true_eq]
        intro j eq
        have foreign : i ≠ j := fun equal => same (equal ▸ eq)
        exact (Finset.disjoint_left.mp (separate i j foreign)) hv (eq.symm ▸ index p hp j)
    have correct := (exact _).mpr ⟨i,patched⟩
    exact literal_of_change (picked p hp).2 ((CNF.eval_eq_true_iff ..).mp correct _ (picked p hp).1)
  have injective : (patterns : Set (I → Nat)).InjOn chooseClause := by
    intro p hp q hq same
    funext i
    have on : (p i,true) ∈ chooseClause q := same ▸ carry p hp i
    have someZero : ∃ j, p i = q j := by
      by_contra none
      have hit : zeroAt q (p i) = true := by
        simp only [zeroAt,decide_eq_true_eq]
        exact fun j eq => none ⟨j,eq⟩
      exact (picked q hq).2 ((Clause.eval_eq_true_iff ..).mpr ⟨(p i,true),on,hit⟩)
    obtain ⟨j,hj⟩ := someZero
    by_cases eq : i = j
    · exact eq.symm ▸ hj
    · exact ((Finset.disjoint_left.mp (separate i j eq)) (index p hp i) (hj.symm ▸ index q hq j)).elim
  have le := (Finset.card_le_card_of_injOn chooseClause
    (fun p hp => List.mem_toFinset.mpr (picked p hp).1 : Set.MapsTo chooseClause patterns g.toFinset) injective).trans
    (List.toFinset_card_le g)
  simpa only [patterns,Fintype.card_piFinset] using le

def uniformGroup (n : Nat) (i : Fin 3) : Finset Nat := (Finset.range n).image fun v => 3*v+3+i.val

theorem uniform_size (n : Nat) (i : Fin 3) : (uniformGroup n i).card = n := by
  rw [uniformGroup,Finset.card_image_of_injective _ (fun _ _ h => by omega),Finset.card_range]

theorem uniform_separate (n : Nat) (i j : Fin 3) (different : i ≠ j) :
    Disjoint (uniformGroup n i) (uniformGroup n j) := by
  apply Finset.disjoint_left.mpr
  intro v left right
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp left
  obtain ⟨b,_,eq'⟩ := Finset.mem_image.mp right
  exact different (Fin.ext (by omega))

theorem cubic_clause_lower (n : Nat) (g : CNF Nat)
    (exact : ∀ a : Assignment, g.eval a = true ↔ ∃ i : Fin 3, GroupTrue (uniformGroup n i) a) :
    n^3 ≤ g.length := by
  simpa [uniform_size] using product_clause_lower (uniformGroup n) g (uniform_separate n) exact

private noncomputable def groupRows (g : Finset Nat) (s : Nat) : CNF Nat := g.toList.map fun v => [(s,false),(v,true)]

noncomputable def largeBlock (n : Nat) : AffineDenialFusion.Query :=
  ([row (0,1,2)], groupRows (uniformGroup n 0) 0 ++ groupRows (uniformGroup n 1) 1 ++ groupRows (uniformGroup n 2) 2)

theorem largeBlock_count (n : Nat) : (largeBlock n).2.length = 3*n := by
  simp [largeBlock,groupRows,uniform_size]
  omega

private theorem groupRows_eval (g : Finset Nat) (s : Nat) (a : Assignment) :
    (groupRows g s).eval a = true ↔ a s = true → GroupTrue g a := by
  rw [groupRows,CNF.eval_map_eq_true_iff]
  cases hs : a s <;> simp [Clause.eval_cons,Literal.eval,hs,GroupTrue]

private theorem group_names {n : Nat} {i : Fin 3} {v : Nat} (hv : v ∈ uniformGroup n i) : 3 ≤ v := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  omega

private theorem largeBlock_guarded (n : Nat) {a b : Assignment} (agree : Agrees (0,1,2) a b) :
    AffineUnitPropagation.Holds (largeBlock n) b ↔
      ((b 0 ^^ b 1) ^^ b 2) = true ∧
        (b 0 = true → GroupTrue (uniformGroup n 0) a) ∧
        (b 1 = true → GroupTrue (uniformGroup n 1) a) ∧
        (b 2 = true → GroupTrue (uniformGroup n 2) a) := by
  have same (i : Fin 3) : GroupTrue (uniformGroup n i) b ↔ GroupTrue (uniformGroup n i) a := by
    unfold GroupTrue
    apply forall_congr'
    intro v
    apply imp_congr_right
    intro hv
    have outside : v ∉ names (0,1,2) := by
      have large := group_names hv
      simp [names]
      omega
    rw [agree v outside]
  simp only [AffineUnitPropagation.Holds,largeBlock,AffineSystem.Holds,List.forall_mem_cons,List.not_mem_nil,
    false_implies,CNF.eval_append,Bool.and_eq_true,groupRows_eval,same]
  simp [row,names,AffineEquation.Holds,Bool.add_eq_xor,and_assoc]

theorem largeBlock_project (n : Nat) (a : Assignment) :
    (∃ b : Assignment, Agrees (0,1,2) a b ∧ AffineUnitPropagation.Holds (largeBlock n) b) ↔
      ∃ i : Fin 3, GroupTrue (uniformGroup n i) a := by
  classical
  let good (i : Fin 3) : Bool := decide (GroupTrue (uniformGroup n i) a)
  have choose : (∃ x y z : Bool, Research.SelectorConstraints (good 0) (good 1) (good 2) x y z) ↔
      ∃ i : Fin 3, GroupTrue (uniformGroup n i) a := by
    rw [Research.clauseProjection]
    simp only [good,decide_eq_true_eq]
    constructor
    · rintro (h | h | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
  rw [← choose]
  constructor
  · rintro ⟨b,agree,hb⟩
    exact ⟨b 0,b 1,b 2,by simpa only [Research.SelectorConstraints,good,decide_eq_true_eq]
      using (largeBlock_guarded n agree).mp hb⟩
  · rintro ⟨x,y,z,allowed⟩
    let b : Assignment := fun v => if v=0 then x else if v=1 then y else if v=2 then z else a v
    have agrees : Agrees (0,1,2) a b := by
      intro v hv
      have away : v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2 := by simpa [names,not_or] using hv
      simp [b,away.1,away.2.1,away.2.2]
    refine ⟨b,agrees,(largeBlock_guarded n agrees).mpr ?_⟩
    simpa [Research.SelectorConstraints,good,b] using allowed

theorem actual_projection_requires_cubic (n : Nat) (g : CNF Nat)
    (exact : ∀ a : Assignment, g.eval a = true ↔
      ∃ b : Assignment, Agrees (0,1,2) a b ∧ AffineUnitPropagation.Holds (largeBlock n) b) : n^3 ≤ g.length :=
  cubic_clause_lower n g (fun a => (exact a).trans (largeBlock_project n a))

end CanonicalResidual.PhaseJoin.PrivateXORProjection

#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.product_clause_lower
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.cubic_clause_lower
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.actual_projection_requires_cubic
