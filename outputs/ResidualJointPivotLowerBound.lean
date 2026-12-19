import ResidualWidthFreePivot
import Mathlib.Data.Finset.Prod

/-! A clause-count lower bound that applies to every exact one-pivot CNF on this family. -/
namespace CanonicalResidual.JointPivot

open Cslib.Logic.PL

def Holds (names : List Nat) (a : Nat → Bool) : Prop := ∀ v ∈ names, a v = true

private def twoFalse (x y : Nat) (z : Nat) : Bool := decide (z ≠ x ∧ z ≠ y)

private theorem literal_of_update {r : Clause Nat} {a : Nat → Bool} {v : Nat} {b : Bool}
    (bad : r.eval a ≠ true) (good : r.eval (Function.update a v b) = true) : (v,b) ∈ r := by
  obtain ⟨⟨w,s⟩,hr,yes⟩ := (Clause.eval_eq_true_iff ..).mp good
  change Function.update a v b w = s at yes
  by_cases eq : w = v
  · subst w
    simp only [Function.update_self] at yes
    exact yes.symm ▸ hr
  · rw [Function.update_of_ne eq] at yes
    exact (bad ((Clause.eval_eq_true_iff ..).mpr ⟨(w,s),hr,yes⟩)).elim

theorem disjoint_disjunction_clause_lower (left right : List Nat) (g : CNF Nat)
    (uniqueL : left.Nodup) (uniqueR : right.Nodup)
    (disjoint : ∀ v ∈ left, v ∉ right)
    (spec : ∀ a, g.eval a = true ↔ Holds left a ∨ Holds right a) :
    left.length * right.length ≤ g.length := by
  classical
  let pairs := left.toFinset ×ˢ right.toFinset
  have witness (p : Nat × Nat) (hp : p ∈ pairs) : ∃ r ∈ g, r.eval (twoFalse p.1 p.2) ≠ true := by
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    have bad : g.eval (twoFalse p.1 p.2) ≠ true := by
      intro good
      rcases (spec _).mp good with first | second
      · have fail := first _ (List.mem_toFinset.mp hx)
        simp [twoFalse] at fail
      · have fail := second _ (List.mem_toFinset.mp hy)
        simp [twoFalse] at fail
    have fails := mt (CNF.eval_eq_true_iff (twoFalse p.1 p.2) g).mpr bad
    obtain ⟨r,hr⟩ := not_forall.mp fails
    exact ⟨r,(not_imp.mp hr).1,(not_imp.mp hr).2⟩
  let chooseRow (p : Nat × Nat) := if hp : p ∈ pairs then Classical.choose (witness p hp) else []
  have chosen (p : Nat × Nat) (hp : p ∈ pairs) : chooseRow p ∈ g ∧ (chooseRow p).eval (twoFalse p.1 p.2) ≠ true := by
    simpa [chooseRow,hp] using Classical.choose_spec (witness p hp)
  have carries (p : Nat × Nat) (hp : p ∈ pairs) :
      (p.1,true) ∈ chooseRow p ∧ (p.2,true) ∈ chooseRow p := by
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    have leftGood : Holds left (Function.update (twoFalse p.1 p.2) p.1 true) := by
      intro v hv
      by_cases same : v = p.1
      · simp [same]
      · have apart : v ≠ p.2 := fun e => disjoint v hv (e.symm ▸ List.mem_toFinset.mp hy)
        simp [twoFalse,same,apart]
    have rightGood : Holds right (Function.update (twoFalse p.1 p.2) p.2 true) := by
      intro v hv
      by_cases same : v = p.2
      · simp [same]
      · have apart : v ≠ p.1 := fun e => disjoint p.1 (List.mem_toFinset.mp hx) (e ▸ hv)
        simp [twoFalse,same,apart]
    obtain ⟨hr,bad⟩ := chosen p hp
    exact ⟨literal_of_update bad ((CNF.eval_eq_true_iff ..).mp ((spec _).mpr (.inl leftGood)) _ hr),
      literal_of_update bad ((CNF.eval_eq_true_iff ..).mp ((spec _).mpr (.inr rightGood)) _ hr)⟩
  have injective : (pairs : Set (Nat × Nat)).InjOn chooseRow := by
    intro p hp q hq same
    have pMem := Finset.mem_product.mp hp
    have qMem := Finset.mem_product.mp hq
    have bad := (chosen q hq).2
    obtain ⟨first,second⟩ := carries p hp
    have zero {v : Nat} (inRow : (v,true) ∈ chooseRow q) : v = q.1 ∨ v = q.2 := by
      by_contra no
      have yes : twoFalse q.1 q.2 v = true := by simpa [twoFalse] using no
      exact bad ((Clause.eval_eq_true_iff ..).mpr ⟨(v,true),inRow,yes⟩)
    have crossL : p.1 ≠ q.2 := fun eq => disjoint p.1 (List.mem_toFinset.mp pMem.1)
      (eq.symm ▸ List.mem_toFinset.mp qMem.2)
    have crossR : p.2 ≠ q.1 := fun eq => disjoint q.1 (List.mem_toFinset.mp qMem.1)
      (eq ▸ List.mem_toFinset.mp pMem.2)
    exact Prod.ext ((zero (same ▸ first)).resolve_right crossL) ((zero (same ▸ second)).resolve_left crossR)
  have bound := (Finset.card_le_card_of_injOn chooseRow
    (fun p hp => List.mem_toFinset.mpr (chosen p hp).1 : Set.MapsTo chooseRow pairs g.toFinset) injective).trans
    (List.toFinset_card_le g)
  simpa only [pairs,Finset.card_product,List.toFinset_card_of_nodup uniqueL,List.toFinset_card_of_nodup uniqueR] using bound

def leftNames (k : Nat) : List Nat := List.range' 3 k
def rightNames (k : Nat) : List Nat := 2 :: List.range' (k+3) k

def guardedPhase (x y : Bool) (names : List Nat) : CNF Nat :=
  names.map fun z => [(0,!x),(1,!y),(z,true)]

def family (k : Nat) : CNF Nat :=
  guardedPhase false false (leftNames k) ++ guardedPhase false true [2] ++
    guardedPhase true false (rightNames k) ++ guardedPhase true true (leftNames k)

def collapsed (k : Nat) : CNF Nat := (leftNames k).map fun z => [(2,true),(z,true)]

theorem family_length (k : Nat) : (family k).length = 3*k + 2 := by
  simp [family,guardedPhase,leftNames,rightNames]
  omega

theorem family_ternary (k : Nat) : ∀ r ∈ family k, r.length = 3 := by
  have check (x y : Bool) (ns : List Nat) : ∀ r ∈ guardedPhase x y ns, r.length = 3 := by
    intro r h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  simp only [family,List.forall_mem_append]
  exact ⟨⟨⟨check _ _ _,check _ _ _⟩,check _ _ _⟩,check _ _ _⟩

private theorem family_eval (k : Nat) (a : Nat → Bool) :
    (family k).eval a = true ↔
      match a 0,a 1 with
      | false,true => a 2 = true
      | true,false => Holds (rightNames k) a
      | _,_ => Holds (leftNames k) a := by
  cases x : a 0 <;> cases y : a 1 <;>
    simp [family,guardedPhase,Holds,CNF.eval_eq_true_iff,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y]

theorem left_away (k : Nat) : ∀ v ∈ leftNames k, 3 ≤ v := by
  intro v hv
  exact (List.mem_range'_1.mp hv).1

theorem right_away (k : Nat) : ∀ v ∈ rightNames k, 2 ≤ v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hi
  · exact le_rfl
  · have near := (List.mem_range'_1.mp hi).1
    omega

private theorem holds_update (ns : List Nat) {z : Nat} (fresh : z ∉ ns) (a : Nat → Bool) (b : Bool) :
    Holds ns (Function.update a z b) ↔ Holds ns a := by
  unfold Holds
  refine forall_congr' fun v => ?_
  have same (hv : v ∈ ns) : Function.update a z b v = a v :=
    Function.update_of_ne (fun eq : v = z => fresh (eq ▸ hv)) b a
  exact ⟨fun h hv => (same hv).symm.trans (h hv),fun h hv => (same hv).trans (h hv)⟩

private theorem fixed_slice (k : Nat) (a : Nat → Bool) (first : Bool) :
    (∃ bit : Bool, (family k).eval
      (if first then Function.update (Function.update a 1 false) 0 bit
       else Function.update (Function.update a 0 true) 1 bit) = true) ↔
      Holds (leftNames k) a ∨ Holds (rightNames k) a := by
  have left0 : 0 ∉ leftNames k := fun h => by have := left_away k _ h; omega
  have left1 : 1 ∉ leftNames k := fun h => by have := left_away k _ h; omega
  have right0 : 0 ∉ rightNames k := fun h => by have := right_away k _ h; omega
  have right1 : 1 ∉ rightNames k := fun h => by have := right_away k _ h; omega
  cases first <;> simp [Bool.exists_bool,family_eval,holds_update _ left0,holds_update _ left1,
    holds_update _ right0,holds_update _ right1,Or.comm]

theorem single_projection_lower (k : Nat) (first : Bool) (g : CNF Nat)
    (spec : ∀ a : Nat → Bool, g.eval a = true ↔
      ∃ bit : Bool, (family k).eval (Function.update a (if first then 0 else 1) bit) = true) :
    k * (k+1) ≤ g.length := by
  let h := g.restrict (if first then 1 else 0) (!first)
  have slice (a : Nat → Bool) : h.eval a = true ↔ Holds (leftNames k) a ∨ Holds (rightNames k) a := by
    rw [CNF.eval_restrict,spec]
    cases first
    · exact fixed_slice k a false
    · exact fixed_slice k a true
  have uniqueR : (rightNames k).Nodup := by
    rw [rightNames,List.nodup_cons]
    exact ⟨fun h => by have := (List.mem_range'_1.mp h).1; omega,List.nodup_range'⟩
  have separate : ∀ v ∈ leftNames k, v ∉ rightNames k := by
    intro v hl hr
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hl
    rcases List.mem_cons.mp hr with rfl | hit
    · omega
    · have := (List.mem_range'_1.mp hit).1
      omega
  have lower := disjoint_disjunction_clause_lower _ _ h List.nodup_range' uniqueR separate slice
  simpa [leftNames,rightNames] using lower.trans (CNF.length_restrict_le g _ _)

theorem projection_separation (k : Nat) (large : 3 ≤ k) (first : Bool) (g : CNF Nat)
    (spec : ∀ a : Nat → Bool, g.eval a = true ↔
      ∃ bit : Bool, (family k).eval (Function.update a (if first then 0 else 1) bit) = true) :
    (family k).length < g.length := by
  rw [family_length]
  have bound := single_projection_lower k first g spec
  have quadratic : 3*k ≤ k*k := Nat.mul_le_mul_right k large
  nlinarith

theorem collapsed_length (k : Nat) : (collapsed k).length = k := by simp [collapsed,leftNames]

theorem collapsed_eval (k : Nat) (a : Nat → Bool) :
    (collapsed k).eval a = true ↔ Holds (leftNames k) a ∨ a 2 = true := by
  by_cases b : a 2 = true <;>
    simp [collapsed,Holds,CNF.eval_eq_true_iff,Clause.eval_cons,Clause.eval_nil,Literal.eval,b]

private def extraNames (k : Nat) : List Nat := List.range' (k+3) k

private def positiveUnits (ns : List Nat) : CNF Nat := ns.map fun v => [(v,true)]

private def extraGrid (k : Nat) (guard : Literal Nat) : CNF Nat :=
  (PairProjection.disjoin (positiveUnits (leftNames k)) (positiveUnits (extraNames k))).map (guard :: ·)

def singleNormal (k : Nat) (first : Bool) : CNF Nat :=
  collapsed k ++ extraGrid k (if first then (1,true) else (0,false))

theorem singleNormal_length (k : Nat) (first : Bool) : (singleNormal k first).length = k * (k+1) := by
  simp [singleNormal,collapsed_length,extraGrid,PairProjection.disjoin_length,positiveUnits,leftNames,extraNames]
  ring

private theorem extraGrid_eval (k : Nat) (guard : Literal Nat) (a : Nat → Bool) :
    (extraGrid k guard).eval a = true ↔ a guard.1 = guard.2 ∨ Holds (leftNames k) a ∨ Holds (extraNames k) a := by
  let rows := PairProjection.disjoin (positiveUnits (leftNames k)) (positiveUnits (extraNames k))
  have units (ns : List Nat) : (positiveUnits ns).eval a = true ↔ Holds ns a := by
    simp [positiveUnits,Holds,CNF.eval_eq_true_iff,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  have guardEval : (extraGrid k guard).eval a = true ↔ a guard.1 = guard.2 ∨ rows.eval a = true := by
    change CNF.eval a (rows.map (guard :: ·)) = true ↔ _
    by_cases gate : a guard.1 = guard.2 <;>
      simp [CNF.eval_eq_true_iff,Clause.eval_cons,Literal.eval,gate]
  rw [guardEval]
  dsimp only [rows]
  rw [PairProjection.disjoin_eval,units,units]

theorem singleNormal_exact (k : Nat) (first : Bool) (a : Nat → Bool) :
    (singleNormal k first).eval a = true ↔
      ∃ bit : Bool, (family k).eval (Function.update a (if first then 0 else 1) bit) = true := by
  have left0 : 0 ∉ leftNames k := fun h => by have := left_away k _ h; omega
  have left1 : 1 ∉ leftNames k := fun h => by have := left_away k _ h; omega
  have right0 : 0 ∉ rightNames k := fun h => by have := right_away k _ h; omega
  have right1 : 1 ∉ rightNames k := fun h => by have := right_away k _ h; omega
  have split : Holds (rightNames k) a ↔ a 2 = true ∧ Holds (extraNames k) a := by
    simp [rightNames,extraNames,Holds]
  rw [singleNormal,CNF.eval_append,Bool.and_eq_true,collapsed_eval,extraGrid_eval]
  cases first
  · cases h : a 0 <;>
      simp [Bool.exists_bool,family_eval,holds_update _ left1,holds_update _ right1,split,h]
    tauto
  · cases h : a 1 <;>
      simp [Bool.exists_bool,family_eval,holds_update _ left0,holds_update _ right0,split,h]
    all_goals tauto

theorem collapsed_exact (k : Nat) (a : Nat → Bool) :
    (collapsed k).eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v, v ≠ 0 → v ≠ 1 → w v = a v) ∧ (family k).eval w = true := by
  rw [collapsed_eval]
  have carried {w : Nat → Bool} (agree : ∀ v, v ≠ 0 → v ≠ 1 → w v = a v) :
      Holds (leftNames k) w ↔ Holds (leftNames k) a := by
    unfold Holds
    refine forall_congr' fun v => ?_
    constructor <;> intro h hv
    · rw [← agree v (by have := left_away k _ hv; omega) (by have := left_away k _ hv; omega)]
      exact h hv
    · rw [agree v (by have := left_away k _ hv; omega) (by have := left_away k _ hv; omega)]
      exact h hv
  constructor
  · rintro (left | right)
    · let w := Function.update (Function.update a 1 false) 0 false
      have agree : ∀ v, v ≠ 0 → v ≠ 1 → w v = a v := by intro v h₀ h₁; simp [w,h₀,h₁]
      exact ⟨w,agree,(family_eval k w).mpr (by simpa [w] using (carried agree).mpr left)⟩
    · let w := Function.update (Function.update a 1 true) 0 false
      have agree : ∀ v, v ≠ 0 → v ≠ 1 → w v = a v := by intro v h₀ h₁; simp [w,h₀,h₁]
      exact ⟨w,agree,(family_eval k w).mpr (by simpa [w] using right)⟩
  · rintro ⟨w,agree,good⟩
    have test := (family_eval k w).mp good
    cases x : w 0 <;> cases y : w 1
    · exact .inl ((carried agree).mp (by simpa [x,y] using test))
    · exact .inr (by simpa [x,y,agree 2 (by decide) (by decide)] using test)
    · have both : Holds (rightNames k) w := by simpa [x,y] using test
      exact .inr ((agree 2 (by decide) (by decide)).symm.trans (both 2 List.mem_cons_self))
    · exact .inl ((carried agree).mp (by simpa [x,y] using test))

theorem joint_projection_lower (k : Nat) (g : CNF Nat)
    (spec : ∀ a : Nat → Bool, g.eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v, v ≠ 0 → v ≠ 1 → w v = a v) ∧ (family k).eval w = true) : k ≤ g.length := by
  have apart : ∀ v ∈ leftNames k, v ∉ [2] := by
    intro v hv h
    have large := left_away k v hv
    simp at h
    omega
  have shape (a : Nat → Bool) : g.eval a = true ↔ Holds (leftNames k) a ∨ Holds [2] a := by
    simpa [Holds] using ((spec a).trans ((collapsed_exact k a).symm.trans (collapsed_eval k a)))
  have size := disjoint_disjunction_clause_lower (leftNames k) [2] g List.nodup_range' (by simp) apart shape
  simpa [leftNames] using size

end CanonicalResidual.JointPivot

#print axioms CanonicalResidual.JointPivot.disjoint_disjunction_clause_lower
#print axioms CanonicalResidual.JointPivot.projection_separation
#print axioms CanonicalResidual.JointPivot.singleNormal_exact
#print axioms CanonicalResidual.JointPivot.collapsed_exact
#print axioms CanonicalResidual.JointPivot.joint_projection_lower
