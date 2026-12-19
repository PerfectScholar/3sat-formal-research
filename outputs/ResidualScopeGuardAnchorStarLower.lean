import ResidualScopeGuardAnchorStar
import Mathlib.Data.Finset.Prod

/-! In width three, the two anchor phases require separate clauses. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorStar

open Cslib.Logic.PL

def positive (ns : List Nat) : Clause Nat := ns.map (·,true)

def corner (a : Nat) (c : Bool × (Nat × Nat)) (v : Nat) : Bool :=
  if v = a ∨ v = c.2.1 ∨ v = c.2.2 then c.1 else !c.1

private theorem corner_symm (a : Nat) (b : Bool) (x y : Nat) :
    corner a (b,x,y) = corner a (b,y,x) := by
  funext v
  by_cases hx : v = x <;> by_cases hy : v = y <;> simp [corner,hx,hy]

private theorem positive_summary_eval (a : Nat) (ls rs : List Nat) (x : Nat → Bool) :
    (summary (a,true) (positive ls) (positive rs)).eval x = true ↔
      (∀ l ∈ ls, x l ≠ x a) ∨ (∀ r ∈ rs, x r ≠ x a) := by
  simp [summary_eval,positive]

private theorem repaired (b : Bool) {a x y : Nat} {ns : List Nat}
    (anchorFree : a ∉ ns) (otherFree : y ∉ ns) (off : a ≠ x) :
    ∀ v ∈ ns, Function.update (corner a (b,x,y)) x (!b) v ≠
      Function.update (corner a (b,x,y)) x (!b) a := by
  intro v hv
  have va : v ≠ a := fun eq => anchorFree (eq ▸ hv)
  have vy : v ≠ y := fun eq => otherFree (eq ▸ hv)
  by_cases vx : v = x
  · subst v
    simp [Function.update_of_ne off,corner]
  · simp [Function.update_of_ne off,corner,va,vx,vy]

private theorem clause_forces_changed {r : Clause Nat} {x : Nat → Bool} {v : Nat} {b : Bool}
    (wrong : r.eval x ≠ true) (fixed : r.eval (Function.update x v b) = true) : (v,b) ∈ r := by
  obtain ⟨⟨n,s⟩,hr,yes⟩ := (Clause.eval_eq_true_iff ..).mp fixed
  change Function.update x v b n = s at yes
  by_cases eq : n = v
  · subst n
    rw [Function.update_self] at yes
    exact yes.symm ▸ hr
  · rw [Function.update_of_ne eq] at yes
    exact (wrong ((Clause.eval_eq_true_iff ..).mpr ⟨(n,s),hr,yes⟩)).elim

/-- In both phases each excluded assignment has a pair of required literals.
    The signed pairs from opposite phases cannot fit together in width three. -/
theorem min_widthThree (a : Nat) (ls rs : List Nat) (g : CNF Nat)
    (leftUnique : ls.Nodup) (rightUnique : rs.Nodup)
    (anchorL : a ∉ ls) (anchorR : a ∉ rs) (apart : ∀ v ∈ ls, v ∉ rs)
    (width : ∀ c ∈ g, c.length ≤ 3)
    (spec : ∀ x, g.eval x = true ↔ (summary (a,true) (positive ls) (positive rs)).eval x = true) :
    2 * ls.length * rs.length ≤ g.length := by
  classical
  let pool := (Finset.univ : Finset Bool) ×ˢ (ls.toFinset ×ˢ rs.toFinset)
  have locations (c : Bool × (Nat × Nat)) (hc : c ∈ pool) : c.2.1 ∈ ls ∧ c.2.2 ∈ rs := by
    have data := Finset.mem_product.mp (Finset.mem_product.mp hc).2
    exact ⟨List.mem_toFinset.mp data.1,List.mem_toFinset.mp data.2⟩
  have missing (c : Bool × (Nat × Nat)) (hc : c ∈ pool) :
      ∃ r ∈ g, r.eval (corner a c) ≠ true := by
    have loc := locations c hc
    have bad : g.eval (corner a c) ≠ true := by
      intro accepted
      rcases (positive_summary_eval ..).mp ((spec _).mp accepted) with l | r
      · exact l _ loc.1 (by simp [corner])
      · exact r _ loc.2 (by simp [corner])
    have fails := mt (CNF.eval_eq_true_iff (corner a c) g).mpr bad
    obtain ⟨r,hr⟩ := not_forall.mp fails
    exact ⟨r,(not_imp.mp hr).1,(not_imp.mp hr).2⟩
  let chooseRow (c : Bool × (Nat × Nat)) := if hc : c ∈ pool then Classical.choose (missing c hc) else []
  have chosen (c : Bool × (Nat × Nat)) (hc : c ∈ pool) :
      chooseRow c ∈ g ∧ (chooseRow c).eval (corner a c) ≠ true := by
    simpa [chooseRow,hc] using Classical.choose_spec (missing c hc)
  have carries (c : Bool × (Nat × Nat)) (hc : c ∈ pool) :
      (c.2.1,!c.1) ∈ chooseRow c ∧ (c.2.2,!c.1) ∈ chooseRow c := by
    obtain ⟨b,x,y⟩ := c
    have loc := locations (b,x,y) hc
    have leftOK : g.eval (Function.update (corner a (b,x,y)) x (!b)) = true :=
      (spec _).mpr ((positive_summary_eval ..).mpr (Or.inl
        (repaired b anchorL (fun hy => apart y hy loc.2) (fun eq => anchorL (eq.symm ▸ loc.1)))))
    have rightOK : g.eval (Function.update (corner a (b,x,y)) y (!b)) = true := by
      rw [corner_symm a b x y]
      exact (spec _).mpr ((positive_summary_eval ..).mpr (Or.inr
        (repaired b anchorR (apart x loc.1) (fun eq => anchorR (eq.symm ▸ loc.2)))))
    obtain ⟨listed,bad⟩ := chosen (b,x,y) hc
    exact ⟨clause_forces_changed bad ((CNF.eval_eq_true_iff ..).mp leftOK _ listed),
      clause_forces_changed bad ((CNF.eval_eq_true_iff ..).mp rightOK _ listed)⟩
  have injective : (pool : Set (Bool × (Nat × Nat))).InjOn chooseRow := by
    intro c hc d hd same
    have cLoc := locations c hc
    have dLoc := locations d hd
    obtain ⟨cLeft,cRight⟩ := carries c hc
    obtain ⟨dLeft,dRight⟩ := carries d hd
    have cross {v w : Nat} (lv : v ∈ ls) (rw : w ∈ rs) : v ≠ w :=
      fun eq => apart v lv (eq.symm ▸ rw)
    by_cases phase : c.1 = d.1
    · have limits {v : Nat} (inRow : (v,!d.1) ∈ chooseRow d) : v = a ∨ v = d.2.1 ∨ v = d.2.2 := by
        by_contra no
        have hit : corner a d v = !d.1 := by simp [corner,no]
        exact (chosen d hd).2 ((Clause.eval_eq_true_iff ..).mpr ⟨(v,!d.1),inRow,hit⟩)
      have hitL : (c.2.1,!d.1) ∈ chooseRow d := by simpa only [same,phase] using cLeft
      have hitR : (c.2.2,!d.1) ∈ chooseRow d := by simpa only [same,phase] using cRight
      have pointL := ((limits hitL).resolve_left (fun eq => anchorL (eq ▸ cLoc.1))).resolve_right (cross cLoc.1 dLoc.2)
      have pointR := ((limits hitR).resolve_left (fun eq => anchorR (eq ▸ cLoc.2))).resolve_left
        (fun eq => cross dLoc.1 cLoc.2 eq.symm)
      exact Prod.ext phase (Prod.ext pointL pointR)
    · have opposite : (!c.1) ≠ (!d.1) := by simpa using phase
      let needed : Clause Nat := [(c.2.1,!c.1),(c.2.2,!c.1),(d.2.1,!d.1),(d.2.2,!d.1)]
      have distinct : needed.Nodup := by
        simp [needed,cross cLoc.1 cLoc.2,cross dLoc.1 dLoc.2,opposite]
      have include_ : needed ⊆ chooseRow d := by
        simp [needed,List.subset_def,same] at cLeft cRight ⊢
        grind
      have much := distinct.length_le_of_subset include_
      have little := width _ (chosen d hd).1
      change 4 ≤ (chooseRow d).length at much
      omega
  have lower := (Finset.card_le_card_of_injOn chooseRow
    (fun c hc => List.mem_toFinset.mpr (chosen c hc).1 : Set.MapsTo chooseRow pool g.toFinset) injective).trans
    (List.toFinset_card_le g)
  simpa [pool,Finset.card_product,List.toFinset_card_of_nodup leftUnique,
    List.toFinset_card_of_nodup rightUnique,Nat.mul_assoc] using lower

theorem optimal_cap (a : Nat) (ls rs : List Nat) (cap : Nat)
    (leftUnique : ls.Nodup) (rightUnique : rs.Nodup)
    (anchorL : a ∉ ls) (anchorR : a ∉ rs) (apart : ∀ v ∈ ls, v ∉ rs) :
    (∃ g : CNF Nat, g.length ≤ cap ∧ (∀ c ∈ g, c.length ≤ 3) ∧
      (∀ x, g.eval x = true ↔ (summary (a,true) (positive ls) (positive rs)).eval x = true)) ↔
      2 * ls.length * rs.length ≤ cap := by
  constructor
  · rintro ⟨g,limit,width,yes⟩
    exact (min_widthThree a ls rs g leftUnique rightUnique anchorL anchorR apart width yes).trans limit
  · intro limit
    refine ⟨summary (a,true) (positive ls) (positive rs),?_,?_,fun _ => Iff.rfl⟩
    · simpa [summary_length,positive] using limit
    · intro c hc
      exact (summary_width _ _ _ c hc).le

theorem optimal_projection_cap (p a : Nat) (ls rs : List Nat) (cap : Nat)
    (anchorAway : a ≠ p) (leftAway : p ∉ ls) (rightAway : p ∉ rs)
    (leftUnique : ls.Nodup) (rightUnique : rs.Nodup)
    (anchorL : a ∉ ls) (anchorR : a ∉ rs) (apart : ∀ v ∈ ls, v ∉ rs) :
    (∃ g : CNF Nat, g.length ≤ cap ∧ (∀ c ∈ g, c.length ≤ 3) ∧
      (∀ x, g.eval x = true ↔ ∃ bit : Bool,
        (source p (a,true) (positive ls) (positive rs)).eval (Function.update x p bit) = true)) ↔
      2 * ls.length * rs.length ≤ cap := by
  have free (ns : List Nat) (away : p ∉ ns) : ∀ l ∈ positive ns, l.1 ≠ p := by
    rintro l hl same
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hl
    exact away (same ▸ hn)
  have projection := exact_projection p (a,true) (positive ls) (positive rs)
    anchorAway (free ls leftAway) (free rs rightAway)
  rw [← optimal_cap a ls rs cap leftUnique rightUnique anchorL anchorR apart]
  constructor
  · rintro ⟨g,small,width,yes⟩
    exact ⟨g,small,width,fun x => (yes x).trans (projection x).symm⟩
  · rintro ⟨g,small,width,yes⟩
    exact ⟨g,small,width,fun x => (yes x).trans (projection x)⟩

/-- With both sides present, three models have a non-model as their majority. -/
theorem no_widthTwo (a : Nat) (ls rs : List Nat) (g : CNF Nat)
    (leftLive : ls ≠ []) (rightLive : rs ≠ [])
    (anchorL : a ∉ ls) (anchorR : a ∉ rs) (apart : ∀ v ∈ ls, v ∉ rs)
    (width : ∀ c ∈ g, c.length ≤ 2) :
    ¬ ∀ x, g.eval x = true ↔ (summary (a,true) (positive ls) (positive rs)).eval x = true := by
  intro spec
  let x (v : Nat) := decide (v = a)
  let y (v : Nat) := ls.contains v
  let z (v : Nat) := rs.contains v
  have ax : x a = true := by simp [x]
  have ay : y a = false := by simp [y,anchorL]
  have az : z a = false := by simp [z,anchorR]
  have xL (v : Nat) (hv : v ∈ ls) : x v = false := by simp [x,show v ≠ a from fun eq => anchorL (eq ▸ hv)]
  have yR (v : Nat) (hv : v ∈ rs) : y v = false := by simp [y,show v ∉ ls from fun hl => apart v hl hv]
  have zL (v : Nat) (hv : v ∈ ls) : z v = false := by simp [z,apart v hv]
  have xR (v : Nat) (hv : v ∈ rs) : x v = false := by simp [x,show v ≠ a from fun eq => anchorR (eq ▸ hv)]
  have modelX : g.eval x = true := (spec _).mpr ((positive_summary_eval ..).mpr
    (.inl (fun v hv => by simp [ax,xL v hv])))
  have modelY : g.eval y = true := (spec _).mpr ((positive_summary_eval ..).mpr
    (.inl (fun v hv => by rw [ay]; simp [y,hv])))
  have modelZ : g.eval z = true := (spec _).mpr ((positive_summary_eval ..).mpr
    (.inr (fun v hv => by rw [az]; simp [z,hv])))
  let m (v : Nat) := BoundaryStates.majority (x v) (y v) (z v)
  have majorityModel : g.eval m = true := BinaryCoreSummary.widthTwo_majority g width x y z modelX modelY modelZ
  have am : m a = false := by simp [m,BoundaryStates.majority,ax,ay,az]
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil ls leftLive
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil rs rightLive
  rcases (positive_summary_eval ..).mp ((spec _).mp majorityModel) with l | r
  · exact l u hu (by rw [am]; simp [m,BoundaryStates.majority,xL u hu,zL u hu])
  · exact r v hv (by rw [am]; simp [m,BoundaryStates.majority,xR v hv,yR v hv])

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorStar
