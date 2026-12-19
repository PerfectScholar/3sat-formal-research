import ResidualBinarySaturationTriangleFreeGeometry
import ResidualBinarySaturationOrder
import ResidualTwoRowBinaryTwins

/-! A stronger fixed binary comparison can prevent shortening in an ordinary
two-name cofactor, even when that cofactor initially contains a unit. -/
namespace CanonicalResidual.LocalBinary.TriangleFreeBarrier

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open HornPair (LinearThree)
open LinearTwoPinMinimum (without_support residual_at_most_three)
open Twin.BinaryConsequences (nodup_of_full_card)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree (NoTriangle)

set_option maxHeartbeats 1400000

private def units (extra : Option Lit) : CNF Nat :=
  extra.toList.map fun l => [l]

private def comparison (f : CNF Nat) (ps : Clause Nat) (extra : Option Lit) : State :=
  (units extra ++ core f ps,wideRows f ps)

private theorem comparison_binary (f : CNF Nat) (ps : Clause Nat) (extra : Option Lit) :
    Binary (comparison f ps extra).1 := by
  intro r hr
  rcases List.mem_append.mp hr with added | old
  · cases extra <;> simp [units] at added
    subst r
    simp
  · exact (core_mem.mp old).2

private theorem avoids {f : CNF Nat} {ps : Clause Nat} (unique : (ps.map Prod.fst).Nodup)
    {r : Clause Nat} (hr : r ∈ f.restrictList ps) {v : Nat} (pinned : v ∈ pinnedNames ps) :
    v ∉ support r := by
  obtain ⟨s,_,_,rfl⟩ := (restrict_source unique).mp hr
  rw [without_support]
  exact fun hit => (Finset.mem_sdiff.mp hit).2 pinned

private theorem comparison_models {f : CNF Nat} {ps : Clause Nat} {extra : Option Lit}
    (unique : (ps.map Prod.fst).Nodup) (inside : ∀ l ∈ extra.toList,l.1 ∈ pinnedNames ps)
    {a : Nat → Bool} (yes : (core f ps).eval a = true) :
    ∃ b : Nat → Bool, (comparison f ps extra).1.eval b = true ∧
      ∀ r ∈ f.restrictList ps,∀ v ∈ support r,b v = a v := by
  cases extra with
  | none => exact ⟨a,by simpa [comparison,units] using yes,fun _ _ _ _ => rfl⟩
  | some l =>
    let b : Nat → Bool := Function.update a l.1 l.2
    have outside (r : Clause Nat) (hr : r ∈ f.restrictList ps) (v : Nat) (hv : v ∈ support r) :
        b v = a v := by
      have apart : v ≠ l.1 := by
        rintro rfl
        exact avoids unique hr (inside l (by simp)) hv
      exact Function.update_of_ne apart _ _
    have same : (core f ps).eval b = (core f ps).eval a := by
      apply CNF.eval_congr
      intro v seen
      obtain ⟨r,hr,pol,hv⟩ := CNF.mem_vars.mp seen
      exact outside r (core_mem.mp hr).1 v (support_mem.mpr ⟨(v,pol),hv,rfl⟩)
    exact ⟨b,by simp [comparison,units,CNF.eval_cons,Clause.eval_cons,Literal.eval,b,same.trans yes],outside⟩

private theorem quiet_of_extends {b : CNF Nat} (width : Binary b) {r : Clause Nat}
    (size : r.length = 3 ∧ (support r).card = 3)
    (extend : ∀ ps : Clause Nat, (ps.map Prod.fst).Nodup → (∀ l ∈ ps,l.1 ∈ support r) →
      ∃ a : Nat → Bool,b.eval a = true ∧ ∀ l ∈ ps,a l.1 = l.2) :
    tryRow b r = none := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp at size
  have unique : ([x,y,z].map (Prod.fst : Lit → Nat)).Nodup := by
    apply nodup_of_full_card
    simpa [support] using size
  have names : x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
    simpa [and_assoc] using unique
  have probeYes (p q s : Lit) (hp : p.1 ∈ support ([x,y,z] : Clause Nat))
      (hq : q.1 ∈ support ([x,y,z] : Clause Nat)) (hs : s.1 ∈ support ([x,y,z] : Clause Nat))
      (pq : p.1 ≠ q.1) (ps : p.1 ≠ s.1) (qs : q.1 ≠ s.1) : probe b p q s = true := by
    obtain ⟨a,yes,bits⟩ := extend [p.negate,q.negate,s] (by
      simpa [Std.Sat.Literal.negate] using And.intro (And.intro pq ps) qs) (by
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hs)
    apply (probe_iff width p q s).mpr
    have pBit : a p.1 = !p.2 := bits p.negate (by simp)
    have qBit : a q.1 = !q.2 := bits q.negate (by simp)
    exact ⟨a,yes,by simp [Literal.eval,pBit],
      by simp [Literal.eval,qBit],
      by simpa [Literal.eval] using bits s (by simp)⟩
  have hx : x.1 ∈ support ([x,y,z] : Clause Nat) := support_mem.mpr ⟨x,by simp,rfl⟩
  have hy : y.1 ∈ support ([x,y,z] : Clause Nat) := support_mem.mpr ⟨y,by simp,rfl⟩
  have hz : z.1 ∈ support ([x,y,z] : Clause Nat) := support_mem.mpr ⟨z,by simp,rfl⟩
  simp [tryRow,shorten,probeYes x y z hx hy hz names.1 names.2.1 names.2.2,
    probeYes x z y hx hz hy names.2.1 names.1 names.2.2.symm,
    probeYes y z x hy hz hx names.2.2 names.1.symm names.2.1.symm]

private theorem comparison_fixed {f : CNF Nat} (shape : LinearThree f) (triangle : NoTriangle f)
    {ps : Clause Nat} (unique : (ps.map Prod.fst).Nodup) (safe : Protected f ps)
    (extra : Option Lit) (inside : ∀ l ∈ extra.toList,l.1 ∈ pinnedNames ps) :
    Fixed (comparison f ps extra) := by
  intro r hr
  apply quiet_of_extends (comparison_binary f ps extra) (wide_size shape hr)
  intro pins names subset
  obtain ⟨a,yes,bits⟩ := layout_extends (core_layout shape triangle unique safe)
    (wide_reads_once shape triangle unique hr) pins subset names
  obtain ⟨b,fit,agree⟩ := comparison_models unique inside yes
  exact ⟨b,fit,fun l hl => (agree r (wide_mem.mp hr).1 l.1 (subset l hl)).trans (bits l hl)⟩

private theorem hits_superrow {a : Nat → Bool} {r s : Clause Nat} (subset : r ⊆ s)
    (yes : r.eval a = true) : s.eval a = true := by
  obtain ⟨l,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,subset used,bit⟩

private theorem comparison_covers {g : CNF Nat} (width : ∀ r ∈ g,r.length ≤ 3)
    (extra : Option Lit) {r : Clause Nat} (hr : r ∈ g) :
    (r ∈ wideRows g extra.toList ∧ 2 < r.length) ∨
      ∀ a : Nat → Bool,(comparison g extra.toList extra).1.eval a = true → r.eval a = true := by
  have cover (s : Clause Nat) (used : s ∈ g.restrictList extra.toList) (sub : s ⊆ r)
      (keeps : s = r ∨ s.length ≤ 2) :
      (r ∈ wideRows g extra.toList ∧ 2 < r.length) ∨
        ∀ a : Nat → Bool,(comparison g extra.toList extra).1.eval a = true → r.eval a = true := by
    by_cases short : s.length ≤ 2
    · apply Or.inr
      intro a yes
      have found : s ∈ (comparison g extra.toList extra).1 :=
        List.mem_append_right _ (core_mem.mpr ⟨used,short⟩)
      exact hits_superrow sub ((CNF.eval_eq_true_iff ..).mp yes s found)
    · obtain rfl := keeps.resolve_right short
      exact Or.inl ⟨wide_mem.mpr ⟨used,by omega⟩,by omega⟩
  cases extra with
  | none => exact cover r hr (fun _ => id) (.inl rfl)
  | some l =>
    by_cases pos : l ∈ r
    · apply Or.inr
      intro a yes
      have found : [l] ∈ (comparison g (some l).toList (some l)).1 :=
        List.mem_append_left _ (by simp [units])
      exact hits_superrow (by simpa using pos) ((CNF.eval_eq_true_iff ..).mp yes [l] found)
    · let s := r.filter fun q => decide (q ≠ (l.1,!l.2))
      have hs : s ∈ g.restrictList (some l).toList := by
        simpa [CNF.restrictList_cons] using (CNF.mem_restrict.mpr ⟨r,hr,by simpa using pos,rfl⟩ :
          s ∈ g.restrict l.1 l.2)
      apply cover s hs (fun _ hl => (List.mem_filter.mp hl).1)
      by_cases neg : (l.1,!l.2) ∈ r
      · have smaller : s.length < r.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨_,neg,by simp⟩
        have upper := width r hr
        exact .inr (by omega)
      · left
        apply List.filter_eq_self.mpr
        intro q hq
        exact decide_eq_true fun same => neg (same ▸ hq)

private theorem identify_restrictions (f : CNF Nat) (ps : Clause Nat) (extra : Option Lit) :
    (f.restrictList ps).restrictList extra.toList = f.restrictList (ps ++ extra.toList) := by
  induction ps generalizing f with
  | nil => rfl
  | cons l ps ih => simpa only [List.cons_append,CNF.restrictList_cons] using ih (f.restrict l.1 l.2)

theorem cofactor_core_satisfiable {f : CNF Nat} (shape : LinearThree f) (triangle : NoTriangle f)
    (ps : Clause Nat) (extra : Option Lit)
    (unique : ((ps ++ extra.toList).map Prod.fst).Nodup)
    (safe : Protected f (ps ++ extra.toList)) :
    (saturate (f.restrictList ps)).1.Satisfiable := by
  let g := f.restrictList ps
  let allPins := ps ++ extra.toList
  let t := comparison f allPins extra
  have inside : ∀ l ∈ extra.toList,l.1 ∈ pinnedNames allPins := by
    intro l hl
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_right ps hl))
  have stateEq : comparison g extra.toList extra = t := by
    simp only [comparison,core,wideRows,g,allPins,identify_restrictions,t]
  have cover (r : Clause Nat) (hr : r ∈ g) :
      (r ∈ t.2 ∧ 2 < r.length) ∨ ∀ a : Nat → Bool,t.1.eval a = true → r.eval a = true :=
    stateEq ▸ comparison_covers
      (fun _ hr => (LinearTwoPinMinimum.support_length_of_residual shape hr).symm.le.trans
        (residual_at_most_three shape hr)) extra hr
  obtain ⟨a,ha⟩ := layout_satisfiable (core_layout shape triangle unique safe)
  obtain ⟨b,hb,_⟩ := comparison_models unique inside ha
  refine ⟨b,saturated_binary_of_fixed (comparison_fixed shape triangle unique safe extra inside)
    (comparison_binary f allPins extra) ?_ ?_ b hb⟩
  · intro a yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact ((cover r (core_mem.mp hr).1).resolve_left
      (fun found => Nat.not_lt_of_ge (core_mem.mp hr).2 found.2)) a yes
  · intro r hr
    exact (cover r (wide_mem.mp hr).1).imp_left And.left

#print axioms cofactor_core_satisfiable

end CanonicalResidual.LocalBinary.TriangleFreeBarrier
