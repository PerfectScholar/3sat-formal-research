import ResidualFanoOverlapEqualPairRecoveryCatalog

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair.Recovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open EqualPair.Controls (siteAt outside source linkAt)
open Feedback (Base)
open OppositePair (Split splits)
open Projection (packet matchRow hasRow)

set_option maxHeartbeats 1850000
set_option maxRecDepth 6500

private theorem base_row_shape : ∀ r ∈ rowsAt (siteAt 0), r.length = 3 ∧ r.Nodup := by
  decide +kernel

private theorem packet_shape (i : Nat) {r : Clause Nat} (seen : r ∈ packet (siteAt i)) :
    r.length = 3 ∧ r.Nodup := by
  obtain ⟨names,used,clause⟩ := List.mem_flatMap.mp seen
  rw [site_renaming i,row_renaming] at used
  obtain ⟨original,part,rfl⟩ := List.mem_map.mp used
  obtain ⟨three,unique⟩ := base_row_shape original part
  have liftInjective : Function.Injective (lift i) := fun a b same => by
    simpa only [lower_lift] using congrArg (lower i) same
  have withSign (bit : Bool) : Function.Injective (fun v : Nat => (v,bit)) :=
    fun _ _ same => congrArg Prod.fst same
  have shape (bit : Bool) : ((original.map (lift i)).map (·,bit)).length = 3 ∧
      ((original.map (lift i)).map (·,bit)).Nodup :=
    ⟨by simpa only [List.length_map] using three,
      List.Nodup.map (withSign bit) (List.Nodup.map liftInjective unique)⟩
  simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at clause
  rcases clause with rfl | rfl
  · exact shape true
  · exact shape false

private theorem match_self (r : Clause Nat) : matchRow (r,r) = true := by
  have all : r.all r.contains = true :=
    List.all_eq_true.mpr (fun _ h => List.contains_iff_mem.mpr h)
  simp [matchRow,all]

theorem exterior_exact {n : Nat} {extra : CNF Nat} (binary : LocalBinary.Binary extra) :
    exterior (source n extra,catalog (source n extra)) = outside n extra := by
  let found := catalog (source n extra)
  have retained : (outside n extra).filter (fun r => !hasRow (Overlap.packetBank found,r)) =
      outside n extra := by
    apply List.filter_eq_self.mpr
    intro r used
    cases hit : hasRow (Overlap.packetBank found,r) with
    | false => rfl
    | true =>
      obtain ⟨z,part,matched⟩ := List.any_eq_true.mp hit
      obtain ⟨s,detected,inside⟩ := List.mem_flatMap.mp part
      have known := (catalog_mem binary).mp detected
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp known
      obtain ⟨three,unique⟩ := packet_shape i inside
      have included : z ⊆ r := fun l has =>
        List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp matched).1 l has)
      have count := List.Nodup.length_le_of_subset unique included
      have width := outside_width binary r used
      omega
  have removed : (Overlap.packetBank (Controls.sites n)).filter
      (fun r => !hasRow (Overlap.packetBank found,r)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r selected
    obtain ⟨used,passed⟩ := List.mem_filter.mp selected
    obtain ⟨s,known,inside⟩ := List.mem_flatMap.mp used
    have detected : s ∈ found := (catalog_mem binary).mpr known
    have hit : hasRow (Overlap.packetBank found,r) = true :=
      List.any_eq_true.mpr ⟨r,List.mem_flatMap.mpr ⟨s,detected,inside⟩,match_self r⟩
    simp [hit] at passed
  change ((outside n extra ++ Overlap.packetBank (Controls.sites n)).filter
    (fun r => !hasRow (Overlap.packetBank found,r))) = outside n extra
  rw [List.filter_append,retained,removed,List.append_nil]

private theorem link_in_frame {n i : Nat} {extra : CNF Nat} (hi : i < n)
    (binary : LocalBinary.Binary extra) {q : Base} (outer : q.1 = outside n extra) :
    linkAt i ⊆ HornHull.binaryPart (frame q) := by
  intro r seen
  have used : r ∈ outside n extra := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,seen⟩)
  have inBase : r ∈ q.1 := outer.symm ▸ used
  exact List.mem_filter.mpr ⟨List.mem_append_left _ inBase,decide_eq_true (outside_width binary r used)⟩

theorem raw_family_decides {n : Nat} (positive : 0 < n) {extra : CNF Nat}
    (binary : LocalBinary.Binary extra) :
    ∃ b, solve (source n extra) = some b ∧ (b = true ↔ (source n extra).Satisfiable) := by
  let f := source n extra
  let found := catalog f
  let q : Base := (exterior (f,found),locate found)
  have outer : q.1 = outside n extra := exterior_exact binary
  have size : siteAt 0 ∈ found := (catalog_mem binary).mpr
    (List.mem_map.mpr ⟨0,List.mem_range.mpr positive,rfl⟩)
  have nonempty : q.2 ≠ [] := by
    intro empty
    have covered := congrArg List.length empty
    have count : found.length = 0 := by simpa [q,locate] using covered
    have zero := List.length_eq_zero_iff.mp count
    simp [zero] at size
  have agrees : ∀ p ∈ q.2, (choose (((context q).1,some 0),p)).isSome = true := by
    intro p used
    have known : p.1 ∈ Controls.sites n := (catalog_mem binary).mp (located_iff.mp used).1
    obtain ⟨i,hi,same⟩ := List.mem_map.mp known
    let s : Split := (8*i+1,8*i+2,0,8*i+3)
    have shape : s ∈ splits p.1 := by rw [← same]; simp [splits,siteAt,s]
    have equalPair : equal ((context q).1,s.1,s.2.1) = true := by
      apply (equal_exact (Obstruction.binary_width (frame q)) _ _).mpr
      intro a model
      exact (Overlap.link_exact a (8*i+1) (8*i+2)).mp
        (Feedback.Cofactor.Saturation.model_of_subset
          (link_in_frame (List.mem_range.mp hi) binary outer) model)
    have fits : (some 0 : Option Nat).elim true (fun k => touches (k,p.2,s)) = true :=
      (touches_exact 0 p.2 s).mpr (Or.inr (Or.inl rfl))
    exact choose_covered (q := (((context q).1,some 0),p)) shape equalPair fits
  have shared := preferred_if_shared (q := context q) (v := 0) nonempty agrees
  have narrow : LocalBinary.Binary q.1 := outer.symm ▸ outside_width binary
  have answered : (solve f).isSome = true := by
    change (decidePrepared (compile q)).isSome = true
    cases choice : preferred (context q) with
    | none => simp [choice] at shared
    | some v => exact covered_decision narrow nonempty choice
  cases result : solve f with
  | none => simp [result] at answered
  | some b => exact ⟨b,rfl,solve_exact result⟩

theorem raw_family_opposite_decisions {n : Nat} (positive : 0 < n) :
    solve (source n []) = some true ∧ solve (source n Controls.conflicts) = some false := by
  have empty : LocalBinary.Binary [] := fun _ h => (List.not_mem_nil h).elim
  have narrow : LocalBinary.Binary Controls.conflicts := by
    change ∀ r ∈ Controls.conflicts,r.length ≤ 2
    decide +kernel
  obtain ⟨good,yes,goodExact⟩ := raw_family_decides positive empty
  obtain ⟨bad,no,badExact⟩ := raw_family_decides positive narrow
  have sat : good = true := goodExact.mpr (Controls.family_satisfiable n)
  have unsat : bad = false :=
    Bool.eq_false_iff.mpr (fun h => Controls.family_conflict positive (badExact.mp h))
  exact ⟨yes.trans (congrArg some sat),no.trans (congrArg some unsat)⟩

theorem raw_family_polynomial_decision :
    ComputableInPolyTime solve encCNF (encOption encBool) ∧
    ∀ (n : Nat) (extra : CNF Nat), 0 < n → LocalBinary.Binary extra →
      ∃ b, solve (source n extra) = some b ∧ (b = true ↔ (source n extra).Satisfiable) :=
  ⟨solve_poly,fun _ _ positive binary => raw_family_decides positive binary⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair.Recovery
