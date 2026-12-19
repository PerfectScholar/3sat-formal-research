import ResidualFourLiteralCollapsePadding
import ResidualFourLiteralCollapseMixedTable
import ResidualPolarityChange

namespace CanonicalResidual.FourLiteralCollapse.Mixed

open Cslib.Logic.PL AutarkyWidth
open DenseLinearPadding (home localName)
open DistinctSupports (support)
open TwoPivotScope (Scoped ForeignPair)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1350000

def mask (n : Nat) : Bool := n % 16 == 4

def pad (f : CNF Nat) : CNF Nat := PolarityChange.formula mask (Padding.pad f)

def gadget (v : Nat) : CNF Nat := MixedTable.table.relabel (localName v)

private theorem local_inj (v : Nat) : Function.Injective (localName v) :=
  fun _ _ h => Nat.add_left_cancel h

theorem gadget_twist (v : Nat) : gadget v = PolarityChange.formula mask (Padding.gadget v) := by
  simp only [gadget,Padding.gadget,MixedTable.table,PolarityChange.formula,CNF.relabel,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r hr
  simp only [Clause.relabel,PolarityChange.row,List.map_map,Function.comp_def,Prod.map]
  apply List.map_congr_left
  intro l hl
  have small := PaddingTable.range hr hl
  have slot : localName v l.1 % 16 = l.1 := by unfold localName home; omega
  simp only [PolarityChange.lit,mask,slot]
  by_cases same : l.1 = 4 <;> simp [same,signedValue]

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable :=
  (PolarityChange.formula_sat mask (Padding.pad f)).trans (Padding.pad_sat f)

theorem same_geometry (f : CNF Nat) :
    (pad f).map (List.map Prod.fst) = (Padding.pad f).map (List.map Prod.fst) := by
  simp [pad,PolarityChange.formula,PolarityChange.row,PolarityChange.lit,List.map_map,Function.comp_def]

theorem pad_linear {f : CNF Nat} (shape : HornPair.LinearThree f) : HornPair.LinearThree (pad f) := by
  have old := Padding.pad_linear shape
  constructor
  · intro r used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    rw [PolarityChange.support_row]
    simpa [PolarityChange.row] using old.1 s hs
  · intro r hr s hs different
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    rw [PolarityChange.support_row,PolarityChange.support_row]
    exact old.2 a ha b hb (fun eq => different (by rw [eq]))

private theorem scopes (v : Nat) : ∀ r ∈ gadget v,Scoped (↑(Padding.names v) : Set Nat) r := by
  intro r hr l hl
  rw [gadget_twist] at hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  exact Padding.gadget_scoped v s hs k hk

private theorem own {f : CNF Nat} {u : Nat} (used : u ∈ f.distinctVars) : gadget u ⊆ pad f := by
  rw [gadget_twist]
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact List.mem_map_of_mem (Padding.own used hs)

private theorem separated {f : CNF Nat} (shape : HornPair.LinearThree f) (v : Nat) :
    ∀ r ∈ pad f,r ∈ gadget v ∨ ForeignPair (↑(Padding.names v) : Set Nat) r := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  rcases Padding.pad_separated shape v s hs with near | ⟨a,ha,b,hb,offA,offB,apart⟩
  · rw [gadget_twist]
    exact .inl (List.mem_map_of_mem near)
  · exact .inr ⟨PolarityChange.lit mask a,List.mem_map_of_mem ha,
      PolarityChange.lit mask b,List.mem_map_of_mem hb,offA,offB,apart⟩

private theorem one_witness (v : Nat) {p : Nat} (hp : p < 9) :
    ∃ r ∈ TwoPivotScope.step (localName v p) (gadget v),
      UniqueWidthFour (TwoPivotScope.step (localName v p) (gadget v)) r := by
  let g := TwoPivotScope.step p MixedTable.table
  have hit := List.all_eq_true.mp MixedTable.one_witness p (List.mem_range.mpr hp)
  obtain ⟨r,hr,out⟩ := List.any_eq_true.mp hit
  have parts := Bool.and_eq_true_iff.mp out
  unfold gadget
  rw [TwoPivotScope.relabel_step (local_inj v)]
  refine ⟨r.relabel (localName v),List.mem_map_of_mem hr,?_⟩
  refine ⟨by simpa [Clause.relabel] using beq_iff_eq.mp parts.1,?_⟩
  intro s hs same
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  simp only [PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.support_relabel,
    Finset.image_inj (local_inj v)] at same
  have eq : a = r := (of_decide_eq_true (List.all_eq_true.mp parts.2 a ha)).resolve_right (fun ne => ne same)
  rw [eq]

private theorem twice_witness (v : Nat) {p q : Nat} (hp : p < 9) (hq : q < 9) (ne : p ≠ q) :
    ∃ r ∈ TwoPivotScope.step (localName v q) (TwoPivotScope.step (localName v p) (gadget v)),5 ≤ r.length := by
  have hit := List.all_eq_true.mp (List.all_eq_true.mp MixedTable.distinct_pairs_wide p
    (List.mem_range.mpr hp)) q (List.mem_range.mpr hq)
  have existsWide : ∃ r ∈ TwoPivotScope.step q (TwoPivotScope.step p MixedTable.table),5 ≤ r.length := by
    simpa [ne] using hit
  obtain ⟨r,hr,w⟩ := existsWide
  unfold gadget
  rw [TwoPivotScope.relabel_step (local_inj v),TwoPivotScope.relabel_step (local_inj v)]
  exact ⟨r.relabel (localName v),List.mem_map_of_mem hr,by simpa [Clause.relabel] using w⟩

theorem pad_pair_wide {f : CNF Nat} (shape : HornPair.LinearThree f) {p q : Nat} (hp : p ∈ (pad f).vars) :
    ∃ r ∈ projected (pad f) p q,4 ≤ r.length := by
  have fromOriginal : p ∈ (Padding.pad f).vars := by
    simpa only [pad,PolarityChange.vars_formula] using hp
  obtain ⟨v,hv,cell⟩ := Padding.name_owner fromOriginal
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp cell
  have clean (r : Row) (used : r ∈ pad f) : r.Nodup := by
    obtain ⟨len,names⟩ := (pad_linear shape).1 r used
    have counts : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
      rw [List.length_map,len]
      exact names
    exact (show (r.map Prod.fst).Nodup from Multiset.toFinset_card_eq_card_iff_nodup.mp counts).of_map _
  apply Padding.scope_wide (S := (↑(Padding.names v) : Set Nat)) cell (own hv) (scopes v) (separated shape v) clean
  · simpa only [← eq] using one_witness v (Finset.mem_range.mp hk)
  · intro qInside different
    obtain ⟨j,hj,qNamed⟩ := Finset.mem_image.mp qInside
    have apart : k ≠ j := fun same => different (eq.symm.trans (same.symm ▸ qNamed))
    simpa only [eq,qNamed] using twice_witness v (Finset.mem_range.mp hk) (Finset.mem_range.mp hj) apart

theorem pad_declines {f : CNF Nat} (shape : HornPair.LinearThree f) : pick (pad f) = none :=
  Padding.declines_of_wide (fun _ _ => pad_pair_wide shape)

theorem greatest_empty (f : CNF Nat) (bit : Bool) : (UniformAutarky.greatest (pad f) bit).toFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p chosen
  let chosenGlobal := (UniformAutarky.greatest (pad f) bit).toFinset
  have live := List.mem_toFinset.mp (UniformAutarky.greatest_within (pad f) bit chosen)
  have old : p ∈ (Padding.pad f).vars := by simpa only [pad,PolarityChange.vars_formula] using live
  obtain ⟨v,hv,belongs⟩ := Padding.name_owner old
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp belongs
  let chosenLocal := MixedTable.table.vars.toFinset.filter (fun w => localName v w ∈ chosenGlobal)
  have hasK : k ∈ MixedTable.table.vars := by
    have range : (List.range 9).all (fun w => MixedTable.table.vars.contains w) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp range k (Finset.mem_range.mp hk |> List.mem_range.mpr))
  have safe : Autarky MixedTable.table chosenLocal (fun _ => bit) := by
    intro row used touch
    obtain ⟨l,hl,selected⟩ := touch
    have usedWide : row.relabel (localName v) ∈ pad f := own hv (List.mem_map_of_mem used)
    obtain ⟨m,hm,paid,value⟩ := UniformAutarky.greatest_sound (pad f) bit _ usedWide
      ⟨(localName v l.1,l.2),List.mem_map_of_mem (f := Prod.map (localName v) id) hl,(Finset.mem_filter.mp selected).2⟩
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    have present : n.1 ∈ MixedTable.table.vars := CNF.mem_vars.mpr ⟨row,used,n.2,by simpa using hn⟩
    exact ⟨n,hn,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr present,paid⟩,value⟩
  have hit := UniformAutarky.greatest_contains safe (Finset.filter_subset _ _)
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hasK,chosen⟩ : k ∈ chosenLocal)
  simp [MixedTable.uniform_empty] at hit

theorem uniform_fixed (f : CNF Nat) : UniformAutarky.prepare (pad f) = pad f :=
  UniformAutarky.prepare_of_fixed ((UniformAutarky.step_eq_iff_empty ..).mpr (greatest_empty f true))
    ((UniformAutarky.step_eq_iff_empty ..).mpr (greatest_empty f false))

end CanonicalResidual.FourLiteralCollapse.Mixed
