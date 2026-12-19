import ResidualColourNeighbourhoodBoundaryNAEAffineGuideResidualProduct
import Mathlib.Data.Fintype.Pi

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ResidualProduct

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board)
open PhaseJoin.Cofactor
open TwoTerminal (Names localRows)
open RankSearch (System phase phase_exact phase_cancel append_holds)
open PhaseJoin.AffineClauseLearning (pin pin_exact)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (projected_preserves)

set_option maxRecDepth 22800
set_option maxHeartbeats 6300000

def HasLocalCountermodel (s : Board) (h : Names) : Prop :=
  ∃ a : Assignment, (marginal s h).Holds a ∧ (localRows s.2 h).evalNAE a ≠ true

theorem groups_unique (f : Formula) : (groups f).Nodup :=
  TwoTerminal.SignedIncidence.Components.discover_nodup _

/-- For an exact product, any global affine certificate requires at least one
    equation per component that its marginal still admits a bad model for. -/
theorem global_guide_lower {s : Board} {es : System} (exactProduct : ProductExact s)
    (bad : ∀ h ∈ groups s.2, HasLocalCountermodel s h)
    (cover : Covers (es ++ s.1) s.2) : (groups s.2).length ≤ es.length := by
  classical
  obtain ⟨⟨good,valid⟩,all⟩ := cover
  obtain ⟨extraGood,baseGood⟩ := (append_holds ..).mp valid
  let blocks := groups s.2
  let counter (h : Names) (listed : h ∈ blocks) : Assignment := (bad h listed).choose
  let pick (bits : Fin blocks.length → Bool) (h : Names) : Assignment :=
    if listed : h ∈ blocks then
      if bits ⟨blocks.idxOf h,List.idxOf_lt_length_of_mem listed⟩ then counter h listed else good
    else good
  have fits (bits : Fin blocks.length → Bool) (h : Names) (listed : h ∈ blocks) :
      (marginal s h).Holds (pick bits h) := by
    have keep : (marginal s h).Holds good := projected_preserves baseGood h
    have off := (bad h listed).choose_spec.1
    by_cases bit : bits ⟨blocks.idxOf h,List.idxOf_lt_length_of_mem listed⟩ = true
    · simpa only [pick,dite_eq_left listed,ite_eq_left bit] using off
    · simpa only [pick,dite_eq_left listed,ite_eq_right bit] using keep
  have instanceFor (bits : Fin blocks.length → Bool) :
      ∃ a, s.1.Holds a ∧ ∀ h ∈ blocks,∀ v ∈ h, a v = pick bits h v :=
    glue_product exactProduct (pick bits) (fits bits)
  let realize (bits : Fin blocks.length → Bool) : Assignment := (instanceFor bits).choose
  have onBlock (bits : Fin blocks.length → Bool) (i : Fin blocks.length) (v : Nat)
      (inside : v ∈ blocks[i.val]) :
      realize bits v = if bits i then counter (blocks[i.val]) (List.getElem_mem i.isLt) v else good v := by
    have slot : blocks.idxOf (blocks[i.val]) = i.val := (groups_unique s.2).idxOf_getElem _ i.isLt
    have hit := (instanceFor bits).choose_spec.2 _ (List.getElem_mem i.isLt) v inside
    unfold pick at hit
    rw [dite_eq_left (List.getElem_mem i.isLt)] at hit
    have same : (⟨blocks.idxOf (blocks[i.val]),List.idxOf_lt_length_of_mem (List.getElem_mem i.isLt)⟩ :
        Fin blocks.length) = i := Fin.ext slot
    rw [same] at hit
    cases on : bits i <;> simpa [on,realize] using hit
  let signature (bits : Fin blocks.length → Bool) (j : Fin es.length) : Bool :=
    phase (es[j.val]'j.isLt) (realize bits)
  have injective : Function.Injective signature := by
    intro f g same
    funext i
    by_contra different
    let z := good + realize f + realize g
    have baseZ : s.1.Holds z :=
      (isPolymorphism_parity_iff.mp s.1.isPolymorphism_parity) _ baseGood
        _ (instanceFor f).choose_spec.1 _ (instanceFor g).choose_spec.1
    have extraZ : es.Holds z := by
      intro e used
      obtain ⟨j,bound,atJ⟩ := List.mem_iff_getElem.mp used
      have equal : phase e (realize f) = phase e (realize g) := by
        have hit := congrFun same (⟨j,bound⟩ : Fin es.length)
        change phase (es[j]'bound) (realize f) = phase (es[j]'bound) (realize g) at hit
        simpa only [atJ] using hit
      exact (phase_exact ..).mp ((phase_cancel (a := good) equal).trans ((phase_exact ..).mpr (extraGood e used)))
    have seen : blocks[i.val] ∈ groups s.2 := List.getElem_mem i.isLt
    apply (bad _ seen).choose_spec.2
    apply (models_iff ..).mpr
    intro r raw
    have mix := (models_iff ..).mp (all z ((append_holds ..).mpr ⟨extraZ,baseZ⟩)) r (TwoTerminal.mem_local.mp raw).1
    have values (l : Lit) (used : l ∈ r) : z l.1 = counter _ seen l.1 := by
      have inBlock := row_lives_in_group seen raw used
      change good l.1 + realize f l.1 + realize g l.1 = counter _ seen l.1
      rw [onBlock f i l.1 inBlock,onBlock g i l.1 inBlock]
      cases hf : f i <;> cases hg : g i <;> cases a : good l.1 <;>
        cases b : counter _ seen l.1 <;> simp_all [Bool.add_eq_xor]
    exact (PrefixAutarky.mix_congr values).mp mix
  have card := Fintype.card_le_of_injective signature injective
  have count : 2^blocks.length ≤ 2^es.length := by simpa [Fintype.card_fun] using card
  by_contra! smaller
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) smaller)) count

theorem factor_search_gap {k : Nat} {s : Board} (width : ∀ r ∈ s.2,r.length ≤ 3)
    (legal : ∀ r ∈ s.2,r ≠ []) (test : independent s = true)
    (bad : ∀ h ∈ groups s.2, HasLocalCountermodel s h)
    (guides : ∀ h ∈ groups s.2, RankSearch.Guides k (localBoard s h))
    (less : k < (groups s.2).length) :
    certified k s = true ∧ RankSearch.check k s = false := by
  refine ⟨certified_complete width legal test guides,Bool.eq_false_of_not_eq_true ?_⟩
  intro yes
  obtain ⟨es,limit,cover⟩ := RankSearch.check_sound k s yes
  exact (Nat.not_le_of_lt less) ((global_guide_lower ((independent_exact s).mp test) bad cover).trans limit)

def localVisits (k : Nat) (s : Board) : Nat :=
  ((groups s.2).map (fun h => RankSearch.visits k (localBoard s h))).sum

theorem local_visits_bound (k : Nat) (s : Board) :
    2 * localVisits k s + (groups s.2).length ≤ (groups s.2).length * 3^(k+1) := by
  have count (hs : List Names) :
      2 * (hs.map (fun h => RankSearch.visits k (localBoard s h))).sum + hs.length ≤
        hs.length * 3^(k+1) := by
    induction hs with
    | nil => simp
    | cons h rest ih =>
      have one := RankSearch.visits_bound k (localBoard s h)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact count _

def ternaryCount (f : Formula) : Nat := (f.filter (fun r => r.length == 3)).length

/-- A witness needs at most one additional equation per ternary row. Binary
    rows are already mixed throughout the selected parity chart. -/
theorem guides_by_ternary_rows {s : Board} (charted : RankSearch.Charted s)
    (width : ∀ r ∈ s.2,r.length ≤ 3) (sat : FourBoundary.Affine.BoardSat s) :
    RankSearch.Guides (ternaryCount s.2) s := by
  classical
  obtain ⟨a,base,raw⟩ := sat
  let ternary := s.2.filter (fun r => r.length == 3)
  have valid (r : Row) (listed : r ∈ ternary) : ∃ l ∈ r,l.eval a = true :=
    ((AffineSubsumption.mix_literals ..).mp ((models_iff ..).mp raw r (List.mem_filter.mp listed).1)).1
  let select (r : Row) : RankSearch.Eqn :=
    if listed : r ∈ ternary then pin (valid r listed).choose else ⟨[],false⟩
  let restrictions := ternary.map select
  have count : restrictions.length = ternaryCount s.2 := List.length_map _
  refine ⟨restrictions,count.le,⟨a,(append_holds ..).mpr ⟨?_,base⟩⟩,?_⟩
  · intro e used
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp used
    have on := (pin_exact ..).mpr (valid r listed).choose_spec.2
    simpa [select,listed] using on
  · intro b model
    obtain ⟨known,baseB⟩ := (append_holds ..).mp model
    apply (models_iff ..).mpr
    intro r used
    have short := width r used
    have wasMixed := (models_iff ..).mp raw r used
    have parity := baseB (rowEquation r) (charted (List.mem_map_of_mem used))
    rcases r with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
    · simp [Mix,Clause.eval_nil] at wasMixed
    · obtain ⟨⟨l,hl,on⟩,⟨m,hm,off⟩⟩ := (AffineSubsumption.mix_literals ..).mp wasMixed
      have eq := (List.mem_singleton.mp hl).trans (List.mem_singleton.mp hm).symm
      rw [← eq,on] at off
      contradiction
    · exact (binary_chart ..).mp parity
    · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
      subst tail
      have listed : [u,v,w] ∈ ternary := List.mem_filter.mpr ⟨used,rfl⟩
      have hold := known (select [u,v,w]) (List.mem_map_of_mem listed)
      have on : ((valid [u,v,w] listed).choose).eval b = true := by
        apply (pin_exact ..).mp
        simpa [select,listed] using hold
      have even := (ternary_chart ..).mp parity
      apply (AffineSubsumption.mix_literals ..).mpr
      refine ⟨⟨_,(valid [u,v,w] listed).choose_spec.1,on⟩,?_⟩
      cases hu : u.eval b
      · exact ⟨u,by simp,hu⟩
      cases hv : v.eval b
      · exact ⟨v,by simp,hv⟩
      exact ⟨w,by simp,by simpa [hu,hv,Bool.add_eq_xor] using even⟩

theorem complete_at_component_width {s : Board} {k : Nat} (charted : RankSearch.Charted s)
    (width : ∀ r ∈ s.2,r.length ≤ 3) (legal : ∀ r ∈ s.2,r ≠ []) (test : independent s = true)
    (small : ∀ h ∈ groups s.2,ternaryCount (localRows s.2 h) ≤ k) :
    certified k s = true ↔ FourBoundary.Affine.BoardSat s := by
  refine ⟨certified_sound,fun ⟨a,model⟩ => certified_complete width legal test ?_⟩
  intro h listed
  have board := local_of_charted_model charted model h
  have inherited : RankSearch.Charted (localBoard s h) := fun _ eq => List.mem_append_left _ eq
  have localWidth : ∀ r ∈ (localBoard s h).2,r.length ≤ 3 :=
    fun r used => width r (TwoTerminal.mem_local.mp used).1
  obtain ⟨es,limit,works⟩ := guides_by_ternary_rows inherited localWidth ⟨a,board⟩
  exact ⟨es,limit.trans (small h listed),works⟩

#print axioms global_guide_lower
#print axioms factor_search_gap
#print axioms local_visits_bound
#print axioms complete_at_component_width

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ResidualProduct
