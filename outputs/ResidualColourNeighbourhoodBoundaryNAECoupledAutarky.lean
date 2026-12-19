import ResidualColourNeighbourhoodBoundaryNAEGuidedAutarkyNative
import ResidualColourNeighbourhoodBoundaryNAECappedCutHardness

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky

open Cslib.Logic.PL Cslib.Complexity CappedCut
open GuidedAutarky (Names)
open PrefixAutarky (Neutral)
open TwoTerminal (mem_local)

set_option maxRecDepth 21500
set_option maxHeartbeats 6800000

def links (pins : Nat) : Formula :=
  (List.range (pairCount pins)).flatMap fun i =>
    ((List.range (pairCount pins)).filter (fun j => i != j)).map (fun j => spoke (2*j) i)

def coupled (pins cap : Nat) (f : Formula) : Formula := pad pins cap f ++ links pins

theorem mem_links {pins : Nat} {r : Row} :
    r ∈ links pins ↔ ∃ i < pairCount pins, ∃ j < pairCount pins, i ≠ j ∧ r = spoke (2*j) i := by
  simp only [links,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    bne_iff_ne, and_assoc]
  constructor
  · rintro ⟨i,hi,j,hj,diff,rfl⟩
    exact ⟨i,hi,j,hj,diff,rfl⟩
  · rintro ⟨i,hi,j,hj,diff,rfl⟩
    exact ⟨i,hi,j,hj,diff,rfl⟩

theorem pad_sub {pins cap : Nat} {f : Formula} : pad pins cap f ⊆ coupled pins cap f :=
  fun _ used => List.mem_append_left _ used

theorem mem_link {pins cap : Nat} {f : Formula} {i j : Nat} (hi : i < pairCount pins)
    (hj : j < pairCount pins) (diff : i ≠ j) : spoke (2*j) i ∈ coupled pins cap f :=
  List.mem_append_right _ (mem_links.mpr ⟨i,hi,j,hj,diff,rfl⟩)

theorem coupled_positive {pins cap : Nat} {f : Formula} (positive : OneSAT.positiveCheck f = true) :
    OneSAT.positiveCheck (coupled pins cap f) = true := by
  apply (OneSAT.positiveCheck_iff _).mpr
  intro r used l listed
  rcases List.mem_append.mp used with old | added
  · exact (OneSAT.positiveCheck_iff _).mp (pad_positive positive) r old l listed
  · obtain ⟨i,_,j,_,_,rfl⟩ := mem_links.mp added
    simp only [spoke,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl <;> rfl

theorem coupled_shape {pins cap : Nat} {f : Formula} (shape : f.IsExactThreeDistinct) :
    (coupled pins cap f).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_append.mp used with old | added
  · exact (pad_shape shape) r old
  · obtain ⟨i,_,j,_,diff,rfl⟩ := mem_links.mp added
    have first : 2*j ≠ 2*i := by omega
    have next : 2*j ≠ 2*i+1 := by omega
    simp [Clause.IsExactThreeDistinct,spoke,first,next]

private theorem source_model (pins cap : Nat) {f : Formula} {a : Nat → Bool}
    (valid : f.evalNAE a = true) : (pad pins cap f).evalNAE (extend pins cap a) = true := by
  apply (FourBoundary.Affine.Joint.Mixed.nae_append ..).mpr
  constructor
  · have same : extend pins cap a ∘ CappedCut.rename pins cap = a := funext (extend_renamed pins cap a)
    simpa [shifted,same] using valid
  · apply (models_iff ..).mpr
    intro r listed
    obtain ⟨x,_,rows⟩ := List.mem_flatMap.mp listed
    obtain ⟨i,j,rfl⟩ := List.mem_map.mp rows
    exact extend_spoke a (List.mem_range.mp j)

theorem coupled_sat (pins cap : Nat) (f : Formula) :
    (coupled pins cap f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,valid⟩
    exact (pad_sat ..).mp ⟨a,((FourBoundary.Affine.Joint.Mixed.nae_append ..).mp valid).1⟩
  · rintro ⟨a,valid⟩
    refine ⟨extend pins cap a,(FourBoundary.Affine.Joint.Mixed.nae_append ..).mpr ⟨source_model pins cap valid,?_⟩⟩
    apply (models_iff ..).mpr
    intro r used
    obtain ⟨i,hi,j,_,_,rfl⟩ := mem_links.mp used
    exact extend_spoke a hi

theorem coupled_vars {pins cap : Nat} {f : Formula} {x : Nat} :
    x ∈ (coupled pins cap f).vars ↔ x ∈ (pad pins cap f).vars := by
  constructor
  · intro live
    obtain ⟨r,used,b,atRow⟩ := CNF.mem_vars.mp live
    rcases List.mem_append.mp used with old | added
    · exact CNF.mem_vars.mpr ⟨r,old,b,atRow⟩
    · obtain ⟨i,hi,j,hj,_,rfl⟩ := mem_links.mp added
      have coord := List.mem_map_of_mem (f := Prod.fst) atRow
      simp only [spoke,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at coord
      have near : x < offset pins cap := by
        unfold offset hubCount
        omega
      exact ground_live pins cap f near
  · intro live
    obtain ⟨r,row,b,l⟩ := CNF.mem_vars.mp live
    exact CNF.mem_vars.mpr ⟨r,pad_sub row,b,l⟩

private def Shares (f : Formula) (h : Names) : Prop :=
  ∀ r ∈ f, ∀ x ∈ r.map Prod.fst, x ∈ h → ∃ y ∈ r.map Prod.fst, y ∈ h ∧ y ≠ x

theorem neutral_shares {f : Formula} {h : Names} (positive : OneSAT.positiveCheck f = true)
    (neutral : Neutral f h) : Shares f h := by
  obtain ⟨a,each⟩ := GuidedAutarky.positive_neutral_witness positive neutral
  intro r used x occurs inside
  obtain ⟨lit,atRow,eq⟩ := List.mem_map.mp occurs
  have signs := (OneSAT.positiveCheck_iff f).mp positive r used
  have row := mem_local.mpr ⟨used,lit,atRow,by simpa [eq] using inside⟩
  obtain ⟨left,right⟩ := (AffineSubsumption.mix_literals ..).mp (each r row)
  have witness : ∃ l ∈ GuidedAutarky.project h r, l.eval a = !(a x) := by
    cases val : a x
    · simpa [val] using left
    · simpa [val] using right
  obtain ⟨l,inProjection,value⟩ := witness
  obtain ⟨occurs,kept⟩ := GuidedAutarky.mem_project.mp inProjection
  refine ⟨l.1,List.mem_map_of_mem occurs,kept,?_⟩
  intro same
  rw [Literal.eval,signs l occurs,same] at value
  cases val : a x <;> simp [val] at value

private theorem spoke_names (x i : Nat) : (spoke x i).map Prod.fst = [x,2*i,2*i+1] := rfl

private theorem spare_reserve {pins cap : Nat} {h : Names} (small : h.length ≤ pins) :
    ∃ x ∈ reserves pins cap, x ∉ h := by
  by_contra! no
  have len := (reserves_unique pins cap).length_le_of_subset no
  rw [reserves_length] at len
  have reserve := reserve_enough pins cap
  omega

theorem neutral_support_lower {pins cap : Nat} {f : Formula} {h : Names}
    (positive : OneSAT.positiveCheck f = true) (live : h ⊆ (coupled pins cap f).vars)
    (nonempty : h ≠ []) (neutral : Neutral (coupled pins cap f) h) : pins < h.length := by
  by_contra! small
  have shared := neutral_shares (coupled_positive positive) neutral
  obtain ⟨w,worker,off⟩ := spare_reserve (cap := cap) small
  have workerIn : w ∈ workers pins cap f := List.mem_append_left _ worker
  have pairClosure (i : Nat) (hi : i < pairCount pins) :
      2*i ∈ h ∨ 2*i+1 ∈ h → 2*i ∈ h ∧ 2*i+1 ∈ h := by
    intro used
    have seen := pad_sub (mem_spoke workerIn hi)
    obtain a | b := used
    · obtain ⟨y,here,hy,diff⟩ := shared _ seen (2*i) (by simp [spoke_names]) a
      have eq : y = 2*i+1 := by
        simp only [spoke_names,List.mem_cons,List.not_mem_nil,or_false] at here
        rcases here with same | same | same
        · exact (off (same ▸ hy)).elim
        · exact (diff same).elim
        · exact same
      exact ⟨a,eq ▸ hy⟩
    · obtain ⟨y,here,hy,diff⟩ := shared _ seen (2*i+1) (by simp [spoke_names]) b
      have eq : y = 2*i := by
        simp only [spoke_names,List.mem_cons,List.not_mem_nil,or_false] at here
        rcases here with same | same | same
        · exact (off (same ▸ hy)).elim
        · exact same
        · exact (diff same).elim
      exact ⟨eq ▸ hy,b⟩
  obtain ⟨x,hit⟩ := List.exists_mem_of_ne_nil h nonempty
  have hub : ∃ v < hubCount pins, v ∈ h := by
    by_cases isHub : x < hubCount pins
    · exact ⟨x,isHub,hit⟩
    · have around := live_worker (coupled_vars.mp (live hit)) (by omega)
      have seen := pad_sub (mem_spoke around (i := 0) (by simp [pairCount]))
      obtain ⟨v,inRow,used,diff⟩ := shared _ seen x (by simp [spoke_names]) hit
      have vsmall : v < hubCount pins := by
        simp only [spoke_names,List.mem_cons,List.not_mem_nil,or_false] at inRow
        obtain rfl | val | val := inRow
        · exact (diff rfl).elim
        · have := hubs_enough pins
          unfold hubCount pairCount
          omega
        · unfold hubCount pairCount
          omega
      exact ⟨v,vsmall,used⟩
  obtain ⟨v,isHub,used⟩ := hub
  let j := v/2
  have hj : j < pairCount pins := by unfold j hubCount at *; omega
  have coords : v = 2*j ∨ v = 2*j+1 := by unfold j; omega
  have jSelected := pairClosure j hj (by rcases coords with eq | eq; exact .inl (eq ▸ used); exact .inr (eq ▸ used))
  have each (i : Nat) (hi : i < pairCount pins) : 2*i ∈ h ∧ 2*i+1 ∈ h := by
    by_cases eq : i = j
    · simpa [eq] using jSelected
    · have seen := mem_link (cap := cap) (f := f) hi hj eq
      obtain ⟨y,here,hy,diff⟩ := shared _ seen (2*j) (by simp [spoke_names]) jSelected.1
      apply pairClosure i hi
      simp only [spoke_names,List.mem_cons,List.not_mem_nil,or_false] at here
      rcases here with same | same | same
      · exact (diff same).elim
      · exact .inl (same ▸ hy)
      · exact .inr (same ▸ hy)
  have all : List.range (hubCount pins) ⊆ h := by
    intro v hv
    have bound := List.mem_range.mp hv
    have i : v/2 < pairCount pins := by unfold hubCount at bound; omega
    have vals := each (v/2) i
    have coord : v = 2*(v/2) ∨ v = 2*(v/2)+1 := by omega
    rcases coord with eq | eq
    · exact eq.symm ▸ vals.1
    · exact eq.symm ▸ vals.2
  have length := List.nodup_range.length_le_of_subset all
  rw [List.length_range] at length
  have enough := hubs_enough pins
  omega

theorem pair_stuck {pins cap : Nat} {f : Formula} (large : 2 ≤ pins)
    (positive : OneSAT.positiveCheck f = true) :
    pairReduce (coupled pins cap f) = coupled pins cap f := by
  let g := coupled pins cap f
  have none : pairAccepted g = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p used
    obtain ⟨listed,passed⟩ := List.mem_filter.mp used
    have both := TwoBoundary.pairs_live listed
    have neutral : Neutral g (pairScope p) := by
      simp only [pairAccepts,Bool.or_eq_true] at passed
      rcases passed with a | b
      · exact pairTest_neutral a
      · exact pairTest_neutral b
    have live : pairScope p ⊆ g.vars := by
      intro x occurs
      simp only [pairScope,List.mem_cons,List.not_mem_nil,or_false] at occurs
      rcases occurs with rfl | rfl
      · exact both.1
      · exact both.2
    have lower := neutral_support_lower positive live (by simp [pairScope]) neutral
    simp [pairScope] at lower
    omega
  change TwoTerminal.outsideRows g (pairMask g) = g
  simp [pairMask,none,TwoTerminal.outsideRows,TwoTerminal.touches]

#print axioms coupled_positive
#print axioms coupled_shape
#print axioms coupled_sat
#print axioms coupled_vars
#print axioms neutral_support_lower
#print axioms pair_stuck

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky
