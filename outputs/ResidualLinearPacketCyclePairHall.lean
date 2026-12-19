import ResidualLinearPacketCyclePairSimpleGraph
import Mathlib.Combinatorics.Hall.Finite

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 2800000

def HasOmission (ms : Menus) (bs : List Bool) (d : Demand) : Prop :=
  ∃ p ∈ Batch.catalogue ms, keyOf p ∈ d ∧ p.1.2 ≠ bitAt bs p.1.1

theorem hall_omissions {ms : Menus} (ds : List Demand)
    (small : ∀ d ∈ ds, d.Nodup ∧ d.length = 2)
    (apart : ds.Pairwise (fun a b => a.Disjoint b))
    (keys : ∀ d ∈ ds, ∀ k ∈ d, ∃ p ∈ Batch.catalogue ms, keyOf p = k) :
    ∃ bs, ∀ d ∈ ds, HasOmission ms bs d := by
  classical
  let I := Fin ds.length
  let members (i : I) := (ds[i.val]).toFinset
  have live (k : Nat) (h : ∃ i : I, k ∈ members i) : ∃ p ∈ Batch.catalogue ms, keyOf p = k := by
    obtain ⟨i,hi⟩ := h
    exact keys _ (List.getElem_mem i.isLt) k (List.mem_toFinset.mp hi)
  let pick (k : Nat) : Pick := if h : ∃ i : I, k ∈ members i then Classical.choose (live k h) else
    ((0,false),((0,0),false))
  have pickSpec {k : Nat} (hk : ∃ i : I, k ∈ members i) : pick k ∈ Batch.catalogue ms ∧ keyOf (pick k) = k := by
    simpa only [pick,dite_eq_left hk] using Classical.choose_spec (live k hk)
  let ids (i : I) := (members i).image fun k => (pick k).1.1
  have hall (s : Finset I) : s.card ≤ (s.biUnion ids).card := by
    let pool := s.biUnion members
    let available := s.biUnion ids
    have disjoint : (s : Set I).PairwiseDisjoint members := by
      intro i _ j _ different
      apply Finset.disjoint_left.mpr
      intro k hi hj
      have usedI := List.mem_toFinset.mp hi
      have usedJ := List.mem_toFinset.mp hj
      rcases lt_trichotomy i.val j.val with early | eq | later
      · exact List.disjoint_left.mp (apart.rel_getElem_of_lt i.isLt j.isLt early) usedI usedJ
      · exact different (Fin.ext eq)
      · exact List.disjoint_left.mp (apart.rel_getElem_of_lt j.isLt i.isLt later) usedJ usedI
    have count (i : I) : (members i).card = 2 := by
      obtain ⟨nd,sz⟩ := small _ (List.getElem_mem i.isLt)
      exact (List.toFinset_card_of_nodup nd).trans sz
    have poolCount : pool.card = s.card * 2 := by
      rw [Finset.card_biUnion disjoint]
      calc
        _ = ∑ _ ∈ s, 2 := Finset.sum_congr rfl (fun i _ => count i)
        _ = _ := by simp
    have upper : pool.card ≤ (available ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn (fun k => (pick k).1)
      · intro k hk
        obtain ⟨i,hi,there⟩ := Finset.mem_biUnion.mp hk
        exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ there⟩,
          Finset.mem_univ _⟩
      · intro k hk l hl eq
        obtain ⟨i,_,ki⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨j,_,lj⟩ := Finset.mem_biUnion.mp hl
        obtain ⟨inK,keyK⟩ := pickSpec ⟨i,ki⟩
        obtain ⟨inL,keyL⟩ := pickSpec ⟨j,lj⟩
        exact keyK.symm.trans ((congrArg keyOf (Batch.catalogue_determined inK inL eq)).trans keyL)
    rw [poolCount,Finset.card_product] at upper
    simp only [Finset.card_univ,Fintype.card_bool] at upper
    change s.card ≤ available.card
    omega
  obtain ⟨which,injective,used⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' ids).mp hall
  have chosen (i : I) : ∃ k ∈ members i, (pick k).1.1 = which i := Finset.mem_image.mp (used i)
  choose k contains idAt using chosen
  let writeBit (v : Nat) := if h : ∃ i, which i = v then !(pick (k (Classical.choose h))).1.2 else false
  let bits := (List.range ms.length).map writeBit
  refine ⟨bits,?_⟩
  intro d hd
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp hd
  let i : I := ⟨j,lt⟩
  obtain ⟨inCat,keyAt⟩ := pickSpec ⟨i,contains i⟩
  have index := Batch.catalogue_index inCat
  have found : ∃ t, which t = (pick (k i)).1.1 := ⟨i,(idAt i).symm⟩
  have idx : Classical.choose found = i := injective ((Classical.choose_spec found).trans (idAt i))
  have opposite : bitAt bits (pick (k i)).1.1 = !(pick (k i)).1.2 := by
    simp [bits,writeBit,bitAt,index,found,idx]
  refine ⟨pick (k i),inCat,by rw [keyAt]; exact List.mem_toFinset.mp (contains i),?_⟩
  rw [opposite]
  cases (pick (k i)).1.2 <;> decide

theorem layout_feasible {ms : Menus} (simple : simpleCheck (allEdges ms) = true) {blocks : List Block}
    (ok : Layout (Batch.fullBoard ms) blocks) : ∃ bs p, Fits (select ms bs) p := by
  have nd := List.Nodup.of_map normalEdge ((simple_exact _).mp simple).2
  let keys := trueKeys (Batch.catalogue ms)
  have specs (b : Block) (hb : b ∈ blocks) : DemandSpec (scope b) (failed keys b) (smallDemands (failed keys b)) :=
    local_demands_spec simple ok hb
  have size (d : Demand) (hd : d ∈ demands keys blocks) : d.Nodup ∧ d.length = 2 := by
    obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨unique,len,_⟩ := (specs b hb).small d hd
    exact ⟨unique,len⟩
  have offered (d : Demand) (hd : d ∈ demands keys blocks) (k : Nat) (hk : k ∈ d) :
      ∃ p ∈ Batch.catalogue ms, keyOf p = k := by
    obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨r,hr,live⟩ := List.mem_flatMap.mp (((specs b hb).small d hd).2.2 hk)
    exact catalogue_key nd ((ok.1 r).mp (List.mem_flatMap.mpr ⟨b,hb,hr⟩)) live
  obtain ⟨bs,hit⟩ := hall_omissions (demands keys blocks) size (demands_apart ok.2 specs) offered
  refine ⟨bs,(selector_exact nd ok bs).mp ((CNF.eval_eq_true_iff _ _).mpr ?_)⟩
  intro c hc
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hc
  obtain ⟨test,bad⟩ := List.mem_filter.mp used
  obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp test
  obtain ⟨d,hd,sub⟩ := (specs b hb).hits r (List.mem_filter.mpr ⟨hr,bad⟩)
  obtain ⟨p,hp,live,missed⟩ := hit d (List.mem_flatMap.mpr ⟨b,hb,hd⟩)
  have member : p ∈ involved (Batch.catalogue ms) r := List.mem_filter.mpr ⟨hp,List.contains_iff_mem.mpr (sub live)⟩
  apply (Clause.eval_eq_true_iff _ _).mpr
  refine ⟨flipIndex p,List.mem_map_of_mem member,?_⟩
  cases old : p.1.2 <;> cases selected : bitAt bs p.1.1 <;> simp_all [flipIndex]

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple
