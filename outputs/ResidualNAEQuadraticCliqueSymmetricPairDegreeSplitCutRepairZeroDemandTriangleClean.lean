import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandTriangleNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.ZeroDemand

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

def cleanNetwork (q : Network) : Network := (q.1,q.2.filter fun w => w.2 != 0)

theorem clean_capacity (ws : Wires) (s : Nat → Bool) :
    capacity (ws.filter fun w => w.2 != 0) s = capacity ws s := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases zero : w.2 = 0
    · simp [capacity,zero] at ih ⊢
      exact ih
    · simp only [List.filter_cons,bne_iff_ne.mpr zero,ite_true]
      change (if s w.1.1 != s w.1.2 then w.2 else 0)+capacity (ws.filter fun w => w.2 != 0) s =
        (if s w.1.1 != s w.1.2 then w.2 else 0)+capacity ws s
      rw [ih]

def eliminateClean (center : Nat) (q : Network) : Option Network :=
  (eliminate center q).map cleanNetwork

theorem eliminate_clean_exact {q out : Network} {center : Nat} (hit : eliminateClean center q = some out) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates out s := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [eliminate_exact found]
  apply exists_congr
  intro s
  simp only [violates,cleanNetwork,clean_capacity]

private theorem triAB_positive {a b c : Nat} (pos : 0 < triAB a b c) : a ≠ 0 ∧ b ≠ 0 := by
  constructor <;> intro zero <;> subst_vars <;> simp [triAB,clipped,min_comm] at pos

private theorem triAC_positive {a b c : Nat} (pos : 0 < triAC a b c) : a ≠ 0 ∧ c ≠ 0 := by
  constructor <;> intro zero <;> subst_vars <;> simp [triAC,clipped,min_comm] at pos

private theorem triBC_positive {a b c : Nat} (pos : 0 < triBC a b c) : b ≠ 0 ∧ c ≠ 0 := by
  constructor <;> intro zero <;> subst_vars <;> simp [triBC,clipped,min_comm] at pos

private theorem neighbor_named {q : Network} {center : Nat} {d : Nat × Nat} (hit : d ∈ centerRows center q) :
    d.1 ∈ names q := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hit
  have listed := List.mem_of_mem_filter hw
  apply List.mem_append_right _
  apply List.mem_flatMap.mpr
  refine ⟨w,listed,?_⟩
  by_cases h : w.1.1 = center <;> simp [neighbor,h]

private theorem padded_named (q : Network) (center i : Nat)
    (nonzero : ( (centerRows center q).getD i (center+1,0)).2 ≠ 0) :
    ((centerRows center q).getD i (center+1,0)).1 ∈ names q := by
  by_cases inside : i < (centerRows center q).length
  · rw [List.getD_eq_getElem _ _ inside]
    exact neighbor_named (List.getElem_mem inside)
  · have eq : (centerRows center q).getD i (center+1,0) = (center+1,0) := by
      apply List.getD_eq_default
      omega
    rw [eq] at nonzero
    exact (nonzero rfl).elim

private theorem triangle_named {center : Nat} {q : Network} {w : Key × Nat} {v : Nat}
    (listed : w ∈ triangleWires (paddedPacket center (centerRows center q))) (positive : 0 < w.2)
    (endpoint : v ∈ [w.1.1,w.1.2]) : v ∈ names q := by
  simp only [triangleWires,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  · obtain ⟨a,b⟩ := triAB_positive positive
    rcases List.mem_cons.mp endpoint with rfl | rest
    · exact padded_named q center 0 a
    · rcases List.mem_singleton.mp rest with rfl
      exact padded_named q center 1 b
  · obtain ⟨a,c⟩ := triAC_positive positive
    rcases List.mem_cons.mp endpoint with rfl | rest
    · exact padded_named q center 0 a
    · rcases List.mem_singleton.mp rest with rfl
      exact padded_named q center 2 c
  · obtain ⟨b,c⟩ := triBC_positive positive
    rcases List.mem_cons.mp endpoint with rfl | rest
    · exact padded_named q center 1 b
    · rcases List.mem_singleton.mp rest with rfl
      exact padded_named q center 2 c

private theorem cleaned_named (q : Network) (center : Nat) :
    names (cleanNetwork (triangleNetwork (residual center q) (paddedPacket center (centerRows center q)))) ⊆ names q := by
  intro v hv
  rcases List.mem_append.mp hv with demand | edge
  · obtain ⟨d,hd,eq⟩ := List.mem_map.mp demand
    obtain ⟨src,hs,rfl⟩ := List.mem_map.mp hd
    exact List.mem_append_left _ (List.mem_map.mpr ⟨src,hs,eq⟩)
  · obtain ⟨w,hw,endpoint⟩ := List.mem_flatMap.mp edge
    obtain ⟨inside,nonzero⟩ := List.mem_filter.mp hw
    rcases List.mem_append.mp inside with old | tri
    · obtain ⟨src,hs,rfl⟩ := List.mem_map.mp old
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨src,List.mem_of_mem_filter hs,endpoint⟩)
    · exact triangle_named tri (Nat.pos_of_ne_zero (bne_iff_ne.mp nonzero)) endpoint

private theorem triangle_away {q : Network} {center : Nat} {p : StarPacket} (ready : StarReady q center p) :
    center ∉ names (cleanNetwork (triangleNetwork q p)) := by
  intro hit
  rcases List.mem_append.mp hit with demand | edge
  · obtain ⟨d,hd,eq⟩ := List.mem_map.mp demand
    obtain ⟨src,hs,rfl⟩ := List.mem_map.mp hd
    exact ready.1 (List.mem_append_left _ (List.mem_map.mpr ⟨src,hs,eq⟩))
  · obtain ⟨w,hw,endpoint⟩ := List.mem_flatMap.mp edge
    rcases List.mem_append.mp (List.mem_of_mem_filter hw) with old | tri
    · obtain ⟨src,hs,rfl⟩ := List.mem_map.mp old
      exact ready.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨src,hs,endpoint⟩))
    · simp only [triangleWires,List.mem_cons,List.not_mem_nil,or_false] at tri
      rcases ready with ⟨_,a,b,c⟩
      rcases tri with rfl | rfl | rfl <;> simp [a,b,c] at endpoint

theorem clean_elimination_names {q out : Network} {center : Nat} (hit : eliminateClean center q = some out) :
    names out ⊆ names q ∧ center ∉ names out := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have check : eligible center q = true := by
    cases eq : eligible center q
    · simp [eliminate,eq] at found
    · rfl
  have eq : triangleNetwork (residual center q) (paddedPacket center (centerRows center q)) = raw := by
    simpa [eliminate,check] using found
  rw [← eq]
  exact ⟨cleaned_named q center,triangle_away (eligible_ready check)⟩

theorem clean_elimination_strict {q out : Network} {center : Nat} (hit : eliminateClean center q = some out)
    (seen : center ∈ names q) : (names out).toFinset.card < (names q).toFinset.card := by
  obtain ⟨sub,away⟩ := clean_elimination_names hit
  apply Finset.card_lt_card
  have inside : (names out).toFinset ⊆ (names q).toFinset := fun x hx =>
    List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hx))
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inside,?_⟩
  intro equal
  exact away (List.mem_toFinset.mp (equal.symm ▸ List.mem_toFinset.mpr seen))

def BoundedWeights (q : Network) (limit : Nat) : Prop :=
  (∀ d ∈ q.1, d.2 ≤ limit) ∧ ∀ w ∈ q.2, w.2 ≤ limit

private theorem padded_weight {ds : Demands} {center limit : Nat} (fit : ∀ d ∈ ds, d.2 ≤ limit)
    (i : Nat) : (ds.getD i (center+1,0)).2 ≤ limit := by
  by_cases inside : i < ds.length
  · rw [List.getD_eq_getElem _ _ inside]
    exact fit _ (List.getElem_mem inside)
  · have eq : ds.getD i (center+1,0) = (center+1,0) := by
      apply List.getD_eq_default
      omega
    rw [eq]
    exact Nat.zero_le _

theorem clean_elimination_size {q out : Network} {center : Nat} (hit : eliminateClean center q = some out) :
    out.1.length = q.1.length ∧ out.2.length ≤ q.2.length+3 := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have check : eligible center q = true := by
    cases eq : eligible center q
    · simp [eliminate,eq] at found
    · rfl
  have eq : triangleNetwork (residual center q) (paddedPacket center (centerRows center q)) = raw := by
    simpa [eliminate,check] using found
  rw [← eq]
  refine ⟨by simp [cleanNetwork,triangleNetwork,residual],?_⟩
  apply (List.length_filter_le ..).trans
  simp only [triangleNetwork,residual,List.length_append,List.length_map,triangleWires,List.length_cons,List.length_nil]
  exact Nat.add_le_add_right (List.length_filter_le ..) _

theorem clean_elimination_weight {q out : Network} {center limit : Nat} (hit : eliminateClean center q = some out)
    (fit : BoundedWeights q limit) : BoundedWeights out (2*limit) := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have check : eligible center q = true := by
    cases eq : eligible center q
    · simp [eliminate,eq] at found
    · rfl
  let ps := centerRows center q
  let p := paddedPacket center ps
  have eq : triangleNetwork (residual center q) p = raw := by
    simpa [eliminate,check,p,ps] using found
  have old (d : Nat × Nat) (seen : d ∈ ps) : d.2 ≤ limit := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp seen
    exact fit.2 w (List.mem_of_mem_filter hw)
  have a : p.1.2 ≤ limit := padded_weight old 0
  have b : p.2.1.2 ≤ limit := padded_weight old 1
  have c : p.2.2.2 ≤ limit := padded_weight old 2
  rw [← eq]
  constructor
  · intro d seen
    obtain ⟨src,hs,rfl⟩ := List.mem_map.mp seen
    exact Nat.mul_le_mul_left _ (fit.1 src hs)
  · intro w seen
    rcases List.mem_append.mp (List.mem_of_mem_filter seen) with left | right
    · obtain ⟨src,hs,rfl⟩ := List.mem_map.mp left
      exact Nat.mul_le_mul_left _ (fit.2 src (List.mem_of_mem_filter hs))
    · simp only [triangleWires,List.mem_cons,List.not_mem_nil,or_false] at right
      rcases right with rfl | rfl | rfl <;>
        simp only [triAB,triAC,triBC,clipped] <;> omega

private theorem clean_network_poly : ComputableInPolyTime cleanNetwork encNetwork encNetwork := by
  let d := fst encDemands encWires
  let w := snd encDemands encWires
  exact d.prod ((filter (bne (snd encKey encNat) (const 0))).comp w)

theorem eliminate_clean_poly :
    ComputableInPolyTime (fun p : Nat × Network => eliminateClean p.1 p.2)
      (encPair encNat encNetwork) (encOption encNetwork) := by
  exact optionMapWithInput (f := fun (_ : Nat × Network) n => cleanNetwork n) eliminate_poly
    (clean_network_poly.comp (snd (encPair encNat encNetwork) encNetwork))

#print axioms eliminate_clean_exact
#print axioms clean_elimination_strict
#print axioms clean_elimination_size
#print axioms clean_elimination_weight
#print axioms eliminate_clean_poly

end ZeroDemand
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
