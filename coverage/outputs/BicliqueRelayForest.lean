
import BicliqueCoverage
import RelayColorMenus

namespace CanonicalResidual.Coverage.BicliqueRelay

open Cslib.Logic.PL Finset ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.HallCore ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit
open HallForest HallSplit

def edgeOf (r : Clause Nat) : Color × Color :=
  (Sum.inl (r.headD (0,false)).1, Sum.inl (r.tail.headD (0,false)).1)

def edgesOf (base : Nat) (left right : List Nat) : List (Color × Color) :=
  (route base left right).map edgeOf

@[simp] theorem edges_length (base : Nat) (left right : List Nat) :
    (edgesOf base left right).length = (route base left right).length :=
  List.length_map edgeOf

private theorem fresh_iff_pairwise (edges : List (Color × Color)) : Fresh edges ↔
    (∀ e ∈ edges, e.1 ≠ e.2) ∧ edges.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2) := by
  induction edges with
  | nil => simp [Fresh]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [Fresh,ih,List.forall_mem_cons,List.pairwise_cons]
    tauto

private theorem guard_vars (left right : List Nat) :
    (tags left right).zipIdx.map (fun z => z.1.1) = left ++ right := by
  rw [show (fun z : (Nat × Bool) × Nat => z.1.1) = Prod.fst ∘ Prod.fst from rfl,
    ← List.map_map,List.zipIdx_map_fst]
  simp [tags,List.map_append,List.map_map,Function.comp_def]

private theorem tagged_index {left right : List Nat} {z : (Nat × Bool) × Nat}
    (hz : z ∈ (tags left right).zipIdx) : z.2 < left.length+right.length := by
  simpa only [tags,List.length_append,List.length_map] using
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hz)).1

theorem fresh_edges (base : Nat) (left right : List Nat)
    (unique : (left ++ right).Nodup) (old : ∀ v ∈ left ++ right, v < base) :
    Fresh (edgesOf base left right) := by
  let n := left.length+right.length
  let tags0 := (tags left right).zipIdx
  let g (z : (Nat × Bool) × Nat) : Color × Color := (Sum.inl z.1.1,Sum.inl (base+z.2))
  let w (i : Nat) : Color × Color := (Sum.inl (base+i),Sum.inl (base+i+1))
  have form : edgesOf base left right = tags0.map g ++ (List.range (n-1)).map w := by
    simp only [edgesOf,route,guards,wires,List.map_append,List.map_map]
    rfl
  have oldGuard (z : (Nat × Bool) × Nat) (used : z ∈ tags0) : z.1.1 < base := by
    apply old
    rw [← guard_vars left right]
    exact List.mem_map_of_mem used
  have guardsApart : tags0.Pairwise (fun a b => a.1.1 ≠ b.1.1) := by
    have nd : ((tags left right).zipIdx.map (fun z => z.1.1)).Nodup := by rwa [guard_vars]
    exact List.pairwise_map.mp nd
  have wiresUp : (List.range (n-1)).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j _ _ h
    simpa using h
  rw [form,fresh_iff_pairwise]
  constructor
  · intro e used
    rcases List.mem_append.mp used with guard | wire
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp guard
      have h := oldGuard z hz
      simpa [g] using (show z.1.1 ≠ base+z.2 by omega)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp wire
      simp [w]
  · apply List.pairwise_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact guardsApart.imp_of_mem (fun {a b} ha _ h => by
        have lb := oldGuard a ha
        simpa [g] using (show a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ base+b.2 from ⟨h,by omega⟩))
    · apply List.pairwise_map.mpr
      exact wiresUp.imp (fun {a b} h => by
        simpa [w] using (show base+a ≠ base+b ∧ base+a ≠ base+b+1 by omega))
    · intro a ha b hb
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      have before := oldGuard z hz
      simpa [g,w] using (show z.1.1 ≠ base+i ∧ z.1.1 ≠ base+i+1 by omega)

private theorem present {keep tail : CNF Nat} {l : Literal Nat} {r : Clause Nat}
    (row : r ∈ tail) (lit : l ∈ r) : l ∈ (keep ++ tail : CNF Nat).flatten :=
  List.mem_flatten.mpr ⟨r,List.mem_append_right _ row,lit⟩

theorem route_mixed (keep : CNF Nat) (base : Nat) (left right : List Nat)
    (leftIn : left ≠ []) (rightIn : right ≠ [])
    (positive : ∀ v ∈ left ++ right, (v,true) ∈ keep.flatten) :
    ∀ r ∈ route base left right, ∀ l ∈ r, Mixed (keep ++ route base left right) l.1 := by
  let n := left.length+right.length
  let tail := route base left right
  let tags0 := (tags left right).zipIdx
  have leftLen : 0 < left.length := List.length_pos_iff.mpr leftIn
  have rightLen : 0 < right.length := List.length_pos_iff.mpr rightIn
  have guard {z : (Nat × Bool) × Nat} (used : z ∈ tags0) :
      guardRow base z ∈ tail :=
    List.mem_append_left _ (List.mem_map_of_mem used)
  have wire {i : Nat} (h : i < n-1) : wireRow base i ∈ tail :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr h))
  have oldMixed (v : Nat) (seen : v ∈ left ++ right) :
      Mixed (keep ++ tail) v := by
    intro sign
    cases sign
    · rw [← guard_vars left right] at seen
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp seen
      exact present (guard hz) (by simp [guardRow,eq])
    · rw [List.flatten_append]
      exact List.mem_append_left _ (positive v seen)
  have gateMixed (i : Nat) (inside : i < n) : Mixed (keep ++ tail) (base+i) := by
    intro sign
    cases sign
    · by_cases more : i+1 < n
      · exact present (wire (show i < n-1 by omega)) (by simp [wireRow])
      · let j := right.length-1
        have hj : j < right.length := by dsimp [j]; omega
        have idx : i = left.length+j := by dsimp [n,j] at *; omega
        have used : ((right[j],false),i) ∈ tags0 := by
          apply List.mem_zipIdx_iff_getElem?.mpr
          rw [tags,List.getElem?_append_right (by simp [idx]),List.length_map,idx]
          rw [show left.length+j-left.length = j by omega,List.getElem?_map,List.getElem?_eq_getElem hj]
          rfl
        exact present (guard used) (by simp [guardRow])
    · by_cases first : i = 0
      · subst i
        have used : ((left[0],true),0) ∈ tags0 := by
          apply List.mem_zipIdx_iff_getElem?.mpr
          rw [tags,List.getElem?_append_left (by simpa using leftLen),List.getElem?_map,
            List.getElem?_eq_getElem leftLen]
          rfl
        exact present (guard used) (by simp [guardRow])
      · have h : i-1 < n-1 := by omega
        exact present (wire h) (by simp [wireRow,show base+(i-1)+1 = base+i by omega])
  intro r hr l hl
  rcases List.mem_append.mp hr with hGuard | hWire
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hGuard
    have name : z.1.1 ∈ left ++ right := by
      rw [← guard_vars left right]
      exact List.mem_map_of_mem hz
    simp only [guardRow,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact oldMixed _ name
    · exact gateMixed z.2 (tagged_index hz)
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hWire
    have hi := List.mem_range.mp hi
    simp only [wireRow,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact gateMixed _ (by omega)
    · exact gateMixed (i+1) (by omega)

theorem tail_menus (keep : CNF Nat) (base : Nat) (left right : List Nat)
    (leftIn : left ≠ []) (rightIn : right ≠ [])
    (positive : ∀ v ∈ left ++ right, (v,true) ∈ keep.flatten)
    (i : Fin (edgesOf base left right).length) :
    HallProbe.colors (labeled (keep ++ route base left right))
      (appendSlots keep (route base left right) (edgesOf base left right) (edges_length base left right) (Sum.inr i)) =
      {(edgesOf base left right)[i.val].1,(edgesOf base left right)[i.val].2} := by
  let tail := route base left right
  have inner : i.val < tail.length := by simpa [tail] using i.isLt
  let r := tail[i.val]
  have seen : r ∈ tail := List.getElem_mem inner
  let idx := appendSlots keep tail (edgesOf base left right) (edges_length base left right) (Sum.inr i)
  have slot : idx.val = keep.length+i.val := appendSlots_right .. 
  have row : (keep ++ tail : CNF Nat)[idx.val]? = some r := by
    rw [slot,List.getElem?_append_right (by omega),
      show keep.length+i.val-keep.length = i.val by omega,List.getElem?_eq_getElem inner]
  have found := color_row_mixed (keep ++ tail) idx r row
    (route_mixed keep base left right leftIn rightIn positive r seen)
  change HallProbe.colors (labeled (keep ++ tail)) idx = _
  rw [found]
  have spec : (edgesOf base left right)[i.val] = edgeOf r := by simp [edgesOf,r,tail]
  rw [spec]
  rcases List.mem_append.mp (show r ∈ route base left right from seen) with a | b
  · obtain ⟨z,_,eq⟩ := List.mem_map.mp a
    rw [← eq]
    simp [guardRow,edgeOf]
  · obtain ⟨j,_,eq⟩ := List.mem_map.mp b
    rw [← eq]
    simp [wireRow,edgeOf]

/-- Positive retained ports and two nonempty sides suffice to turn the actual
#369/#373 relay menus into an exact extension of the contracted original rows. -/
def hallExtension {f : CNF Nat} (p : Block f)
    (leftIn : p.left ≠ []) (rightIn : p.right ≠ [])
    (positive : ∀ v ∈ p.left ++ p.right, (v,true) ∈ p.keep.flatten) :
    Extension (contracted
      (retained p.keep (route p.base p.left p.right) (edgesOf p.base p.left p.right)
        (edges_length p.base p.left p.right))
      (edgesOf p.base p.left p.right)) (HallProbe.colors p.input) :=
  actualExtension _ _ _ _ (fresh_edges p.base p.left p.right p.unique p.oldPorts)
    (tail_menus p.keep p.base p.left p.right leftIn rightIn positive)


def keptContracted {f : CNF Nat} (p : Block f) : Fin p.keep.length → Finset Color :=
  contracted
    (retained p.keep (route p.base p.left p.right) (edgesOf p.base p.left p.right)
      (edges_length p.base p.left p.right))
    (edgesOf p.base p.left p.right)

theorem within_from_kept {f : CNF Nat} (p : Block f)
    (leftIn : p.left ≠ []) (rightIn : p.right ≠ [])
    (positive : ∀ v ∈ p.left ++ p.right, (v,true) ∈ p.keep.flatten)
    (cap : Nat) :
    within p.input cap = true ↔ ∀ s, gap (keptContracted p) s ≤ (cap : Int) := by
  rw [HallProbe.within_hall]
  exact (hallExtension p leftIn rightIn positive).within_iff _

theorem core_from_kept {f : CNF Nat} (p : Block f)
    (leftIn : p.left ≠ []) (rightIn : p.right ≠ [])
    (positive : ∀ v ∈ p.left ++ p.right, (v,true) ∈ p.keep.flatten)
    {d : Nat} {s : Finset (Fin p.keep.length)}
    (old : Maximum (keptContracted p) (d : Int))
    (hit : gap (keptContracted p) s = (d : Int))
    (least : ∀ r, gap (keptContracted p) r = (d : Int) → s ⊆ r)
    (i : At p.input) :
    i.val ∈ HallProbe.core p.input d ↔ i ∈ (hallExtension p leftIn rightIn positive).lift s := by
  let e := hallExtension p leftIn rightIn positive
  obtain ⟨lifted, smallest⟩ := e.least_core old hit least
  exact HallProbe.core_exact ((e.within_iff (d : Int)).mpr old.1) lifted smallest i

end CanonicalResidual.Coverage.BicliqueRelay

#print axioms CanonicalResidual.Coverage.BicliqueRelay.hallExtension

