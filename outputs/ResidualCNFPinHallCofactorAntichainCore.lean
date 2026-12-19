import ResidualCNFPinHallCofactorAntichain

namespace CanonicalResidual.CNFPinHall.CofactorKeys.Antichain

open Cslib.Logic.PL Finset
open BoundaryStates (Fits)
open ConflictTransversal.ClassRelaxation (Color)
open ChoiceCapacity.HallCore (neighbors outside_matching)
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)

def hallProblem (n : Nat) : Problem := (source n,scope n)

private theorem index_of_row {n : Nat} {r : Clause Nat} (used : r ∈ source n) :
    ∃ i : Index (hallProblem n), rowAt (hallProblem n) i = r := by
  obtain ⟨j,inside,read⟩ := List.mem_iff_getElem.mp used
  exact ⟨⟨j,(encode_length (hallProblem n)).symm ▸ inside⟩,read⟩

private theorem colors_same_block {n : Nat} (i : Fin n) {j : Index (hallProblem n)}
    {p s : Bool} (read : rowAt (hallProblem n) j = row i.val p s) (c : Color) :
    c ∈ colors (encode (hallProblem n)) j ↔
      c = Sum.inl (left i.val) ∨ c = Sum.inl (right i.val) := by
  rw [row_color,read]
  constructor
  · rintro ⟨v,rfl,free,b,occurs⟩
    simp only [row,body,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at occurs
    rcases occurs with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (free (pin_in i)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨left i.val,rfl,left_out n _,s,by simp [row,body]⟩
    · exact ⟨right i.val,rfl,right_out n _,s ^^ p,by simp [row,body]⟩

theorem keeps_every_row (n : Nat) (i : Index (hallProblem n)) : i.val ∈ indices (hallProblem n) := by
  classical
  obtain ⟨_,core,upper,maximum,_,membership⟩ := index_characterization (hallProblem n)
  obtain ⟨pick,injective,offered⟩ := outside_matching upper maximum
  apply (membership i).mpr
  by_contra away
  have used : rowAt (hallProblem n) i ∈ source n := List.getElem_mem _
  obtain ⟨g,p,s,read⟩ := source_rows.mp used
  have wholeBlock {j : Index (hallProblem n)} {phase sign : Bool}
      (located : rowAt (hallProblem n) j = row g.val phase sign) : j ∉ core := by
    intro h
    obtain ⟨inI,outOfCore⟩ := Finset.mem_sdiff.mp (offered ⟨i,away⟩)
    have inJ := (colors_same_block g located _).mpr ((colors_same_block g read _).mp inI)
    exact outOfCore (Finset.mem_biUnion.mpr ⟨j,h,inJ⟩)
  obtain ⟨a,ha⟩ := index_of_row (source_rows.mpr ⟨g,false,false,rfl⟩)
  obtain ⟨b,hb⟩ := index_of_row (source_rows.mpr ⟨g,false,true,rfl⟩)
  obtain ⟨c,hc⟩ := index_of_row (source_rows.mpr ⟨g,true,false,rfl⟩)
  have ab : a ≠ b := fun equal => by
    have impossible := ha.symm.trans ((congrArg (rowAt (hallProblem n)) equal).trans hb)
    simp [row,body] at impossible
  have ac : a ≠ c := fun equal => by
    have impossible := ha.symm.trans ((congrArg (rowAt (hallProblem n)) equal).trans hc)
    simp [row,body] at impossible
  have bc : b ≠ c := fun equal => by
    have impossible := hb.symm.trans ((congrArg (rowAt (hallProblem n)) equal).trans hc)
    simp [row,body] at impossible
  let a' : {j : Index (hallProblem n) // j ∉ core} := ⟨a,wholeBlock ha⟩
  let b' : {j : Index (hallProblem n) // j ∉ core} := ⟨b,wholeBlock hb⟩
  let c' : {j : Index (hallProblem n) // j ∉ core} := ⟨c,wholeBlock hc⟩
  have notAB : pick a' ≠ pick b' := fun same => ab (congrArg Subtype.val (injective same))
  have notAC : pick a' ≠ pick c' := fun same => ac (congrArg Subtype.val (injective same))
  have notBC : pick b' ≠ pick c' := fun same => bc (congrArg Subtype.val (injective same))
  have oa := (colors_same_block g ha _).mp (Finset.mem_sdiff.mp (offered a')).1
  have ob := (colors_same_block g hb _).mp (Finset.mem_sdiff.mp (offered b')).1
  have oc := (colors_same_block g hc _).mp (Finset.mem_sdiff.mp (offered c')).1
  rcases oa with oa | oa <;> rcases ob with ob | ob <;> rcases oc with oc | oc <;>
    first | exact notAB (oa.trans ob.symm) | exact notAC (oa.trans oc.symm) | exact notBC (ob.trans oc.symm)

theorem trim_full (n : Nat) : trim (hallProblem n) = source n := by
  have allRows :
      ((source n).zipIdx.filter fun r => (indices (hallProblem n)).contains r.2) =
        (source n).zipIdx := by
    apply List.filter_eq_self.mpr
    intro row used
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp used)
    let i : Index (hallProblem n) := ⟨row.2,(encode_length (hallProblem n)).symm ▸ hi⟩
    exact List.contains_iff_mem.mpr (keeps_every_row n i)
  unfold trim retain
  change ((source n).zipIdx.filter fun r => (indices (hallProblem n)).contains r.2).map Prod.fst = source n
  rw [allRows,List.zipIdx_map_fst]

theorem hall_exponential_keys (n : Nat) :
    ((Finset.univ : Finset (Fin n → Bool)).image
      (fun p => signature (prepareBook (scope n,trim (hallProblem n)),query p))).card = 2 ^ n := by
  rw [trim_full]
  exact exponential_keys n

theorem permits_query {n : Nat} (p : Fin n → Bool) : permits (scope n,query p) = true := by
  apply (permits_exact _).mpr
  refine ⟨within_iff.mpr ?_,?_,?_⟩
  · intro l seen
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    exact pin_in i
  · intro v seen
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    exact ⟨p i,(query_pin p i _).mpr rfl⟩
  · rw [query,List.map_map]
    apply (List.nodup_finRange n).map
    intro i j same
    apply Fin.ext
    change 3 * i.val = 3 * j.val at same
    omega

theorem every_query_extends {n : Nat} (p : Fin n → Bool) :
    ∃ a, (source n).eval a = true ∧ Fits a (query p) := by
  exact (decoded_sat (readySource n) (query p) (permits_query p)).mp
    ⟨witness p,cofactor_has_model p⟩

private theorem no_cached_answer (k : Key) (h : List Entry)
    (blocked : ∀ row ∈ h, ¬ k ⊆ row.1 ∧ ¬ row.1 ⊆ k) :
    reuseAnswer (h,k) = none := by
  have empty : h.find? (fun e => applicable (k,e)) = none := by
    apply List.find?_eq_none.mpr
    intro e seen allowed
    have apart := blocked e seen
    cases result : e.2.2 with
    | none => simp [applicable,result] at allowed
    | some b =>
      cases b with
      | false => exact apart.2 ((keySubset_exact _).mp (by simpa [applicable,result] using allowed))
      | true => exact apart.1 ((keySubset_exact _).mp (by simpa [applicable,result] using allowed))
  rw [reuseAnswer,empty]

private def Incomparable (k l : Key) : Prop := ¬ k ⊆ l ∧ ¬ l ⊆ k

private theorem trace_direct (w : Work) (todo : List Key) (history : List Entry)
    (known : ∀ e ∈ history, e.2.1 = true)
    (apart : todo.Pairwise Incomparable)
    (outside : ∀ k ∈ todo, ∀ row ∈ history, Incomparable k row.1) :
    ∀ e ∈ todo.foldl (fun h k => record ((w,h),k)) history, e.2.1 = true := by
  induction todo generalizing history with
  | nil => exact known
  | cons k rest ih =>
    obtain ⟨front,separate⟩ := List.pairwise_cons.mp apart
    have no := no_cached_answer k history (outside k List.mem_cons_self)
    rw [List.foldl_cons]
    have next : record ((w,history),k) = (k,(true,solveDecoded (decode (w.1,k)))) :: history := by
      simp only [record,no]
    rw [next]
    let rows : List Entry := (k,(true,solveDecoded (decode (w.1,k)))) :: history
    have newKnown : ∀ e ∈ rows, e.2.1 = true := by
      intro e he
      rcases List.mem_cons.mp he with rfl | older
      · rfl
      · exact known e older
    have newOutside : ∀ l ∈ rest, ∀ e ∈ rows, Incomparable l e.1 := by
      intro l seen e he
      rcases List.mem_cons.mp he with rfl | older
      · exact ⟨(front l seen).2,(front l seen).1⟩
      · exact outside l (List.mem_cons_of_mem _ seen) e older
    exact ih rows newKnown separate newOutside

theorem antichain_requires_direct_calls (n : Nat) (ks : List Key)
    (unique : ks.Nodup)
    (all : ∀ k, k ∈ ks ↔ k ∈ (Finset.univ : Finset (Fin n → Bool)).image key) :
    ((evaluate ((prepareBook (scope n,trim (hallProblem n))).1,ks)).filter
      fun row => row.2.1).length = 2 ^ n := by
  have pair : ks.Pairwise Incomparable := by
    apply unique.imp_of_mem
    intro k l hk hl different
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ((all k).mp hk)
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ((all l).mp hl)
    have pq : p ≠ q := fun h => different (congrArg key h)
    exact ⟨keys_incomparable pq,keys_incomparable pq.symm⟩
  let w : Work := ((prepareBook (scope n,trim (hallProblem n))).1,ks)
  have direct : ∀ row ∈ evaluate w, row.2.1 = true :=
    trace_direct w ks [] (by simp) pair (by simp)
  have noFilter : (evaluate w).filter (fun r => r.2.1) = evaluate w :=
    List.filter_eq_self.mpr direct
  have count : (evaluate w).length = ks.length := by
    simpa only [List.length_map,List.length_reverse] using congrArg List.length (evaluate_keys w)
  change ((evaluate w).filter fun row => row.2.1).length = 2 ^ n
  rw [noFilter,count,← List.toFinset_card_of_nodup unique,← exponential_keys n]
  exact congrArg Finset.card (Finset.ext fun k => List.mem_toFinset.trans (all k))

#print axioms keeps_every_row
#print axioms trim_full
#print axioms hall_exponential_keys
#print axioms every_query_extends
#print axioms antichain_requires_direct_calls

end CanonicalResidual.CNFPinHall.CofactorKeys.Antichain
