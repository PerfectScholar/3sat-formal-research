import ResidualNAEQuadraticCliqueSymmetricPairEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (lookup)

set_option maxHeartbeats 1500000

theorem mem_matching {es : List Coupling} {p : Key} {w : Int} : p ∈ matching es w ↔ (p,w) ∈ es := by
  constructor
  · intro used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨hr,weight⟩ := List.mem_filter.mp hr
    have eq : r.2 = w := beq_iff_eq.mp weight
    exact eq ▸ hr
  · intro used
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨used,beq_self_eq_true _⟩,rfl⟩

theorem matching_nodup {es : List Coupling} (nd : (es.map Prod.fst).Nodup) (w : Int) : (matching es w).Nodup :=
  nd.sublist (List.filter_sublist.map Prod.fst)

def summedWeight (es : List Coupling) (k : Key) : Int :=
  ((es.filter fun r => r.1 == k).map Prod.snd).sum

theorem summedWeight_append (es fs : List Coupling) (k : Key) :
    summedWeight (es++fs) k = summedWeight es k + summedWeight fs k := by
  simp [summedWeight,List.filter_append,List.map_append,List.sum_append]

theorem summedWeight_absent {es : List Coupling} {k : Key}
    (absent : ∀ r ∈ es, r.1 ≠ k) : summedWeight es k = 0 := by
  unfold summedWeight
  rw [List.filter_eq_nil_iff.mpr (fun r hr yes => absent r hr (beq_iff_eq.mp yes))]
  rfl

theorem summedWeight_unique {es : List Coupling} {r : Coupling}
    (unique : (es.map Prod.fst).Nodup) (present : r ∈ es) : summedWeight es r.1 = r.2 := by
  induction es with
  | nil => cases present
  | cons s es ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp present with rfl | inTail
    · have gone : summedWeight es r.1 = 0 := summedWeight_absent (fun t ht eq => off (eq ▸ List.mem_map_of_mem ht))
      simpa only [summedWeight,List.filter_cons,beq_self_eq_true,ite_true,List.map_cons,List.sum_cons,add_zero] using
        congrArg (r.2 + ·) gone
    · have apart : s.1 ≠ r.1 := fun eq => off (eq ▸ List.mem_map_of_mem inTail)
      simpa only [summedWeight,List.filter_cons,beq_eq_false_iff_ne.mpr apart,Bool.false_eq_true,ite_false] using ih rest inTail

theorem lookup_eq_summed {es : List Coupling} (nd : (es.map Prod.fst).Nodup) (u v : Nat) :
    TwoClasses.lookupWeight es u v = summedWeight es (edge u v) := by
  unfold TwoClasses.lookupWeight
  cases hit : es.find? (fun r => r.1 == edge u v) with
  | none =>
    exact (summedWeight_absent (fun r hr eq => List.find?_eq_none.mp hit r hr (beq_iff_eq.mpr eq))).symm
  | some r =>
    have name : r.1 = edge u v := beq_iff_eq.mp (List.find?_some (p := fun r : Coupling => r.1 == edge u v) hit)
    rw [← name]
    exact (summedWeight_unique nd (List.mem_of_find?_eq_some hit)).symm

theorem lookup_perm {es fs : List Coupling} (perm : es.Perm fs) (nd : (es.map Prod.fst).Nodup) (u v : Nat) :
    TwoClasses.lookupWeight es u v = TwoClasses.lookupWeight fs u v := by
  rw [lookup_eq_summed nd,lookup_eq_summed ((perm.map Prod.fst).nodup_iff.mp nd)]
  exact ((perm.filter (fun r => r.1 == edge u v)).map Prod.snd).sum_eq

private def rowTerm (r : Coupling) : Term := ([r.1.1,r.1.2],r.2)

private theorem moved_empty {r : Coupling} (lt : r.1.1 < r.1.2) : Budget.moved [] r = rowTerm r := by
  simp [Budget.moved,lookup,rowTerm,edgeSupport,lt.ne,ordered,List.insertionSort,lt.le,intSpin]

private theorem weight_at_row (es : List Coupling) (k : Key) :
    weightAt (es.map rowTerm) [k.1,k.2] = summedWeight es k := by
  induction es with
  | nil => rfl
  | cons r rs ih =>
    by_cases same : r.1 = k
    · have eq : [r.1.1,r.1.2] = [k.1,k.2] := congrArg (fun x : Key => [x.1,x.2]) same
      simpa only [weightAt,summedWeight,List.map_cons,List.filter_cons,rowTerm,eq,same,beq_self_eq_true,
        ite_true,List.sum_cons] using congrArg (r.2 + ·) ih
    · have ne : [r.1.1,r.1.2] ≠ [k.1,k.2] := fun eq => same (by simpa [Prod.ext_iff] using eq)
      simpa only [weightAt,summedWeight,List.map_cons,List.filter_cons,rowTerm,bne_iff_ne.mpr same,
        beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,ite_false] using ih

theorem normalize_row_iff {e : Energy} (orderedRows : ∀ r ∈ e.2, r.1.1 < r.1.2)
    (k : Key) (w : Int) : (k,w) ∈ (Budget.normalize e).2 ↔
      k.1 < k.2 ∧ w ≠ 0 ∧ w = summedWeight e.2 k := by
  let ts := e.2.map rowTerm
  have changeRows : e.2.map (Budget.moved []) = ts :=
    List.map_congr_left fun r hr => moved_empty (orderedRows r hr)
  have coeff : weightAt ts [k.1,k.2] = summedWeight e.2 k := weight_at_row e.2 k
  constructor
  · intro h
    have lt := (Fixed.normalize_canonical e).2 (k,w) h
    change (k,w) ∈ Iteration.pairs (aggregate (e.2.map (Budget.moved []))) at h
    rw [changeRows] at h
    obtain ⟨t,mem,support,value⟩ := Iteration.pairs_origin h
    obtain ⟨hit,_⟩ := List.mem_filter.mp mem
    obtain ⟨s,_,shape⟩ := List.mem_map.mp hit
    have name : s = [k.1,k.2] := (congrArg Prod.fst shape).trans support
    have read := (congrArg Prod.snd shape).trans value
    exact ⟨lt.1,lt.2,(by simpa only [name,coeff] using read.symm)⟩
  · rintro ⟨_,nz,rfl⟩
    have appears : [k.1,k.2] ∈ ts.map Prod.fst := by
      by_contra absent
      have zero : weightAt ts [k.1,k.2] = 0 := by
        unfold weightAt
        rw [List.filter_eq_nil_iff.mpr (fun t ht => by
          have other : t.1 ≠ [k.1,k.2] := fun same => absent (same ▸ List.mem_map_of_mem ht)
          exact fun yes => other (beq_iff_eq.mp yes))]
        rfl
      exact nz (coeff ▸ zero)
    have term : ([k.1,k.2],summedWeight e.2 k) ∈ aggregate ts :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_eraseDups.mpr appears,by rw [coeff]⟩,bne_iff_ne.mpr nz⟩
    change (k,summedWeight e.2 k) ∈ Iteration.pairs (aggregate (e.2.map (Budget.moved [])))
    rw [changeRows]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨term,rfl⟩,rfl⟩

theorem normalized_lookup {e : Energy} (orderedRows : ∀ r ∈ e.2, r.1.1 < r.1.2)
    {u v : Nat} (apart : u ≠ v) :
    TwoClasses.lookupWeight (Budget.normalize e).2 u v = summedWeight e.2 (edge u v) := by
  unfold TwoClasses.lookupWeight
  have order : (edge u v).1 < (edge u v).2 := by unfold edge; split <;> dsimp only <;> omega
  cases hit : (Budget.normalize e).2.find? (fun r => r.1 == edge u v) with
  | none =>
    by_contra wrong
    have nz : summedWeight e.2 (edge u v) ≠ 0 := fun zero => wrong (by simp [zero])
    have mem := (normalize_row_iff orderedRows (edge u v) _).mpr ⟨order,nz,rfl⟩
    have no := List.find?_eq_none.mp hit _ mem
    simp at no
  | some r =>
    have matched : r.1 = edge u v := beq_iff_eq.mp (List.find?_some (p := fun r : Coupling => r.1 == edge u v) hit)
    have present : (edge u v,r.2) ∈ (Budget.normalize e).2 := by
      rw [← matched]
      exact List.mem_of_find?_eq_some hit
    exact ((normalize_row_iff orderedRows _ _).mp present).2.2

#print axioms normalize_row_iff
#print axioms normalized_lookup
#print axioms lookup_perm

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
