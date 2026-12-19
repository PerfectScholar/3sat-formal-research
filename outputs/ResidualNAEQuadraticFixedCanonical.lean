import ResidualNAEQuadraticAlternating

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Fixed

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table lookup)

set_option maxHeartbeats 1700000

def Canonical (es : List Coupling) : Prop :=
  (es.map Prod.fst).Nodup ∧ ∀ r ∈ es, r.1.1 < r.1.2 ∧ r.2 ≠ 0

private theorem sorted_support {x y u v : Nat} (h : edgeSupport x y = [u,v]) : u < v := by
  by_cases same : x = y
  · simp [edgeSupport,same] at h
  · by_cases before : x ≤ y
    · have eq : [x,y] = [u,v] := by
        simpa [edgeSupport,same,ordered,List.insertionSort,List.orderedInsert,before] using h
      simp only [List.cons.injEq] at eq
      omega
    · have eq : [y,x] = [u,v] := by
        simpa [edgeSupport,same,ordered,List.insertionSort,List.orderedInsert,before] using h
      simp only [List.cons.injEq] at eq
      omega

theorem transport_canonical (ps : Table) (e : Energy) : Canonical (Budget.transport ps e).2 := by
  let ts := aggregate (e.2.map (Budget.moved ps))
  change Canonical (Iteration.pairs ts)
  refine ⟨?_,?_⟩
  · let rows := ts.filter fun t => t.1.length == 2
    have unique : (rows.map Prod.fst).Nodup :=
      (aggregate_keys _).sublist (List.Sublist.map _ List.filter_sublist)
    simp only [Iteration.pairs,List.map_map]
    change (rows.map (fun t => (Iteration.couplingOf t).1)).Nodup
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at unique ⊢
    apply List.Pairwise.imp_of_mem _ unique
    intro a b ha hb apart eq
    have asPair (t : Term) (ht : t ∈ rows) :
        t.1 = [(Iteration.couplingOf t).1.1,(Iteration.couplingOf t).1.2] := by
      obtain ⟨r,w⟩ := t
      have two := beq_iff_eq.mp (List.mem_filter.mp ht).2
      obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩ := r <;> simp_all [Iteration.couplingOf]
    apply apart
    rw [asPair a ha,asPair b hb,eq]
  · intro r hr
    obtain ⟨t,ht,keys,weight⟩ := Iteration.pairs_origin hr
    obtain ⟨⟨u,hu,uk⟩,nonzero⟩ := mem_aggregate ht
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hu
    have sorted : edgeSupport (lookup ps s.1.1).1 (lookup ps s.1.2).1 = [r.1.1,r.1.2] := by
      simpa only [Budget.moved] using uk.trans keys
    exact ⟨sorted_support sorted,weight ▸ nonzero⟩

theorem normalize_canonical (e : Energy) : Canonical (Budget.normalize e).2 := transport_canonical [] e

private theorem weight_zero {ts : Terms} {k : Support} (absent : k ∉ ts.map Prod.fst) :
    weightAt ts k = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have off : k ≠ t.1 := fun eq => absent (List.mem_cons.mpr (Or.inl eq))
    have tail : k ∉ ts.map Prod.fst := fun h => absent (List.mem_cons.mpr (Or.inr h))
    have no : (t.1 == k) = false := Bool.eq_false_of_not_eq_true (fun h => off (beq_iff_eq.mp h).symm)
    simpa only [weightAt,List.filter_cons,no,Bool.false_eq_true,ite_false] using ih tail

private theorem weight_one {ts : Terms} (unique : (ts.map Prod.fst).Nodup) {t : Term} (h : t ∈ ts) :
    weightAt ts t.1 = t.2 := by
  induction ts with
  | nil => cases h
  | cons r rs ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp h with rfl | hit
    · have w := weight_zero off
      simp only [weightAt,List.filter_cons,beq_self_eq_true,ite_true,List.map_cons,List.sum_cons] at w ⊢
      omega
    · have ne : r.1 ≠ t.1 := fun eq => off (eq ▸ List.mem_map_of_mem hit)
      have no : (r.1 == t.1) = false := Bool.eq_false_of_not_eq_true (ne ∘ beq_iff_eq.mp)
      simpa only [weightAt,List.filter_cons,no,Bool.false_eq_true,ite_false] using ih tail hit

private theorem aggregate_id {ts : Terms} (unique : (ts.map Prod.fst).Nodup)
    (nonzero : ∀ r ∈ ts, r.2 ≠ 0) : aggregate ts = ts := by
  have keys : (ts.map Prod.fst).eraseDups = ts.map Prod.fst := List.eraseDups_eq_self.mpr unique
  simp only [aggregate,keys,List.map_map]
  have terms : ts.map ((fun s => (s,weightAt ts s)) ∘ Prod.fst) = ts := by
    calc
      _ = ts.map id := by
        apply List.map_congr_left
        intro t ht
        change (t.1,weightAt ts t.1) = t
        rw [weight_one unique ht]
      _ = ts := List.map_id _
  rw [terms]
  apply List.filter_eq_self.mpr
  exact fun r hr => bne_iff_ne.mpr (nonzero r hr)

private def asTerm (e : Coupling) : Term := ([e.1.1,e.1.2],e.2)

theorem normalize_id {e : Energy} (h : Canonical e.2) : Budget.normalize e = e := by
  obtain ⟨unique,shape⟩ := h
  let ts := e.2.map asTerm
  have mapEq : e.2.map (Budget.moved []) = ts := by
    apply List.map_congr_left
    intro r hr
    have lt := (shape r hr).1
    have ne := Nat.ne_of_lt lt
    have le : r.1.1 ≤ r.1.2 := lt.le
    simp [Budget.moved,lookup,asTerm,edgeSupport,ne,ordered,List.insertionSort,le,
      intSpin]
  have names : (ts.map Prod.fst).Nodup := by
    have inj : Function.Injective (fun k : Nat × Nat => [k.1,k.2]) := by
      intro a b eq
      simpa [Prod.ext_iff] using eq
    simpa only [ts,List.map_map,Function.comp_def,asTerm] using unique.map inj
  have nonzero : ∀ r ∈ ts, r.2 ≠ 0 := by
    rintro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (shape s hs).2
  have kept : ts.filter (fun t => t.1.length == 2) = ts := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    rfl
  have constantTerm : weightAt ts [] = 0 := by
    apply weight_zero
    simp [ts,List.map_map,asTerm,Function.comp_def]
  change Budget.install e.1 (aggregate (e.2.map (Budget.moved []))) = e
  rw [mapEq,aggregate_id names nonzero]
  simp only [Budget.install,constantTerm,sub_zero,Iteration.pairs,kept,ts,List.map_map]
  have same : Iteration.couplingOf ∘ asTerm = id := funext (fun r => by cases r; rfl)
  rw [same,List.map_id]

#print axioms normalize_canonical
#print axioms normalize_id
#print axioms transport_canonical

end CanonicalResidual.NAE.QuadraticStar.Batch.Fixed
