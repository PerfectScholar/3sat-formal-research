import ResidualWidePairCapacityBare
import ResidualWidePairCapacityNative
import ResidualUniqueAutarky

/-! Check for a signed literal present in two rows and its negation in a
third row. The executable scan does not build the compatibility relation. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.Bare

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport.ChoiceMatching (read_zip at_zip)
open TwoWideBinaryClosure.Cached (Lit letters)
open ComputableInPolyTime

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

def repeated (f : CNF Nat) (l : Lit) : Bool :=
  decide (1 < (f.filter fun r => r.contains l).length)

def polarityWedge (f : CNF Nat) : Bool :=
  let pool := f.flatten
  pool.any fun l => repeated f l && pool.contains l.negate

private def occurrences (f : CNF Nat) (l : Lit) : List Nat :=
  (f.zipIdx.filter fun d => d.1.contains l).map Prod.snd

private theorem occurrences_nodup (f : CNF Nat) (l : Lit) : (occurrences f l).Nodup :=
  ((List.filter_sublist (l := f.zipIdx)).map Prod.snd).nodup (List.nodup_zipIdx_map_snd f)

private theorem occurrences_len (f : CNF Nat) (l : Lit) :
    (occurrences f l).length = (f.filter fun r => r.contains l).length := by
  rw [occurrences,List.length_map]
  have h : (f.zipIdx.filter fun d => d.1.contains l).map Prod.fst =
      f.filter (fun r => r.contains l) := by
    change List.map Prod.fst (List.filter ((fun r : Clause Nat => r.contains l) ∘ Prod.fst) f.zipIdx) = _
    rw [← List.filter_map,List.zipIdx_map_fst]
  simpa only [List.length_map] using congrArg List.length h

private theorem occurrences_mem {f : CNF Nat} {l : Lit} {i : Nat} :
    i ∈ occurrences f l ↔ (i,l) ∈ ChoicePair.options f.zipIdx := by
  constructor
  · intro used
    obtain ⟨row,listed,rfl⟩ := List.mem_map.mp used
    have ⟨live,h⟩ := List.mem_filter.mp listed
    exact ChoicePair.offer_mem live (List.contains_iff_mem.mp h)
  · intro used
    obtain ⟨row,listed,placed⟩ := List.mem_flatMap.mp used
    obtain ⟨x,seen,eq⟩ := List.mem_map.mp placed
    have same : row.2 = i := congrArg Prod.fst eq
    have lit : x = l := congrArg Prod.snd eq
    exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨listed,List.contains_iff_mem.mpr (lit ▸ seen)⟩,same⟩

private theorem repeated_iff {f : CNF Nat} {l : Lit} :
    repeated f l = true ↔ ∃ i j, i ∈ occurrences f l ∧ j ∈ occurrences f l ∧ i ≠ j := by
  rw [repeated,decide_eq_true_eq,← occurrences_len]
  constructor
  · intro many
    have distinct := occurrences_nodup f l
    rcases h : occurrences f l with _ | ⟨i,_ | ⟨j,tail⟩⟩
    · simp [h] at many
    · simp [h] at many
    · refine ⟨i,j,by simp,by simp,?_⟩
      rw [h] at distinct
      have nd := List.nodup_cons.mp distinct
      exact fun eq => nd.1 (by simp [eq])
  · rintro ⟨i,j,hi,hj,apart⟩
    have unique : ([i,j] : List Nat).Nodup := by simp [apart]
    have subset : ([i,j] : List Nat) ⊆ occurrences f l := by
      intro v used
      rcases List.mem_pair.mp used with rfl | rfl
      · exact hi
      · exact hj
    have lower := unique.length_le_of_subset subset
    change 2 ≤ (occurrences f l).length
    simpa using lower

private theorem opposite_exists {f : CNF Nat} {l : Lit} :
    l ∈ f.flatten ↔ ∃ i, i ∈ occurrences f l := by
  constructor
  · intro used
    obtain ⟨r,hr,lit⟩ := List.mem_flatten.mp used
    obtain ⟨i,sz,rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨i,occurrences_mem.mpr (ChoicePair.offer_mem (at_zip f ⟨i,sz⟩) lit)⟩
  · rintro ⟨i,hi⟩
    obtain ⟨r,listed,mem⟩ := List.mem_flatMap.mp (occurrences_mem.mp hi)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    obtain ⟨sz,row⟩ := read_zip listed
    have lit : x = l := congrArg Prod.snd eq
    exact List.mem_flatten.mpr ⟨r.1,row ▸ List.getElem_mem sz,lit ▸ hx⟩

private theorem no_opposites_same_row {f : CNF Nat} (pure : Pure f) {l : Lit} {i : Nat}
    (first : i ∈ occurrences f l) (second : i ∈ occurrences f l.negate) : False := by
  obtain ⟨r,hr,ri⟩ := List.mem_map.mp first
  obtain ⟨s,hs,si⟩ := List.mem_map.mp second
  obtain ⟨rListed,rHas⟩ := List.mem_filter.mp hr
  obtain ⟨sListed,sHas⟩ := List.mem_filter.mp hs
  obtain ⟨sizeR,readR⟩ := read_zip rListed
  obtain ⟨sizeS,readS⟩ := read_zip sListed
  have eqIdx : r.2 = s.2 := ri.trans si.symm
  have left : f[r.2]? = some r.1 := by simp [sizeR,readR]
  have right : f[s.2]? = some s.1 := by simp [sizeS,readS]
  have eqRow : r.1 = s.1 := Option.some.inj
    (left.symm.trans ((congrArg (fun i : Nat => f[i]?) eqIdx).trans right))
  have inside : r.1 ∈ f := readR ▸ List.getElem_mem sizeR
  have hL : l ∈ r.1 := List.contains_iff_mem.mp rHas
  have nL : l.negate ∈ r.1 := eqRow.symm ▸ List.contains_iff_mem.mp sHas
  obtain ⟨j,hj,readJ⟩ := List.mem_iff_getElem.mp hL
  obtain ⟨k,hk,readK⟩ := List.mem_iff_getElem.mp nL
  have nd := pure.separated r.1 inside
  have sameName : (r.1.map fun x : Lit => id x.1)[j]'(by simpa using hj) =
      (r.1.map fun x : Lit => id x.1)[k]'(by simpa using hk) := by
    simp [readJ,readK,Std.Sat.Literal.negate]
  have same := (List.Nodup.getElem_inj_iff nd).mp sameName
  subst k
  have flips : l = l.negate := readJ.symm.trans readK
  rcases l with ⟨v,b⟩
  cases b <;> simp [Std.Sat.Literal.negate] at flips

theorem polarityWedge_exact {f : CNF Nat} (pure : Pure f) :
    polarityWedge f = true ↔ OppositeWedge f := by
  constructor
  · intro yes
    obtain ⟨l,_,checked⟩ := List.any_eq_true.mp yes
    have ⟨twice,negative⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨i,k,hi,hk,ik⟩ := repeated_iff.mp twice
    obtain ⟨j,hj⟩ := opposite_exists.mp (List.contains_iff_mem.mp negative)
    refine ⟨(i,l),occurrences_mem.mp hi,(j,l.negate),occurrences_mem.mp hj,
      (k,l),occurrences_mem.mp hk,?_,?_,ik,by simp,rfl⟩
    · intro eq
      change i = j at eq
      exact no_opposites_same_row pure (eq ▸ hi) hj
    · intro eq
      change j = k at eq
      exact no_opposites_same_row pure hk (eq ▸ hj)
  · rintro ⟨⟨i,l⟩,ha,⟨j,m⟩,hb,⟨k,n⟩,hc,_,_,apart,opposite,same⟩
    change l = m.negate at opposite
    change l = n at same
    have eqM : m = l.negate := by rw [opposite]; simp
    subst n
    subst m
    have pos := occurrences_mem.mpr ha
    have neg := occurrences_mem.mpr hb
    exact List.any_eq_true.mpr ⟨l,opposite_exists.mpr ⟨i,pos⟩,
      Bool.and_eq_true_iff.mpr ⟨repeated_iff.mpr ⟨i,k,pos,occurrences_mem.mpr hc,apart⟩,
        List.contains_iff_mem.mpr (opposite_exists.mpr ⟨j,neg⟩)⟩⟩

theorem polarityWedge_detects_abstention {f : CNF Nat} (pure : Pure f) :
    polarityWedge f = true ↔ inspect f = none :=
  (polarityWedge_exact pure).trans (inspect_declines_iff_opposite_wedge pure).symm

private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev C := encList R

private theorem repeated_poly : ComputableInPolyTime (fun p : CNF Nat × Lit => repeated p.1 p.2)
    (encPair C L) encBool := by
  let p := fst (encPair C L) R
  let row := snd (encPair C L) R
  have keep := filterWithInput (test := fun (p : CNF Nat × Lit) r => r.contains p.2)
    (fst C L) (contains row p.snd')
  have count := (length_list R).comp keep
  exact unary_le' (const 2) count

theorem polarityWedge_poly : ComputableInPolyTime polarityWedge C encBool := by
  have flat : ComputableInPolyTime (fun f : CNF Nat => f.flatMap id) C R :=
    flatMapWithInput (f := fun (_ : CNF Nat) r => r) id' (snd C R)
  have pool : ComputableInPolyTime (fun f : CNF Nat => f.flatten) C R := by
    simpa only [List.flatMap_id] using flat
  let source := fst C L
  let l := snd C L
  have flip : ComputableInPolyTime (fun l : Lit => l.negate) L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  exact anyWithInput (test := fun (f : CNF Nat) l => repeated f l && f.flatten.contains l.negate)
    pool (bool_and' repeated_poly (contains (pool.comp source) (flip.comp l)))

def pureCheck (f : CNF Nat) : Bool :=
  f.all fun r => r.length == 3 && decide (r.map Prod.fst).Nodup

theorem pureCheck_exact (f : CNF Nat) : pureCheck f = true ↔ Pure f := by
  simp only [pureCheck,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun h => ⟨fun r row => (h r row).1,fun r row => (h r row).2⟩,
    fun h r row => ⟨h.width r row,h.separated r row⟩⟩

theorem pureCheck_poly : ComputableInPolyTime pureCheck C encBool := by
  let names : ComputableInPolyTime (fun r : Clause Nat => r.map Prod.fst) R (encList encNat) :=
    ComputableInPolyTime.map (fst encNat encBool)
  let len := (length_list encNat).comp names
  let uniqueSize := (length_list encNat).comp ((CanonicalResidual.AutarkyProfile.dedup_poly encNat).comp names)
  have nodup : ComputableInPolyTime (fun r : Clause Nat => decide (r.map Prod.fst).Nodup) R encBool := by
    apply (beq uniqueSize len).of_enc_eq
    intro r
    apply congrArg encBool
    apply Bool.eq_iff_iff.mpr
    simpa only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq] using
      (List.nodup_iff_length_dedup_eq (l := r.map Prod.fst))
  let row := snd C R
  exact allWithInput (test := fun (_ : CNF Nat) r => r.length == 3 && decide (r.map Prod.fst).Nodup)
    id' (bool_and' (beq ((length_list L).comp row) (const 3)) (nodup.comp row))

/-- A positive guard skips the pair table and both matching paths. -/
def guardedInspect (f : CNF Nat) : Option Bool :=
  if pureCheck f && polarityWedge f then none else inspect f

theorem guardedInspect_exact (f : CNF Nat) : guardedInspect f = inspect f := by
  unfold guardedInspect
  split
  · rename_i hit
    obtain ⟨pure,wedge⟩ := Bool.and_eq_true_iff.mp hit
    exact ((polarityWedge_detects_abstention ((pureCheck_exact f).mp pure)).mp wedge).symm
  · rfl

theorem guardedInspect_poly : ComputableInPolyTime guardedInspect C (encOption encBool) :=
  (bool_and' pureCheck_poly polarityWedge_poly).ite (const none) Capacity.inspect_poly

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.Bare

