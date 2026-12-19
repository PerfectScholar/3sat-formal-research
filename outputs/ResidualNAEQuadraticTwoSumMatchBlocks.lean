import ResidualNAEQuadraticTwoSumChecked

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match

open RootDebit (symmetricBias)

set_option maxHeartbeats 1250000

def DegreeOne (es : List Coupling) (ps : List Key) (l : Layout) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, ∀ r ∈ ps, q ≠ p → r ≠ p →
    bias es p q ≠ rate l p q → bias es p r ≠ rate l p r → q = r

def neighbours (es : List Coupling) (l : Layout) (ps : List Key) (p : Key) : List Key :=
  ps.filter fun q => (q != p) && (bias es p q != rate l p q)

def matching (es : List Coupling) (ps : List Key) (l : Layout) : Bool :=
  ps.all fun p => decide ((neighbours es l ps p).length ≤ 1)

private theorem mem_neighbours {es : List Coupling} {l : Layout} {ps : List Key} {p q : Key} :
    q ∈ neighbours es l ps p ↔ q ∈ ps ∧ q ≠ p ∧ bias es p q ≠ rate l p q := by
  simp [neighbours,List.mem_filter,ne_eq]

private theorem length_one_iff {α : Type} {xs : List α} (nd : xs.Nodup) :
    xs.length ≤ 1 ↔ ∀ x ∈ xs, ∀ y ∈ xs, x = y := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b tail =>
      have ne : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self)
      refine ⟨fun h => by simp at h,fun h => ?_⟩
      exact (ne (h a List.mem_cons_self b (by simp))).elim

theorem matching_iff {es : List Coupling} {ps : List Key} {l : Layout} (nd : ps.Nodup) :
    matching es ps l = true ↔ DegreeOne es ps l := by
  simp only [matching,List.all_eq_true,decide_eq_true_eq,DegreeOne]
  constructor
  · intro h p hp q hq r hr qp rp x y
    exact (length_one_iff (nd.filter _)).mp (h p hp) q (mem_neighbours.mpr ⟨hq,qp,x⟩)
      r (mem_neighbours.mpr ⟨hr,rp,y⟩)
  · intro h p hp
    apply (length_one_iff (nd.filter _)).mpr
    intro q hq r hr
    obtain ⟨qm,qp,x⟩ := mem_neighbours.mp hq
    obtain ⟨rm,rp,y⟩ := mem_neighbours.mp hr
    exact h p hp q qm r rm qp rp x y

theorem rate_symmetric (l : Layout) (p q : Key) : rate l p q = rate l q p := by
  unfold rate
  cases l.1.contains p <;> cases l.1.contains q <;> rfl

private theorem mismatch_flip {es : List Coupling} {l : Layout} {ps : List Key} {p q : Key}
    (sym : symmetricBias es ps = true) (hp : p ∈ ps) (hq : q ∈ ps)
    (off : bias es p q ≠ rate l p q) : bias es q p ≠ rate l q p := by
  rw [ExceptionSet.bias_symm sym hq hp,rate_symmetric l q p]
  exact off

def changed (es : List Coupling) (ps : List Key) (l : Layout) : List Block :=
  ((pairs ps).filter fun pq => bias es pq.1 pq.2 != rate l pq.1 pq.2).map fun pq =>
    (pq.1,some pq.2)

def blocks (es : List Coupling) (ps : List Key) (l : Layout) : List Block :=
  let ds := changed es ps l
  ds ++ ((ps.filter fun p => !(vertices ds).contains p).map fun p => (p,none))

private theorem changed_cons (es : List Coupling) (l : Layout) (p : Key) (ps : List Key) :
    changed es (p::ps) l =
      ((ps.filter fun q => bias es p q != rate l p q).map fun q => (p,some q)) ++ changed es ps l := by
  simp only [changed,pairs_cons,List.filter_append,List.filter_map,List.map_append,List.map_map,
    Function.comp_def]

private theorem member_changed {es : List Coupling} {ps : List Key} {l : Layout} {b : Block} :
    b ∈ changed es ps l ↔ ∃ p q, (p,q) ∈ pairs ps ∧ bias es p q ≠ rate l p q ∧ b = (p,some q) := by
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,seen,eq⟩ := List.mem_map.mp h
    obtain ⟨seen,off⟩ := List.mem_filter.mp seen
    exact ⟨p,q,seen,by simpa using off,eq.symm⟩
  · rintro ⟨p,q,seen,off,rfl⟩
    exact List.mem_map.mpr ⟨(p,q),List.mem_filter.mpr ⟨seen,by simpa using off⟩,rfl⟩

private theorem changed_inside {es : List Coupling} {ps : List Key} {l : Layout} :
    vertices (changed es ps l) ⊆ ps := by
  intro p h
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp h
  obtain ⟨q,r,seen,off,rfl⟩ := member_changed.mp hb
  have v : p = q ∨ p = r := by simpa [keys] using hp
  exact v.elim (fun h => h.symm ▸ (pair_members seen).1) (fun h => h.symm ▸ (pair_members seen).2)

private theorem changed_partner {es : List Coupling} {ps : List Key} {l : Layout} {p : Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (seen : p ∈ vertices (changed es ps l)) :
    ∃ q ∈ ps, q ≠ p ∧ bias es p q ≠ rate l p q := by
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp seen
  obtain ⟨q,r,h,off,rfl⟩ := member_changed.mp hb
  have apart : q ≠ r := pair_distinct nd h
  have s : p = q ∨ p = r := by simpa [keys] using hp
  rcases s with rfl | rfl
  · exact ⟨r,(pair_members h).2,apart.symm,off⟩
  · exact ⟨q,(pair_members h).1,apart,
      mismatch_flip sym (pair_members h).1 (pair_members h).2 off⟩

private theorem degree_sub {es : List Coupling} {ps qs : List Key} {l : Layout}
    (h : DegreeOne es ps l) (sub : qs ⊆ ps) : DegreeOne es qs l :=
  fun p hp q hq r hr => h p (sub hp) q (sub hq) r (sub hr)

private theorem changed_nodup {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (ok : DegreeOne es ps l) :
    (vertices (changed es ps l)).Nodup := by
  induction ps with
  | nil => simp [changed,pairs,tails,vertices]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have sub : ps ⊆ p::ps := fun _ => List.mem_cons_of_mem _
    have restSym := ExceptionSet.symmetric_sub sym sub
    have rest := ih restSym tail (degree_sub ok sub)
    let ns := ps.filter fun q => bias es p q != rate l p q
    have size : ns.length ≤ 1 := (length_one_iff (tail.filter _)).mpr (fun q hq r hr => by
      obtain ⟨qm,qoff⟩ := List.mem_filter.mp hq
      obtain ⟨rm,roff⟩ := List.mem_filter.mp hr
      exact ok p List.mem_cons_self q (sub qm) r (sub rm) (fun e => fresh (e ▸ qm))
        (fun e => fresh (e ▸ rm)) (by simpa using qoff) (by simpa using roff))
    rw [changed_cons]
    change (vertices (ns.map (fun q => (p,some q)) ++ changed es ps l)).Nodup
    cases eq : ns with
    | nil => simpa only [eq,List.map_nil,List.nil_append] using rest
    | cons q more =>
      have empty : more = [] := List.length_eq_zero_iff.mp (by simp only [eq,List.length_cons] at size; omega)
      subst more
      have hit : q ∈ ns := by simp [eq]
      obtain ⟨hq,off⟩ := List.mem_filter.mp hit
      have back := mismatch_flip sym List.mem_cons_self (sub hq) (by simpa using off)
      have qFresh : q ∉ vertices (changed es ps l) := by
        intro hq'
        obtain ⟨r,hr,rq,bad⟩ := changed_partner restSym tail hq'
        have equ := ok q (sub hq) p List.mem_cons_self r (sub hr)
          (fun e => fresh (e ▸ hq)) rq back bad
        exact fresh (equ.symm ▸ hr)
      change (p::q::vertices (changed es ps l)).Nodup
      exact List.nodup_cons.mpr ⟨by
        intro seen
        rcases List.mem_cons.mp seen with same | old
        · exact fresh (same.symm ▸ hq)
        · exact fresh (changed_inside old),List.nodup_cons.mpr ⟨qFresh,rest⟩⟩

theorem blocks_perm {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (ok : DegreeOne es ps l) :
    ps.Perm (vertices (blocks es ps l)) := by
  let edgeKeys := vertices (changed es ps l)
  let singletonKeys := ps.filter (fun p => !edgeKeys.contains p)
  have tile : vertices (blocks es ps l) = edgeKeys ++ singletonKeys := by
    have singletons (xs : List Key) : (xs.map fun p => (p,(none : Option Key))).flatMap keys = xs := by
      induction xs with
      | nil => rfl
      | cons p ps ih => simp [keys,ih]
    simp only [blocks,vertices,List.flatMap_append]
    rw [singletons]
    rfl
  rw [tile]
  have unique : (edgeKeys ++ singletonKeys).Nodup := List.nodup_append'.mpr
    ⟨changed_nodup sym nd ok,nd.filter _,List.disjoint_left.mpr (fun p left right => by
      have away := (List.mem_filter.mp right).2
      exact (by simpa using away : p ∉ edgeKeys) left)⟩
  refine (List.perm_ext_iff_of_nodup nd unique).mpr (fun p => ?_)
  constructor
  · intro h
    by_cases active : p ∈ edgeKeys
    · exact List.mem_append_left _ active
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h,by simpa using active⟩)
  · intro h
    rcases List.mem_append.mp h with left | right
    · exact changed_inside left
    · exact (List.mem_filter.mp right).1

private theorem pair_orientation {ps : List Key} {p q : Key} (hp : p ∈ ps) (hq : q ∈ ps)
    (ne : p ≠ q) : (p,q) ∈ pairs ps ∨ (q,p) ∈ pairs ps := by
  induction ps with
  | nil => cases hp
  | cons r rs ih =>
    rw [pairs_cons]
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with eq | hq
    · exact (ne eq.symm).elim
    · exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem hq))
    · subst q
      exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem hp))
    · exact (ih hp hq).imp (List.mem_append_right _) (List.mem_append_right _)

private theorem block_owner {bs : List Block} (nd : (vertices bs).Nodup) {b c : Block}
    (hb : b ∈ bs) (hc : c ∈ bs) {p : Key} (hl : p ∈ keys b) (hr : p ∈ keys c) : b = c := by
  induction bs with
  | nil => cases hb
  | cons head tail ih =>
    have parts := List.nodup_append'.mp (show (keys head++vertices tail).Nodup from nd)
    rcases List.mem_cons.mp hb with rfl | hb <;> rcases List.mem_cons.mp hc with eq | hc
    · exact eq.symm
    · exact (List.disjoint_left.mp parts.2.2 hl (List.mem_flatMap.mpr ⟨c,hc,hr⟩)).elim
    · subst c
      exact (List.disjoint_left.mp parts.2.2 hr (List.mem_flatMap.mpr ⟨b,hb,hl⟩)).elim
    · exact ih parts.2.1 hb hc

private theorem unique_blocks {bs : List Block} (nd : (vertices bs).Nodup) : bs.Nodup := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have parts := List.nodup_append'.mp (show (keys b++vertices bs).Nodup from nd)
    have first : b.1 ∈ keys b := by simp [keys]
    exact List.nodup_cons.mpr ⟨fun h => List.disjoint_left.mp parts.2.2
      first (List.mem_flatMap.mpr ⟨b,h,first⟩),ih parts.2.1⟩

theorem blocks_separated {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (ok : DegreeOne es ps l) :
    Separated es l (blocks es ps l) := by
  let bs := blocks es ps l
  have perm := blocks_perm sym nd ok
  have clean := perm.nodup_iff.mp nd
  apply (unique_blocks clean).imp_of_mem
  intro b c hb hc distinct p lp q rq
  have pIn := perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨b,hb,lp⟩)
  have qIn := perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨c,hc,rq⟩)
  have ne : p ≠ q := fun eq => distinct (block_owner clean hb hc (eq ▸ lp) rq)
  by_contra bad
  have linked {r s : Key} (seen : (r,s) ∈ pairs ps) (off : bias es r s ≠ rate l r s) :
      (r,some s) ∈ bs := List.mem_append_left _ (member_changed.mpr ⟨r,s,seen,off,rfl⟩)
  rcases pair_orientation pIn qIn ne with pq | qp
  · have hit := linked pq bad
    exact distinct ((block_owner clean hb hit lp (by simp [keys])).trans
      (block_owner clean hit hc (by simp [keys]) rq))
  · have hit := linked qp (mismatch_flip sym pIn qIn bad)
    exact distinct ((block_owner clean hb hit lp (by simp [keys])).trans
      (block_owner clean hit hc (by simp [keys]) rq))

#print axioms matching_iff
#print axioms blocks_perm
#print axioms blocks_separated

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match
