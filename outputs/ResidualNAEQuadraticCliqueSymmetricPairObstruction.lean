import ResidualNAEQuadraticCliqueSymmetricPairPinnedEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet

open RootDebit (symmetricBias)

set_option maxHeartbeats 1450000

def apartAt (es : List Coupling) (p q x : Key) : Bool :=
  (x != p) && (x != q) && (bias es p x != bias es q x)

def similar (es : List Coupling) (ps : List Key) (p q : Key) : Bool :=
  (penalty es p == penalty es q) && ps.all (fun x => !(apartAt es p q x))

def Stable (es : List Coupling) (ps : List Key) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, ∀ r ∈ ps,
    similar es ps p q = true ∨ similar es ps p r = true ∨ similar es ps q r = true

theorem similar_iff {es : List Coupling} {ps : List Key} {p q : Key} :
    similar es ps p q = true ↔ penalty es p = penalty es q ∧
      ∀ x ∈ ps, x ≠ p → x ≠ q → bias es p x = bias es q x := by
  simp only [similar,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true]
  constructor
  · rintro ⟨diag,agree⟩
    refine ⟨diag,?_⟩
    intro x hx pOff qOff
    simpa [apartAt,pOff,qOff] using agree x hx
  · rintro ⟨diag,agree⟩
    refine ⟨diag,?_⟩
    intro x hx
    by_cases pOff : x = p
    · simp [apartAt,pOff]
    by_cases qOff : x = q
    · simp [apartAt,qOff]
    simp [apartAt,agree x hx pOff qOff]

theorem similar_refl (es : List Coupling) (ps : List Key) (p : Key) : similar es ps p p = true :=
  similar_iff.mpr ⟨rfl,fun _ _ _ _ => rfl⟩

theorem similar_symm {es : List Coupling} {ps : List Key} {p q : Key}
    (h : similar es ps p q = true) : similar es ps q p = true := by
  obtain ⟨diag,w⟩ := similar_iff.mp h
  exact similar_iff.mpr ⟨diag.symm,fun x hx qOff pOff => (w x hx pOff qOff).symm⟩

theorem bias_symm {es : List Coupling} {ps : List Key} (sym : symmetricBias es ps = true)
    {p q : Key} (hp : p ∈ ps) (hq : q ∈ ps) : bias es p q = bias es q p :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp sym (x := p) hp) (x := q) hq)

theorem symmetric_sub {es : List Coupling} {ps qs : List Key} (sym : symmetricBias es ps = true)
    (sub : qs ⊆ ps) : symmetricBias es qs = true :=
  List.all_eq_true.mpr (fun _ hp => List.all_eq_true.mpr (fun _ hq => beq_iff_eq.mpr (bias_symm sym (sub hp) (sub hq))))

theorem similar_trans {es : List Coupling} {ps : List Key} (sym : symmetricBias es ps = true)
    {p q r : Key} (hp : p ∈ ps) (hq : q ∈ ps) (hr : r ∈ ps)
    (a : similar es ps p q = true) (b : similar es ps q r = true) : similar es ps p r = true := by
  by_cases pq : p = q
  · subst q
    exact b
  by_cases qr : q = r
  · subst r
    exact a
  by_cases pr : p = r
  · subst r
    exact similar_refl ..
  obtain ⟨da,wa⟩ := similar_iff.mp a
  obtain ⟨db,wb⟩ := similar_iff.mp b
  refine similar_iff.mpr ⟨da.trans db,?_⟩
  intro x hx xp xr
  by_cases xq : x = q
  · subst x
    have left := wa r hr (fun e => pr e.symm) (fun e => qr e.symm)
    have right := wb p hp pq pr
    rw [bias_symm sym hp hr,bias_symm sym hq hr] at left
    rw [bias_symm sym hq hp] at right
    exact right.trans left
  · exact (wa x hx xp xq).trans (wb x hx xq xr)

theorem similar_sub {es : List Coupling} {ps qs : List Key} {p q : Key}
    (sub : qs ⊆ ps) (h : similar es ps p q = true) : similar es qs p q = true := by
  obtain ⟨diag,test⟩ := similar_iff.mp h
  exact similar_iff.mpr ⟨diag,fun x hx => test x (sub hx)⟩

theorem stable_sub {es : List Coupling} {ps qs : List Key}
    (sub : qs ⊆ ps) (h : Stable es ps) : Stable es qs := by
  intro p hp q hq r hr
  rcases h p (sub hp) q (sub hq) r (sub hr) with a | b | c
  · exact .inl (similar_sub sub a)
  · exact .inr (.inl (similar_sub sub b))
  · exact .inr (.inr (similar_sub sub c))

def witness (es : List Coupling) (ps : List Key) (p q : Key) : List Key :=
  (ps.find? (apartAt es p q)).toList

theorem witness_subset (es : List Coupling) (ps : List Key) (p q : Key) : witness es ps p q ⊆ ps := by
  intro x hx
  unfold witness at hx
  cases hit : ps.find? (apartAt es p q) with
  | none => simp [hit] at hx
  | some y =>
    have eq : x = y := by simpa [hit] using hx
    exact eq.symm ▸ List.mem_of_find?_eq_some hit

theorem witness_size (es : List Coupling) (ps : List Key) (p q : Key) : (witness es ps p q).length ≤ 1 := by
  unfold witness
  cases ps.find? (apartAt es p q) <;> simp [Option.toList]

theorem witness_keeps_failure {es : List Coupling} {ps qs : List Key} {p q : Key}
    (fail : similar es ps p q = false) (retained : witness es ps p q ⊆ qs) :
    similar es qs p q = false := by
  apply Bool.eq_false_of_not_eq_true
  intro accepted
  obtain ⟨diag,yes⟩ := similar_iff.mp accepted
  have test : ps.all (fun x => !(apartAt es p q x)) = false := by
    simpa [similar,diag] using fail
  have hit : ∃ x, ps.find? (apartAt es p q) = some x := by
    cases found : ps.find? (apartAt es p q) with
    | none =>
      have all : ps.all (fun x => !(apartAt es p q x)) = true :=
        List.all_eq_true.mpr (fun x hx => by simpa using List.find?_eq_none.mp found x hx)
      rw [test] at all
      cases all
    | some x => exact ⟨x,rfl⟩
  obtain ⟨x,hx⟩ := hit
  have present : x ∈ qs := retained (by simp [witness,hx])
  have conflict := List.find?_some hx
  simp only [apartAt,Bool.and_eq_true,bne_iff_ne] at conflict
  exact conflict.2 (yes x present conflict.1.1 conflict.1.2)

def otherClass (es : List Coupling) (ps : List Key) : List Key :=
  ps.filter (fun p => !(similar es ps (first ps) p))

def third (es : List Coupling) (ps : List Key) : Option Key :=
  let ys := otherClass es ps
  ys.find? (fun p => !(similar es ps (first ys) p))

def packTriple (es : List Coupling) (ps : List Key) (x y z : Key) : List Key :=
  ([x,y,z] ++ witness es ps x y ++ witness es ps x z ++ witness es ps y z).eraseDups

def obstruction (es : List Coupling) (ps : List Key) : Option (List Key) :=
  (third es ps).map (packTriple es ps (first ps) (first (otherClass es ps)))

structure Obstructs (es : List Coupling) (b : List Key) : Prop where
  nonempty : b ≠ []
  distinct : b.Nodup
  size : b.length ≤ 6
  persists : ∀ xs : List Key, b ⊆ xs → ¬ Stable es xs

theorem first_mem {ps : List Key} {p : Key} (h : p ∈ ps) : first ps ∈ ps := by
  cases ps with
  | nil => cases h
  | cons q qs => exact List.mem_cons_self

private theorem other_mem {es : List Coupling} {ps : List Key} {p : Key} (h : p ∈ otherClass es ps) :
    p ∈ ps ∧ similar es ps (first ps) p = false := by
  obtain ⟨left,right⟩ := List.mem_filter.mp h
  exact ⟨left,by simpa using right⟩

theorem obstruction_sound {es : List Coupling} {ps b : List Key} (h : obstruction es ps = some b) :
    b ⊆ ps ∧ Obstructs es b := by
  let x := first ps
  let y := first (otherClass es ps)
  unfold obstruction at h
  cases found : third es ps with
  | none => simp [found] at h
  | some z =>
    rw [found,Option.map_some] at h
    obtain rfl := Option.some.inj h
    have prep : (otherClass es ps).find? (fun p => !(similar es ps y p)) = some z := found
    have hz := List.mem_of_find?_eq_some prep
    have hy := first_mem hz
    obtain ⟨hz',xz⟩ := other_mem hz
    obtain ⟨hy',xy⟩ := other_mem hy
    have yz : similar es ps y z = false := by simpa using List.find?_some prep
    have hx : x ∈ ps := first_mem hz'
    let raw := [x,y,z] ++ witness es ps x y ++ witness es ps x z ++ witness es ps y z
    change raw.eraseDups ⊆ ps ∧ Obstructs es raw.eraseDups
    have headX : x ∈ raw.eraseDups := by simp [raw]
    have size : raw.eraseDups.length ≤ 6 := by
      apply (List.eraseDups_sublist raw).length_le.trans
      have a := witness_size es ps x y
      have b := witness_size es ps x z
      have c := witness_size es ps y z
      simp only [raw,List.length_append,List.length_cons,List.length_nil]
      omega
    refine ⟨?_,⟨fun no => List.not_mem_nil (no ▸ headX),List.nodup_eraseDups _,size,?_⟩⟩
    · intro q hq
      have v : q ∈ raw := List.mem_eraseDups.mp hq
      simp only [raw,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at v
      rcases v with ((front | a) | b) | c
      · rcases front with rfl | rfl | rfl
        · exact hx
        · exact hy'
        · exact hz'
      · exact witness_subset es ps x y a
      · exact witness_subset es ps x z b
      · exact witness_subset es ps y z c
    · intro qs sub stable
      have keep (u : Key) (hu : u ∈ raw) : u ∈ qs := sub (List.mem_eraseDups.mpr hu)
      have xy' : similar es ps x y = false := xy
      have xz' : similar es ps x z = false := xz
      have a := witness_keeps_failure xy' (fun u hu => keep u (by simp [raw,hu]))
      have b := witness_keeps_failure xz' (fun u hu => keep u (by simp [raw,hu]))
      have c := witness_keeps_failure yz (fun u hu => keep u (by simp [raw,hu]))
      have classify := stable x (keep x (by simp [raw])) y (keep y (by simp [raw])) z (keep z (by simp [raw]))
      simp [a,b,c] at classify

private theorem no_third_same {es : List Coupling} {ps : List Key} (h : third es ps = none) :
    ∀ p ∈ otherClass es ps, similar es ps (first (otherClass es ps)) p = true := by
  intro p hp
  simpa using List.find?_eq_none.mp h p hp

theorem no_obstruction_stable {es : List Coupling} {ps : List Key} (sym : symmetricBias es ps = true)
    (h : obstruction es ps = none) : Stable es ps := by
  have none : third es ps = none := by simpa [obstruction] using h
  intro p hp q hq r hr
  have paired {u v : Key} (hu : u ∈ ps) (hv : v ∈ ps)
      (eq : similar es ps (first ps) u = similar es ps (first ps) v) :
      similar es ps u v = true := by
    by_cases yes : similar es ps (first ps) u = true
    · exact similar_trans sym hu (first_mem hu) hv (similar_symm yes) (eq ▸ yes)
    · have no : similar es ps (first ps) u = false := Bool.eq_false_of_not_eq_true yes
      have nope := eq ▸ no
      have uo : u ∈ otherClass es ps := List.mem_filter.mpr ⟨hu,by simp [no]⟩
      have vo : v ∈ otherClass es ps := List.mem_filter.mpr ⟨hv,by simp [nope]⟩
      have yo := (other_mem (first_mem uo)).1
      exact similar_trans sym hu yo hv (similar_symm (no_third_same none u uo)) (no_third_same none v vo)
  by_cases a : similar es ps (first ps) p = similar es ps (first ps) q
  · exact .inl (paired hp hq a)
  by_cases b : similar es ps (first ps) p = similar es ps (first ps) r
  · exact .inr (.inl (paired hp hr b))
  have c : similar es ps (first ps) q = similar es ps (first ps) r := by
    cases hp' : similar es ps (first ps) p <;> cases hq' : similar es ps (first ps) q <;>
      cases hr' : similar es ps (first ps) r <;> simp_all
  exact .inr (.inr (paired hq hr c))

theorem obstruction_complete {es : List Coupling} {ps : List Key} (sym : symmetricBias es ps = true) :
    obstruction es ps = none ↔ Stable es ps := by
  constructor
  · exact no_obstruction_stable sym
  · intro stable
    cases h : obstruction es ps with
    | none => rfl
    | some b =>
      have ⟨sub,bad⟩ := obstruction_sound h
      exact (bad.persists _ sub stable).elim

#print axioms similar_trans
#print axioms stable_sub
#print axioms witness_keeps_failure
#print axioms obstruction_sound
#print axioms obstruction_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet
