import AffineConditionalSyndromeCoordinateComponentsNative
import AffineConditionalSyndromeJointDenseNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.BasisComponents

open Cslib Cslib.BitString
open scoped BigOperators

set_option maxHeartbeats 2800000

/-- Keep the index set unchanged while removing one basis direction from the span test. -/
def withoutDirection (bs : Options) (i : Nat) : Options :=
  List.ofFn (fun j : Fin bs.length => if j.val = i then [] else bs[j.val])

def coordinates (bs : Options) (x : Bits) : Bits :=
  (List.range bs.length).map (fun i => !inSpan (withoutDirection bs i) x)

theorem coordinates_length (bs : Options) (x : Bits) : (coordinates bs x).length = bs.length := by
  simp [coordinates]

def decode (m : Nat) (bs : Options) : Word bs.length →ₗ[Bool] span m bs where
  toFun c := ⟨∑ i : Fin bs.length, c i • ofList m bs[i.val],
    (span m bs).sum_mem (fun i _ => (span m bs).smul_mem _ (own_span _ (List.getElem_mem i.isLt)))⟩
  map_add' a b := by
    apply Subtype.ext
    change (∑ i : Fin bs.length, (a i + b i) • ofList m bs[i.val]) =
      (∑ i : Fin bs.length, a i • ofList m bs[i.val]) +
      (∑ i : Fin bs.length, b i • ofList m bs[i.val])
    simp only [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by
    apply Subtype.ext
    change (∑ i : Fin bs.length, (c * a i) • ofList m bs[i.val]) =
      c • (∑ i : Fin bs.length, a i • ofList m bs[i.val])
    simp only [mul_smul,Finset.smul_sum]

theorem decode_read (m : Nat) (bs : Options) (c : Word bs.length) :
    ((decode m bs c : span m bs) : Word m) =
      ∑ i : Fin bs.length,c i • ofList m bs[i.val] := rfl

theorem decode_surjective (m : Nat) (bs : Options) : Function.Surjective (decode m bs) := by
  intro x
  have used := x.property
  change (x : Word m) ∈ Submodule.span Bool (Set.range fun j : Fin bs.length => ofList m bs[j.val]) at used
  rw [Submodule.mem_span_range_iff_exists_fun] at used
  obtain ⟨c,h⟩ := used
  exact ⟨c,Subtype.ext h⟩

theorem hull_decode_bijective {m : Nat} {rows : Options}
    (width : ∀ v ∈ rows,v.length = m) : Function.Bijective (decode m (DensePair.hull rows)) := by
  classical
  let r := DensePair.hull rows
  have dst : Nat.card (span m r) = 2^r.length := DensePair.hull_card width
  have src : Nat.card (Word r.length) = 2^r.length := by
    simp [Nat.card_eq_fintype_card]
  exact (Nat.bijective_iff_surjective_and_card (decode m r)).mpr
    ⟨decode_surjective _ _,src.trans dst.symm⟩

private theorem span_ofFn {n : Nat} (m : Nat) (f : Fin n → Bits) :
    span m (List.ofFn f) = Submodule.span Bool (Set.range fun i => ofList m (f i)) := by
  unfold span
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨i.cast (List.length_ofFn (f := f)),?_⟩
    exact congrArg (ofList m) (List.getElem_ofFn (f := f) i.isLt).symm
  · rintro ⟨i,rfl⟩
    refine ⟨i.cast (List.length_ofFn (f := f)).symm,?_⟩
    have inside : i.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using i.isLt
    exact congrArg (ofList m) (List.getElem_ofFn (f := f) inside)

private theorem omitted_span {m : Nat} (bs : Options) (i : Fin bs.length) (x : Word m) :
    x ∈ span m (withoutDirection bs i.val) ↔
      ∃ c : Word bs.length,c i = false ∧ ((decode m bs c : span m bs) : Word m) = x := by
  rw [withoutDirection,span_ofFn,Submodule.mem_span_range_iff_exists_fun]
  have term (c : Word bs.length) (j : Fin bs.length) :
      c j • ofList m (if j.val = i.val then [] else bs[j.val]) =
        (if j = i then false else c j) • ofList m bs[j.val] := by
    by_cases h : j = i
    · subst j
      have zero : ofList m [] = 0 := by funext k; rfl
      simp [zero,← Bool.zero_eq_false]
    · have ne : j.val ≠ i.val := fun eq => h (Fin.ext eq)
      simp [ne,h]
  simp only [decode_read]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨fun j => if j = i then false else c j,by simp,?_⟩
    simpa only [term] using h
  · rintro ⟨c,cz,h⟩
    have eq (j : Fin bs.length) : (if j = i then false else c j) = c j := by
      by_cases hj : j = i
      · subst j; simp [cz]
      · simp [hj]
    exact ⟨c,by simpa only [term,eq] using h⟩

theorem coordinate_read {m : Nat} {bs : Options} (indep : Function.Injective (decode m bs))
    {x : Bits} (width : x.length = m) {c : Word bs.length}
    (read : ((decode m bs c : span m bs) : Word m) = ofList m x) :
    ofList bs.length (coordinates bs x) = c := by
  funext i
  have inside : i.val < (coordinates bs x).length := by simpa only [coordinates_length] using i.isLt
  rw [ofList,List.getD_eq_getElem _ _ inside]
  have bit : (coordinates bs x)[i.val] = !inSpan (withoutDirection bs i.val) x := by
    simp [coordinates,List.getElem_range]
  rw [bit]
  have inactive : inSpan (withoutDirection bs i.val) x = true ↔ c i = false := by
    rw [inSpan_exact,width,omitted_span,← read]
    constructor
    · rintro ⟨d,hd,same⟩
      have eq : d = c := indep (Subtype.ext same)
      exact eq ▸ hd
    · intro h
      exact ⟨c,h,rfl⟩
  cases h : c i
  · simp [inactive.mpr h]
  · have no : inSpan (withoutDirection bs i.val) x = false :=
      Bool.eq_false_iff.mpr (fun yes => Bool.noConfusion (h.symm.trans (inactive.mp yes)))
    simp [no]

def translate (bs : Options) (rows : Blocks) : Blocks :=
  rows.map (List.map (coordinates bs))

theorem choices_translate {m : Nat} {bs : Options} (indep : Function.Injective (decode m bs))
    (rows : Blocks) (width : ∀ x ∈ rows.flatten,x.length = m)
    (covered : span m rows.flatten ≤ span m bs) (u : Word bs.length) :
    u ∈ choices bs.length (translate bs rows) ↔
      ((decode m bs u : span m bs) : Word m) ∈ choices m rows := by
  induction rows generalizing u with
  | nil =>
    change u = 0 ↔ ((decode m bs u : span m bs) : Word m) = 0
    constructor
    · rintro rfl
      exact congrArg Subtype.val (map_zero (decode m bs))
    · intro h
      exact indep (Subtype.ext (h.trans (congrArg Subtype.val (map_zero (decode m bs))).symm))
  | cons r rows ih =>
    have tail (x) (hx : x ∈ rows.flatten) : x ∈ (r :: rows).flatten :=
      List.mem_append_right _ hx
    have coversTail := (span_mono m tail).trans covered
    have widthsTail x hx := width x (tail x hx)
    have reads (x : Bits) (used : x ∈ r) : ∃ c : Word bs.length,
        c = ofList bs.length (coordinates bs x) ∧
          ((decode m bs c : span m bs) : Word m) = ofList m x := by
      have inList : x ∈ (r :: rows).flatten := List.mem_append_left _ used
      obtain ⟨c,h⟩ := decode_surjective m bs ⟨ofList m x,covered (own_span m inList)⟩
      have read : ((decode m bs c : span m bs) : Word m) = ofList m x := congrArg Subtype.val h
      exact ⟨c,(coordinate_read indep (width x inList) read).symm,read⟩
    change (∃ x ∈ r.map (coordinates bs),∃ y ∈ choices bs.length (translate bs rows),
        ofList bs.length x + y = u) ↔
      ∃ x ∈ r,∃ y ∈ choices m rows,
        ofList m x + y = ((decode m bs u : span m bs) : Word m)
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      obtain ⟨c,code,read⟩ := reads v hv
      refine ⟨v,hv,((decode m bs y : span m bs) : Word m),(ih widthsTail coversTail y).mp hy,?_⟩
      rw [← code,map_add]
      change ofList m v + _ = ((decode m bs c : span m bs) : Word m) + _
      rw [read]
    · rintro ⟨x,hx,y,hy,eq⟩
      obtain ⟨c,code,read⟩ := reads x hx
      obtain ⟨d,hd⟩ := decode_surjective m bs ⟨y,coversTail (choices_span hy)⟩
      have readTail : ((decode m bs d : span m bs) : Word m) = y := congrArg Subtype.val hd
      refine ⟨coordinates bs x,List.mem_map_of_mem hx,d,
        (ih widthsTail coversTail d).mpr (readTail.symm ▸ hy),?_⟩
      rw [← code]
      apply indep
      rw [map_add]
      apply Subtype.ext
      change ((decode m bs c : span m bs) : Word m) + ((decode m bs d : span m bs) : Word m) = _
      rwa [read,readTail]

/-- Normalize each option block independently so constant offsets cannot glue components. -/
def normalize (q : Instance) : Instance :=
  (listXor q.1.length (q.1 :: q.2.map DensePair.anchor), FiberMass.normalized q.1.length q.2)

theorem normalize_exact (q : Instance) : RePair.HasSum q ↔ RePair.HasSum (normalize q) := by
  unfold RePair.HasSum normalize
  dsimp only
  rw [length_listXor,FiberMass.xor_read,List.map_cons,List.sum_cons,List.map_map]
  exact FiberMass.shift_choices _ _ _

theorem normalize_width (q : Instance) :
    ∀ x ∈ (normalize q).2.flatten,x.length = (normalize q).1.length := by
  intro x used
  obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp used
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,_,rfl⟩ := DensePair.normalize_mem.mp hx
  simp [normalize]

def basis (q : Instance) : Options := DensePair.hull q.2.flatten

def transform (q : Instance) (bs : Options) : Instance :=
  (coordinates bs q.1,translate bs q.2)

theorem transform_exact (q : Instance) (wide : ∀ x ∈ q.2.flatten,x.length = q.1.length)
    (hit : inSpan (basis q) q.1 = true) : RePair.HasSum (transform q (basis q)) ↔ RePair.HasSum q := by
  let m := q.1.length
  let bs := basis q
  have within : ofList m q.1 ∈ span m bs := (inSpan_exact bs q.1).mp hit
  have bij : Function.Bijective (decode m bs) := hull_decode_bijective wide
  obtain ⟨c,decoded⟩ := bij.surjective ⟨ofList m q.1,within⟩
  have eq : ((decode m bs c : span m bs) : Word m) = ofList m q.1 := congrArg Subtype.val decoded
  have read := coordinate_read bij.injective rfl eq
  have statement := choices_translate bij.injective q.2 wide (DensePair.hull_covers wide) c
  unfold RePair.HasSum transform
  dsimp only
  rw [coordinates_length,read]
  simpa only [eq,m,bs] using statement

theorem outside_basis {q : Instance} (wide : ∀ x ∈ q.2.flatten,x.length = q.1.length)
    (miss : inSpan (basis q) q.1 = false) : ¬ RePair.HasSum q := by
  intro h
  exact Bool.false_ne_true (miss.symm.trans ((inSpan_exact _ _).mpr
    (DensePair.hull_covers wide (choices_span h))))

def attempt (q : Instance) : Option Bool :=
  let norm := normalize q
  let bs := basis norm
  if inSpan bs norm.1 then CoordinateComponents.attempt (transform norm bs) else some false

theorem attempt_sound {q : Instance} {v : Bool} (out : attempt q = some v) :
    v = true ↔ RePair.HasSum q := by
  let norm := normalize q
  have width := normalize_width q
  change (if inSpan (basis norm) norm.1 then CoordinateComponents.attempt (transform norm (basis norm))
    else some false) = some v at out
  cases check : inSpan (basis norm) norm.1 with
  | true =>
    exact (CoordinateComponents.attempt_sound (by simpa only [check,ite_true] using out)).trans
      ((transform_exact norm width check).trans (normalize_exact q).symm)
  | false =>
    have eq : false = v := Option.some.inj (by simpa only [check,Bool.false_eq_true,ite_false] using out)
    have no := outside_basis width check
    simp [← eq,normalize_exact q,no]

end BooleanWitnessAlgebra.Conditional.Syndrome.BasisComponents

