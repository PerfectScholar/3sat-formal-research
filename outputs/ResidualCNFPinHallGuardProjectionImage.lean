import ResidualCNFPinHallCofactorFactored
import ResidualScopeGuardWitnessPropagationPrivateSplitNative

/-! One private relay per source row can preserve the entire visible CNF under projection. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys.GuardProjectionImage

open Cslib.Logic.PL Finset
open CanonicalResidual.PinSummary.ExteriorScope
open ChoiceCapacity.HallCore (neighbors outside_matching)
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)
open ConflictTransversal.ClassRelaxation (Color)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation

abbrev visible := PrivateSplit.visible
abbrev relay := PrivateSplit.wire

theorem visible_injective : Function.Injective visible := by
  intro a b h
  unfold visible PrivateSplit.visible at h
  omega

theorem relay_injective : Function.Injective relay := by
  intro a b h
  unfold relay PrivateSplit.wire at h
  omega

theorem relay_ne_visible (i v : Nat) : relay i ≠ visible v := by
  unfold relay visible PrivateSplit.wire PrivateSplit.visible
  omega

def protectedNames (f : CNF Nat) : List Nat := f.distinctVars.map visible

def side (r : Clause Nat) (b : Bool) : Clause Nat :=
  if b then PrivateSplit.back r else PrivateSplit.front r

def splitClause (r : Clause Nat) (i : Nat) (b : Bool) : Clause Nat :=
  side r b ++ [(relay i,b)]

def encodeImage (f : CNF Nat) : Problem :=
  ((PrivateSplit.encode f).1,protectedNames f)

theorem relay_outside (f : CNF Nat) (i : Nat) : relay i ∉ protectedNames f := by
  intro h
  obtain ⟨v,_,eq⟩ := List.mem_map.mp h
  exact relay_ne_visible i v eq.symm

theorem mem_lifted {f : CNF Nat} {r : Clause Nat} :
    r ∈ (encodeImage f).1 ↔ ∃ c i b, f[i]? = some c ∧ r = splitClause c i b := by
  constructor
  · intro used
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
    obtain ⟨c,i,seen,rfl | rfl⟩ := PrivateSplit.board_mem.mp hd
    · exact ⟨c,i,false,List.mem_zipIdx_iff_getElem?.mp seen,rfl⟩
    · exact ⟨c,i,true,List.mem_zipIdx_iff_getElem?.mp seen,rfl⟩
  · rintro ⟨c,i,b,read,rfl⟩
    have seen : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr read
    cases b
    · exact List.mem_map.mpr ⟨PrivateSplit.fact c i,PrivateSplit.board_mem.mpr ⟨c,i,seen,Or.inl rfl⟩,rfl⟩
    · exact List.mem_map.mpr ⟨PrivateSplit.denial c i,PrivateSplit.board_mem.mpr ⟨c,i,seen,Or.inr rfl⟩,rfl⟩

theorem side_in_scope {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) {l : Literal Nat}
    {b : Bool} (live : l ∈ side r b) : l.1 ∈ protectedNames f := by
  have occurs : l ∈ r.relabel visible := by
    cases b
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp live
      exact List.mem_map_of_mem ((List.take_sublist ..).subset hm)
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp live
      exact List.mem_map_of_mem ((List.drop_sublist ..).subset hm)
  obtain ⟨⟨v,s⟩,seen,rfl⟩ := List.mem_map.mp occurs
  exact List.mem_map.mpr ⟨v,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,s,seen⟩),rfl⟩

theorem split_exact {f : CNF Nat} {r : Clause Nat} (h : r ∈ f) (i : Nat) (b : Bool) :
    (inner (protectedNames f) (splitClause r i b),
      outer (protectedNames f) (splitClause r i b)) = (side r b,[(relay i,b)]) := by
  have close : (side r b).filter (fun l => (protectedNames f).contains l.1) = side r b :=
    List.filter_eq_self.mpr fun l hl => List.contains_iff_mem.mpr (side_in_scope h hl)
  have away : (side r b).filter (fun l => !(protectedNames f).contains l.1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨seen,deny⟩ := List.mem_filter.mp hl
    rw [List.contains_iff_mem.mpr (side_in_scope h seen)] at deny
    contradiction
  have no : (protectedNames f).contains (relay i) = false :=
    Bool.eq_false_iff.mpr (fun h => relay_outside f i (List.contains_iff_mem.mp h))
  simp only [PinSummary.ExteriorScope.inner,outer,splitClause,List.filter_append,List.filter_cons,no,
    Bool.false_eq_true,Bool.not_false,ite_true,ite_false,List.filter_nil,List.append_nil,
    List.nil_append,close,away]

private theorem protected_away_from_old (f : CNF Nat) {v : Nat} (active : v ∈ protectedNames f) :
    v ∉ PrivateSplit.scope f := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp active
  intro used
  obtain ⟨⟨_,i⟩,_,eq⟩ := List.mem_map.mp used
  exact relay_ne_visible i w eq

private theorem visible_or_old {f : CNF Nat} {v : Nat} (used : v ∈ (encodeImage f).1.vars) :
    v ∈ protectedNames f ∨ v ∈ PrivateSplit.scope f := by
  obtain ⟨row,hr,s,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨c,i,b,read,rfl⟩ := mem_lifted.mp hr
  rcases List.mem_append.mp lit with sideHit | wireHit
  · exact Or.inl (side_in_scope (List.mem_of_getElem? read) sideHit)
  · have same := congrArg Prod.fst (List.mem_singleton.mp wireHit)
    change v = relay i at same
    exact Or.inr (same ▸ List.mem_map.mpr ⟨(c,i),List.mem_zipIdx_iff_getElem?.mpr read,rfl⟩)

theorem pointwise_projection (f : CNF Nat) (a : Nat → Bool) :
    (CNF.relabel visible f).eval a = true ↔
      ∃ z, (encodeImage f).1.eval (blend (protectedNames f) a z) = true := by
  have previous (b : Nat → Bool) := projection_exact (PrivateSplit.compile_encode f) b
  rw [← PrivateSplit.board_exact]
  constructor
  · intro h
    obtain ⟨z,agree,model⟩ := (previous a).mp h
    refine ⟨z,?_⟩
    have same : blend (protectedNames f) a z = z := by
      funext v
      by_cases inside : v ∈ protectedNames f
      · simpa [blend,inside] using (agree v (protected_away_from_old f inside)).symm
      · simp [blend,inside]
    rw [same]
    exact model
  · rintro ⟨z,model⟩
    let b (v : Nat) : Bool := if v ∈ PrivateSplit.scope f then z v else a v
    apply (previous a).mpr
    refine ⟨b,fun v off => ?_,?_⟩
    · change v ∉ PrivateSplit.scope f at off
      simp [b,off]
    have same : (encodeImage f).1.eval b = (encodeImage f).1.eval (blend (protectedNames f) a z) := by
      apply CNF.eval_congr
      intro v used
      rcases visible_or_old used with protectedVar | oldVar
      · simp [b,blend,protectedVar,protected_away_from_old f protectedVar]
      · have outside : v ∉ protectedNames f := fun h => protected_away_from_old f h oldVar
        simp [b,blend,oldVar,outside]
    exact same.trans model

theorem image_width {f : CNF Nat} (short : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ (encodeImage f).1, r.length ≤ 3 :=
  PrivateSplit.encode_width short

private theorem index_for_row {p : Problem} {c : Clause Nat} (h : c ∈ p.1) :
    ∃ j : Index p, rowAt p j = c := by
  obtain ⟨i,inside,read⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i,(encode_length p).symm ▸ inside⟩,read⟩

private theorem only_color {f : CNF Nat} {r : Clause Nat} {i : Nat} {b : Bool}
    (used : r ∈ f) {j : Index (encodeImage f)} (read : rowAt (encodeImage f) j = splitClause r i b)
    (c : Color) : c ∈ colors (encode (encodeImage f)) j ↔ c = Sum.inl (relay i) := by
  rw [row_color,read]
  constructor
  · rintro ⟨v,rfl,free,s,hit⟩
    rcases List.mem_append.mp hit with sideHit | listed
    · exact (free (side_in_scope used sideHit)).elim
    · exact congrArg Sum.inl (congrArg Prod.fst (List.mem_singleton.mp listed))
  · rintro rfl
    exact ⟨relay i,rfl,relay_outside f i,b,List.mem_append_right _ (by simp)⟩

theorem hall_keeps_image (f : CNF Nat) (i : Index (encodeImage f)) :
    i.val ∈ indices (encodeImage f) := by
  classical
  obtain ⟨_,core,upper,top,_,membership⟩ := index_characterization (encodeImage f)
  obtain ⟨pick,inject,offered⟩ := outside_matching upper top
  apply (membership i).mpr
  by_contra outside
  obtain ⟨r,n,b,read,display⟩ := mem_lifted.mp (show rowAt (encodeImage f) i ∈ (encodeImage f).1
    from List.getElem_mem _)
  obtain ⟨j,other⟩ := index_for_row (mem_lifted.mpr ⟨r,n,!b,read,rfl⟩)
  have original := List.mem_of_getElem? read
  have notSame : i ≠ j := by
    intro eq
    have equal := display.symm.trans ((congrArg (rowAt (encodeImage f)) eq).trans other)
    have h : (relay n,b) ∈ splitClause r n b := List.mem_append_right _ (by simp)
    rcases List.mem_append.mp (equal ▸ h) with sideHit | unit
    · exact relay_outside f n (side_in_scope original sideHit)
    · have impossible := congrArg Prod.snd (List.mem_singleton.mp unit)
      cases b <;> contradiction
  let a : {j : Index (encodeImage f) // j ∉ core} := ⟨i,outside⟩
  obtain ⟨aHas,aFree⟩ := Finset.mem_sdiff.mp (offered a)
  have sameA : pick a = Sum.inl (relay n) := (only_color original display _).mp aHas
  have jAway : j ∉ core := fun h => aFree (Finset.mem_biUnion.mpr
    ⟨j,h,(only_color original other _).mpr sameA⟩)
  let d : {j : Index (encodeImage f) // j ∉ core} := ⟨j,jAway⟩
  have sameD : pick d = Sum.inl (relay n) :=
    (only_color original other _).mp (Finset.mem_sdiff.mp (offered d)).1
  exact notSame (congrArg Subtype.val (inject (sameA.trans sameD.symm)))

theorem trim_image (f : CNF Nat) : trim (encodeImage f) = (encodeImage f).1 := by
  have keep : ((encodeImage f).1.zipIdx.filter fun r => (indices (encodeImage f)).contains r.2) =
      (encodeImage f).1.zipIdx := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hr)
    let i : Index (encodeImage f) := ⟨r.2,(encode_length (encodeImage f)).symm ▸ hi⟩
    exact List.contains_iff_mem.mpr (hall_keeps_image f i)
  unfold trim retain
  rw [keep,List.zipIdx_map_fst]

#print axioms pointwise_projection
#print axioms image_width
#print axioms hall_keeps_image
#print axioms trim_image

end CanonicalResidual.CNFPinHall.CofactorKeys.GuardProjectionImage
