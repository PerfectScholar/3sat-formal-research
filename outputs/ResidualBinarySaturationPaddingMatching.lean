import ResidualBinarySaturationTriangleFreePigeonhole
import ResidualAffineEmptyThreeRecovery
import ResidualChainMatchingLayout
import ResidualChainMatchingPigeonhole

/-! Recover the source of a triangle-free padded formula by its private
occurrence addresses. Search is bounded by the input length, and a
reconstructed image is checked as a subformula before using matching. -/
namespace CanonicalResidual.LocalBinary.PaddingMatching

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
  (Site core copy key link sites site_mem reads reads_get)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original same_index)
open ChainMatching.Layout (sameLits sameLits_exact)
open CanonicalResidual.AffineEmptyThreeEncoding.Recovery (even readPadding readPadding_exact)

set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

def ContainsRows (raw image : CNF Nat) : Prop :=
  ∀ r ∈ image, ∃ s ∈ raw, sameLits r s = true

def covers (raw image : CNF Nat) : Bool := image.all fun r => raw.any (sameLits r)

theorem covers_exact {raw image : CNF Nat} : covers raw image = true ↔ ContainsRows raw image := by
  simp only [covers,ContainsRows,List.all_eq_true,List.any_eq_true]

def address (i j : Nat) : Nat := copy (([],i),j)

def marker (i : Nat) : Clause Nat := core ([],i)

def hasMarker (f : CNF Nat) (i : Nat) : Bool := f.any (sameLits (marker i))

def sourceLit (r : Clause Nat) : Literal Nat :=
  let l := (r.find? even).getD (0,false)
  (l.1/2,l.2)

def readOccurrence (f : CNF Nat) (i j : Nat) : Literal Nat :=
  sourceLit ((f.find? fun r => r.contains (address i j,false)).getD [])

def readMiddle (f : CNF Nat) : CNF Nat :=
  (List.range f.flatten.length).filterMap fun i =>
    if hasMarker f i then some [readOccurrence f i 0,readOccurrence f i 1,readOccurrence f i 2] else none

private theorem source_entailment {raw image : CNF Nat} (seen : ContainsRows raw image)
    {a : Nat → Bool} (model : raw.eval a = true) : image.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨s,hs,same⟩ := seen r hr
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model s hs)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,((sameLits_exact r s).mp same).2 hl,yes⟩

private theorem address_eq {i j k l : Nat} (hj : j < 3) (hl : l < 3)
    (same : address i j = address k l) : i = k ∧ j = l := by
  change 4*(3*i+j)+1 = 4*(3*k+l)+1 at same
  omega

private theorem pad_does_not_read_address (g : Padding.Gadget) (k i j : Nat) (b : Bool)
    {r : Clause Nat} (used : r ∈ Padding.pad g k) (found : (address i j,b) ∈ r) : False := by
  obtain ⟨v,_,same⟩ := Padding.pad_names used (DistinctSupports.support_mem.mpr ⟨_,found,rfl⟩)
  unfold address copy at same
  have residue := congrArg (· % 4) same
  simp [Padding.newName_tag] at residue

private theorem marker_in {g : Padding.Gadget} {f : CNF Nat} {i : Nat} (hi : i < f.length) :
    marker i ∈ Encoding.encode g f := by
  have p : (f[i],i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  change core (f[i],i) ∈ Encoding.encode g f
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := core) p))

private theorem marker_literal_origin {g : Padding.Gadget} {f : CNF Nat} {i : Nat}
    {r : Clause Nat} (hr : r ∈ Encoding.encode g f) (seen : (address i 0,true) ∈ r) : i < f.length := by
  rcases List.mem_append.mp hr with inner | outside
  · rcases List.mem_append.mp inner with viaCore | viaLink
    · obtain ⟨⟨r,p⟩,indexed,rfl⟩ := List.mem_map.mp viaCore
      have indexedLen := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp indexed)).1
      change (address i 0,true) ∈ [(address p 0,true),(address p 1,true),(address p 2,true)] at seen
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true] at seen
      rcases seen with h | h | h
      · exact (address_eq (by decide) (by decide) h).1.symm ▸ indexedLen
      · exact (by decide : (0 : Nat) ≠ 1) (address_eq (by decide) (by decide) h).2 |>.elim
      · exact (by decide : (0 : Nat) ≠ 2) (address_eq (by decide) (by decide) h).2 |>.elim
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp viaLink
      simp only [link,List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with clash | eq | eq
      · exact ((by decide : true ≠ false) (congrArg Prod.snd clash)).elim
      · have keys : (address i 0) = original (reads s).1 := congrArg Prod.fst eq
        unfold address copy original at keys
        omega
      · have residues := congrArg (fun l : Literal Nat => l.1 % 4) eq
        simp [address,copy,Encoding.guard,Padding.newName_tag] at residues
  · obtain ⟨s,_,used⟩ := List.mem_flatMap.mp outside
    exact (pad_does_not_read_address g (key s) i 0 true used seen).elim

private theorem marker_found {raw f : CNF Nat} {g : Padding.Gadget} {i : Nat}
    (forward : ContainsRows raw (Encoding.encode g f)) (back : ContainsRows (Encoding.encode g f) raw) :
    hasMarker raw i = true ↔ i < f.length := by
  constructor
  · intro pass
    obtain ⟨r,hr,agrees⟩ := List.any_eq_true.mp pass
    have inside := ((sameLits_exact _ _).mp agrees).1 (List.mem_cons_self : (address i 0,true) ∈ marker i)
    obtain ⟨s,hs,same⟩ := back r hr
    exact marker_literal_origin hs (((sameLits_exact _ _).mp same).1 inside)
  · intro hi
    obtain ⟨r,hr,agrees⟩ := forward (marker i) (marker_in hi)
    exact List.any_eq_true.mpr ⟨r,hr,agrees⟩

private theorem unique_link {f : CNF Nat} {g : Padding.Gadget} {s : Site} (hs : s ∈ sites f)
    {r : Clause Nat} (hr : r ∈ Encoding.encode g f) (hit : (address s.1.2 s.2,false) ∈ r) : r = link g s := by
  rcases List.mem_append.mp hr with inner | outside
  · rcases List.mem_append.mp inner with atCore | atLink
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp atCore
      simp [core] at hit
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp atLink
      simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with eq | eq | eq
      · have keys : address s.1.2 s.2 = address t.1.2 t.2 := congrArg Prod.fst eq
        have index := address_eq (site_mem.mp hs).2 (site_mem.mp ht).2 keys
        have p : s.1 = t.1 := same_index (site_mem.mp hs).1 (site_mem.mp ht).1 index.1
        rw [show s = t from Prod.ext p index.2]
      · have keys : address s.1.2 s.2 = original (reads t).1 := congrArg Prod.fst eq
        unfold address copy original at keys
        omega
      · have residues := congrArg (fun l : Literal Nat => l.1 % 4) eq
        simp [address,copy,Encoding.guard,Padding.newName_tag] at residues
  · obtain ⟨t,_,used⟩ := List.mem_flatMap.mp outside
    exact (pad_does_not_read_address g (key t) s.1.2 s.2 false used hit).elim

private theorem source_of_link {g : Padding.Gadget} {s : Site} {r : Clause Nat}
    (same : sameLits r (link g s) = true) : sourceLit r = reads s := by
  let l : Literal Nat := (original (reads s).1,(reads s).2)
  have known : l ∈ link g s := by simp [l,link]
  have present : l ∈ r := ((sameLits_exact _ _).mp same).2 known
  have pass : even l = true := by simp [l,even,original]
  have eq : r.find? even = some l := by
    cases picked : r.find? even with
    | none => exact ((List.find?_eq_none.mp picked _ present) pass).elim
    | some t =>
      have legal := List.find?_some picked
      have listed := ((sameLits_exact _ _).mp same).1 (List.mem_of_find?_eq_some picked)
      simp only [link,List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl | rfl
      · simp [even,copy] at legal
        omega
      · rfl
      · have bad : (Encoding.guard g s).1 % 2 = 0 := beq_iff_eq.mp legal
        unfold Encoding.guard Padding.freshName at bad
        omega
  have half : original (reads s).1 / 2 = (reads s).1 := by unfold original; omega
  simp [sourceLit,eq,l,half]

private theorem occurrence_found {raw f : CNF Nat} {g : Padding.Gadget} {s : Site} (hs : s ∈ sites f)
    (forward : ContainsRows raw (Encoding.encode g f)) (back : ContainsRows (Encoding.encode g f) raw) :
    readOccurrence raw s.1.2 s.2 = reads s := by
  have originalRow : link g s ∈ Encoding.encode g f :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hs))
  obtain ⟨r,hr,yes⟩ := forward _ originalRow
  have anchor : (address s.1.2 s.2,false) ∈ link g s := List.mem_cons_self
  have seen : (address s.1.2 s.2,false) ∈ r := ((sameLits_exact ..).mp yes).1 anchor
  unfold readOccurrence
  cases found : raw.find? (fun r => r.contains (address s.1.2 s.2,false)) with
  | none => exact ((List.find?_eq_none.mp found _ hr) (List.contains_iff_mem.mpr seen)).elim
  | some t =>
    obtain ⟨d,hd,matchd⟩ := back _ (List.mem_of_find?_eq_some found)
    have foundKey : t.contains (address s.1.2 s.2,false) = true :=
      List.find?_some (p := fun (r : Clause Nat) => r.contains (address s.1.2 s.2,false)) found
    have used := ((sameLits_exact ..).mp matchd).1 (List.contains_iff_mem.mp foundKey)
    rw [unique_link hs hd used] at matchd
    exact source_of_link matchd

private theorem length_bounded {raw f : CNF Nat} {g : Padding.Gadget}
    (forward : ContainsRows raw (Encoding.encode g f)) : f.length ≤ raw.flatten.length := by
  let used : List (Literal Nat) := (List.range f.length).map fun i => (address i 0,true)
  have unique : used.Nodup := List.nodup_range.map (fun _ _ same =>
    (address_eq (by decide) (by decide) (congrArg Prod.fst same)).1)
  have within : used ⊆ raw.flatten := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    obtain ⟨r,hr,yes⟩ := forward (marker i) (marker_in (List.mem_range.mp hi))
    exact List.mem_flatten.mpr ⟨r,hr,((sameLits_exact ..).mp yes).1 List.mem_cons_self⟩
  simpa [used] using unique.length_le_of_subset within

theorem readMiddle_exact {raw f : CNF Nat} {g : Padding.Gadget} (width : ∀ r ∈ f,r.length = 3)
    (forward : ContainsRows raw (Encoding.encode g f)) (back : ContainsRows (Encoding.encode g f) raw) :
    readMiddle raw = f := by
  let read i := [readOccurrence raw i 0,readOccurrence raw i 1,readOccurrence raw i 2]
  have le := length_bounded forward
  have eq : raw.flatten.length = f.length + (raw.flatten.length - f.length) := by omega
  change (List.range raw.flatten.length).filterMap (fun i => if hasMarker raw i then some (read i) else none) = f
  rw [eq,List.range_add,List.filterMap_append]
  have only : ((List.range (raw.flatten.length - f.length)).map (f.length + ·)).filterMap
      (fun i => if hasMarker raw i then some (read i) else none) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨i,hi,when⟩ := List.mem_filterMap.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    have miss := Bool.eq_false_of_not_eq_true fun h =>
      (Nat.not_lt.mpr (Nat.le_add_right f.length j)) ((marker_found forward back).mp h)
    simp [miss] at when
  rw [only,List.append_nil]
  have hit : ∀ i ∈ List.range f.length, (if hasMarker raw i then some (read i) else none) = some (read i) :=
    fun _ h => ite_eq_left ((marker_found forward back).mpr (List.mem_range.mp h))
  rw [List.filterMap_eq_map_iff_forall_eq_some.mpr hit]
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hp : (f[i],i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
  have can (j : Nat) (hj : j < 3) : ((f[i],i),j) ∈ sites f := site_mem.mpr ⟨hp,hj⟩
  have len := width _ (List.getElem_mem hj)
  simp only [List.getElem_map,List.getElem_range,read,occurrence_found (can 0 (by decide)) forward back,
    occurrence_found (can 1 (by decide)) forward back,occurrence_found (can 2 (by decide)) forward back]
  obtain ⟨l,k,m,eq⟩ := List.length_eq_three.mp len
  simp [eq,reads,CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.read]

def candidate (raw : CNF Nat) : CNF Nat := readPadding (readMiddle raw)

def certifies (g : Padding.Gadget) (raw source : CNF Nat) : Bool :=
  let mid := AffineEmptyThreeEncoding.Padding.padded source
  EUThreeSAT.syntaxCheck mid && covers raw (Encoding.encode g mid)

def rejects (g : Padding.Gadget) (raw : CNF Nat) : Bool :=
  let source := candidate raw
  ChainMatching.reject source && certifies g raw source

def run (g : Padding.Gadget) (raw : CNF Nat) : Option Bool :=
  if rejects g raw then some false else ThreePin.run raw

theorem certifies_entails {g : Padding.Gadget} {raw source : CNF Nat}
    (checked : certifies g raw source = true) : raw.Satisfiable → source.Satisfiable := by
  obtain ⟨wellFormed,included⟩ := Bool.and_eq_true_iff.mp checked
  have width := (EUThreeSAT.syntaxCheck_iff _).mp wellFormed
  rintro ⟨a,model⟩
  have image := source_entailment (covers_exact.mp included) model
  exact (AffineEmptyThreeEncoding.Padding.padded_satisfiable _).mp
    ((Encoding.encode_exact g (fun r hr => (width r hr).1)).mp ⟨a,image⟩)

theorem rejects_sound {g : Padding.Gadget} {raw : CNF Nat} (hit : rejects g raw = true) : ¬ raw.Satisfiable := by
  obtain ⟨reject,checked⟩ := Bool.and_eq_true_iff.mp hit
  exact fun model => ChainMatching.reject_sound reject (certifies_entails checked model)

theorem run_exact {g : Padding.Gadget} {raw : CNF Nat} {b : Bool} (hit : run g raw = some b) :
    b = true ↔ raw.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i checked
    obtain rfl := (Option.some.inj hit).symm
    simp [rejects_sound checked]
  · exact ThreePin.run_exact hit

theorem run_retains {g : Padding.Gadget} {raw : CNF Nat} {b : Bool}
    (hit : ThreePin.run raw = some b) : run g raw = some b := by
  cases check : rejects g raw with
  | false => simp [run,check,hit]
  | true =>
    have bad : b = false := Bool.eq_false_of_not_eq_true (fun yes =>
      rejects_sound check ((ThreePin.run_exact hit).mp yes))
    simp [run,check,bad]

theorem candidate_exact {g : Padding.Gadget} {raw source : CNF Nat}
    (shape : AffineEmptyThreeEncoding.Padding.Shape source)
    (forward : ContainsRows raw (Encoding.encode g (AffineEmptyThreeEncoding.Padding.padded source)))
    (back : ContainsRows (Encoding.encode g (AffineEmptyThreeEncoding.Padding.padded source)) raw) :
    candidate raw = source := by
  have middleShape := AffineEmptyThreeEncoding.Padding.padded_shape shape
  rw [candidate,readMiddle_exact (fun r hr => (middleShape r hr).1) forward back,readPadding_exact shape]

theorem exact_image_satisfiable {g : Padding.Gadget} {raw source : CNF Nat}
    (shape : AffineEmptyThreeEncoding.Padding.Shape source)
    (forward : ContainsRows raw (Encoding.encode g (AffineEmptyThreeEncoding.Padding.padded source)))
    (back : ContainsRows (Encoding.encode g (AffineEmptyThreeEncoding.Padding.padded source)) raw) :
    raw.Satisfiable ↔ (candidate raw).Satisfiable := by
  rw [candidate_exact shape forward back]
  have mid := AffineEmptyThreeEncoding.Padding.padded_shape shape
  constructor
  · exact certifies_entails (Bool.and_eq_true_iff.mpr
      ⟨(EUThreeSAT.syntaxCheck_iff _).mpr mid,covers_exact.mpr forward⟩)
  · intro model
    have image := (Encoding.encode_exact g (fun r hr => (mid r hr).1)).mpr
      ((AffineEmptyThreeEncoding.Padding.padded_satisfiable _).mpr model)
    obtain ⟨a,fit⟩ := image
    exact ⟨a,source_entailment back fit⟩

theorem contains_self (f : CNF Nat) : ContainsRows f f :=
  fun r hr => ⟨r,hr,(sameLits_exact ..).mpr ⟨fun _ => id,fun _ => id⟩⟩

theorem rejects_image {g : Padding.Gadget} {raw source : CNF Nat}
    (shape : AffineEmptyThreeEncoding.Padding.Shape source)
    (forward : ContainsRows raw (Encoding.encode g (AffineEmptyThreeEncoding.Padding.padded source)))
    (back : ContainsRows (Encoding.encode g (AffineEmptyThreeEncoding.Padding.padded source)) raw)
    (hit : ChainMatching.reject source = true) : rejects g raw = true := by
  change (ChainMatching.reject (candidate raw) && certifies g raw (candidate raw)) = true
  rw [candidate_exact shape forward back]
  exact Bool.and_eq_true_iff.mpr ⟨hit,Bool.and_eq_true_iff.mpr
    ⟨(EUThreeSAT.syntaxCheck_iff _).mpr (AffineEmptyThreeEncoding.Padding.padded_shape shape),
      covers_exact.mpr forward⟩⟩

#print axioms readMiddle_exact
#print axioms certifies_entails
#print axioms run_exact
#print axioms run_retains
#print axioms exact_image_satisfiable
#print axioms rejects_image

end CanonicalResidual.LocalBinary.PaddingMatching
