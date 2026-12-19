import ResidualFanoCatalogSeparator

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator.SharedRows

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Phase.EqualPair.Recovery (recover_encoded catalog_sorted)

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- Store rows supported entirely on shared names in a single common table. -/
def shared (cut : Finset Nat) (rows : Rows) : Rows :=
  rows.filter (fun r => r.all (fun v => decide (v ∈ cut)))

theorem mem_shared_index {cut : Finset Nat} {data : Rows} {e : Entry} :
    e ∈ index (shared cut data) ↔
      e ∈ index data ∧ ∀ x ∈ [e.1.1,e.1.2,e.2], x ∈ cut := by
  obtain ⟨⟨a,b⟩,c⟩ := e
  have support (r : List Nat) (tag : ((a,b),c) ∈ emit r) :
      ∀ x : Nat, x ∈ r ↔ x ∈ [a,b,c] := by
    have one : ((a,b),c) ∈ index [r] := List.mem_flatMap.mpr ⟨r,by simp,tag⟩
    obtain ⟨v,used,names⟩ := entry_names one
    have same := List.mem_singleton.mp used
    subst v
    intro x
    have membership := Finset.ext_iff.mp names x
    simpa using membership.symm
  constructor
  · intro found
    obtain ⟨r,row,tag⟩ := List.mem_flatMap.mp found
    obtain ⟨used,inside⟩ := List.mem_filter.mp row
    exact ⟨List.mem_flatMap.mpr ⟨r,used,tag⟩, fun x hx =>
      of_decide_eq_true (List.all_eq_true.mp inside x ((support r tag x).mpr hx))⟩
  · rintro ⟨found,inside⟩
    obtain ⟨r,used,tag⟩ := List.mem_flatMap.mp found
    exact List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨used,List.all_eq_true.mpr
      (fun x hx => decide_eq_true (inside x ((support r tag x).mp hx)))⟩,tag⟩

private theorem route {cut : Finset Nat} {blocks : List Rows} {home : Rows}
    {inner : List Nat} {pivot : Nat} (free : pivot ∉ cut)
    (separated : PrivateOff cut blocks) (inHome : home ∈ blocks) (pivotHome : pivot ∈ home.flatten)
    (joins : ∀ x ∈ inner, ∀ B ∈ blocks, x ∉ cut → x ∈ B.flatten → B = home)
    {A B : Rows} (inA : A ∈ blocks) (inB : B ∈ blocks)
    {a b c d port : Nat} (ai : a ∈ inner) (bi : b ∈ inner) (thePivot : pivot ∈ [a,b,c,d])
    (namesLeft : ∀ q ∈ [a,b,port], q ∈ A.flatten)
    (namesRight : ∀ q ∈ [c,d,port], q ∈ B.flatten)
    {e : Entry} (tag : e ∈ index A)
    (support : ∀ x, x ∈ [e.1.1,e.1.2,e.2] ↔ x ∈ [a,b,port]) :
    e ∈ index (shared cut blocks.flatten) ++ index home := by
  apply List.mem_append.mpr
  by_cases fa : a ∉ cut
  · exact Or.inr (joins a ai A inA fa (namesLeft _ (by simp)) ▸ tag)
  by_cases fb : b ∉ cut
  · exact Or.inr (joins b bi A inA fb (namesLeft _ (by simp)) ▸ tag)
  by_cases fp : port ∉ cut
  · have pA : pivot ≠ a := fun eq => fa (eq ▸ free)
    have pB : pivot ≠ b := fun eq => fb (eq ▸ free)
    have pivotRight : pivot ∈ [c,d,port] := by
      simpa [pA,pB] using List.mem_append_left [port]
        (show pivot ∈ [c,d] by simpa [pA,pB] using thePivot)
    have belong := separated free inB inHome (namesRight pivot pivotRight) pivotHome
    have same := separated fp inA inB (namesLeft _ (by simp)) (namesRight _ (by simp))
    exact Or.inr ((same.trans belong) ▸ tag)
  left
  refine mem_shared_index.mpr ⟨global_tag.mpr ⟨A,inA,tag⟩,?_⟩
  intro x hx
  have seen := (support x).mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · exact Classical.not_not.mp fa
  · exact Classical.not_not.mp fb
  · exact Classical.not_not.mp fp

theorem valid_with_shared_rows {cut : Finset Nat} {blocks : List Rows}
    (separated : PrivateOff cut blocks) {s : Site}
    (privateInterior : ∃ x ∈ Projection.inside s, x ∉ cut) :
    valid (index blocks.flatten,s) = true ↔
      ∃ B ∈ blocks, valid (index (shared cut blocks.flatten) ++ index B,s) = true := by
  constructor
  swap
  · rintro ⟨B,hB,correct⟩
    apply List.all_eq_true.mpr
    intro e part
    have has := List.contains_iff_mem.mp (List.all_eq_true.mp correct e part)
    apply List.contains_iff_mem.mpr
    rcases List.mem_append.mp has with common | localTag
    · exact (mem_shared_index.mp common).1
    · exact global_tag.mpr ⟨B,hB,localTag⟩
  intro correct
  obtain ⟨⟨a,b,c⟩,d,u,v,w⟩ := s
  let inner := [a,b,c,d]
  obtain ⟨pivot,chosen,free⟩ := privateInterior
  change pivot ∈ inner at chosen
  have owner (e : Entry) (part : e ∈ requirements ((a,b,c),d,u,v,w)) :
      ∃ B ∈ blocks,e ∈ index B :=
    global_tag.mp (List.contains_iff_mem.mp (List.all_eq_true.mp correct e part))
  obtain ⟨AB,hAB,tAB⟩ := owner ((a,b),u) (by simp [requirements])
  obtain ⟨CD,hCD,tCD⟩ := owner ((u,c),d) (by simp [requirements])
  obtain ⟨AC,hAC,tAC⟩ := owner ((a,c),v) (by simp [requirements])
  obtain ⟨BD,hBD,tBD⟩ := owner ((b,d),v) (by simp [requirements])
  obtain ⟨AD,hAD,tAD⟩ := owner ((a,d),w) (by simp [requirements])
  obtain ⟨BC,hBC,tBC⟩ := owner ((b,c),w) (by simp [requirements])
  have rotate (x : Nat) : x ∈ [u,c,d] ↔ x ∈ [c,d,u] := by
    simp only [List.mem_cons,List.not_mem_nil,or_comm,or_left_comm]
  have inAB : ∀ x ∈ [a,b,u],x ∈ AB.flatten := fun _ h => hits tAB h
  have inCD : ∀ x ∈ [c,d,u],x ∈ CD.flatten := fun _ h => hits tCD ((rotate _).mpr h)
  have inAC : ∀ x ∈ [a,c,v],x ∈ AC.flatten := fun _ h => hits tAC h
  have inBD : ∀ x ∈ [b,d,v],x ∈ BD.flatten := fun _ h => hits tBD h
  have inAD : ∀ x ∈ [a,d,w],x ∈ AD.flatten := fun _ h => hits tAD h
  have inBC : ∀ x ∈ [b,c,w],x ∈ BC.flatten := fun _ h => hits tBC h
  have together (x y : Nat) (hx : x ∈ inner) (hy : y ∈ inner) (neq : x ≠ y) :
      ∃ B ∈ blocks,x ∈ B.flatten ∧ y ∈ B.flatten := by
    simp only [inner,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (neq rfl).elim
    · exact ⟨AB,hAB,inAB _ (by simp),inAB _ (by simp)⟩
    · exact ⟨AC,hAC,inAC _ (by simp),inAC _ (by simp)⟩
    · exact ⟨AD,hAD,inAD _ (by simp),inAD _ (by simp)⟩
    · exact ⟨AB,hAB,inAB _ (by simp),inAB _ (by simp)⟩
    · exact (neq rfl).elim
    · exact ⟨BC,hBC,inBC _ (by simp),inBC _ (by simp)⟩
    · exact ⟨BD,hBD,inBD _ (by simp),inBD _ (by simp)⟩
    · exact ⟨AC,hAC,inAC _ (by simp),inAC _ (by simp)⟩
    · exact ⟨BC,hBC,inBC _ (by simp),inBC _ (by simp)⟩
    · exact (neq rfl).elim
    · exact ⟨CD,hCD,inCD _ (by simp),inCD _ (by simp)⟩
    · exact ⟨AD,hAD,inAD _ (by simp),inAD _ (by simp)⟩
    · exact ⟨BD,hBD,inBD _ (by simp),inBD _ (by simp)⟩
    · exact ⟨CD,hCD,inCD _ (by simp),inCD _ (by simp)⟩
    · exact (neq rfl).elim
  have center : ∃ H ∈ blocks,pivot ∈ H.flatten := by
    have h := chosen
    simp only [inner,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨AB,hAB,inAB _ (by simp)⟩
    · exact ⟨AB,hAB,inAB _ (by simp)⟩
    · exact ⟨CD,hCD,inCD _ (by simp)⟩
    · exact ⟨CD,hCD,inCD _ (by simp)⟩
  obtain ⟨home,inHome,pivotHome⟩ := center
  have joins (x : Nat) (hx : x ∈ inner) (B : Rows) (hB : B ∈ blocks)
      (nonshared : x ∉ cut) (inB : x ∈ B.flatten) : B = home := by
    by_cases equal : x = pivot
    · exact separated nonshared hB inHome inB (equal ▸ pivotHome)
    obtain ⟨C,hC,xC,pivotC⟩ := together x pivot hx chosen equal
    exact (separated nonshared hB hC inB xC).trans (separated free hC inHome pivotC pivotHome)
  refine ⟨home,inHome,List.all_eq_true.mpr ?_⟩
  intro e part
  apply List.contains_iff_mem.mpr
  have turnAB : pivot ∈ [a,b,c,d] := chosen
  have turnCD : pivot ∈ [c,d,a,b] := by simpa [inner,or_comm,or_left_comm] using chosen
  have turnAC : pivot ∈ [a,c,b,d] := by simpa [inner,or_comm,or_left_comm] using chosen
  have turnBD : pivot ∈ [b,d,a,c] := by simpa [inner,or_comm,or_left_comm] using chosen
  have turnAD : pivot ∈ [a,d,b,c] := by simpa [inner,or_comm,or_left_comm] using chosen
  have turnBC : pivot ∈ [b,c,a,d] := by simpa [inner,or_comm,or_left_comm] using chosen
  simp only [requirements,List.mem_cons,List.not_mem_nil,or_false] at part
  rcases part with rfl | rfl | rfl | rfl | rfl | rfl
  · exact route free separated inHome pivotHome joins hAB hCD (by simp [inner]) (by simp [inner])
      turnAB inAB inCD tAB (fun _ => Iff.rfl)
  · exact route free separated inHome pivotHome joins hCD hAB (by simp [inner]) (by simp [inner])
      turnCD inCD inAB tCD rotate
  · exact route free separated inHome pivotHome joins hAC hBD (by simp [inner]) (by simp [inner])
      turnAC inAC inBD tAC (fun _ => Iff.rfl)
  · exact route free separated inHome pivotHome joins hBD hAC (by simp [inner]) (by simp [inner])
      turnBD inBD inAC tBD (fun _ => Iff.rfl)
  · exact route free separated inHome pivotHome joins hAD hBC (by simp [inner]) (by simp [inner])
      turnAD inAD inBC tAD (fun _ => Iff.rfl)
  · exact route free separated inHome pivotHome joins hBC hAD (by simp [inner]) (by simp [inner])
      turnBC inBC inAD tBC (fun _ => Iff.rfl)

theorem raw_catalog_with_shared_rows {cut : Finset Nat} {blocks : List Rows}
    (separated : PrivateOff cut blocks) (wide : ∀ r ∈ blocks.flatten, r.length = 3)
    {base : CNF Nat} (binary : LocalBinary.Binary base) {s : Site}
    (privateInterior : ∃ x ∈ Projection.inside s, x ∉ cut) :
    s ∈ catalog (base ++ encodeRows blocks.flatten) ↔
      increasingSeed s.1 = true ∧ s.1.2.2 < s.2.1 ∧
        ∃ B ∈ blocks, valid (index (shared cut blocks.flatten) ++ index B,s) = true := by
  have recovery := recover_encoded base blocks.flatten binary wide
  have factor := valid_with_shared_rows separated privateInterior
  constructor
  · intro found
    obtain ⟨ab,bc,cd⟩ := catalog_sorted found
    have fits := catalog_checked found
    rw [recovery] at fits
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ab,decide_eq_true bc⟩,cd,factor.mp fits⟩
  · rintro ⟨ordered,cd,fits⟩
    apply catalog_complete ordered cd
    rw [recovery]
    exact factor.mpr fits

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator.SharedRows
