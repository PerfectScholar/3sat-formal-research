import ResidualFanoOverlapEqualPairRecoveryCatalog

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Phase.EqualPair.Recovery (recover_encoded catalog_sorted)

set_option maxHeartbeats 2100000
set_option maxRecDepth 6500

/-- Outside the shared names, a variable belongs to at most one block. -/
def PrivateOff (cut : Finset Nat) (blocks : List Rows) : Prop :=
  ∀ ⦃x : Nat⦄ ⦃A B : Rows⦄, x ∉ cut → A ∈ blocks → B ∈ blocks →
    x ∈ A.flatten → x ∈ B.flatten → A = B

private theorem outside_three {cut : Finset Nat} (small : cut.card ≤ 2)
    {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    x ∉ cut ∨ y ∉ cut ∨ z ∉ cut := by
  by_contra impossible
  push Not at impossible
  obtain ⟨hx,hy,hz⟩ := impossible
  have inside : ({x,y,z} : Finset Nat) ⊆ cut := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have count := Finset.card_le_card inside
  have three : ({x,y,z} : Finset Nat).card = 3 := by
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
    · simpa using yz
    · simp [xy,xz]
  omega

theorem hits {B : Rows} {e : Entry} (seen : e ∈ index B) {x : Nat}
    (name : x ∈ [e.1.1,e.1.2,e.2]) : x ∈ B.flatten := by
  obtain ⟨⟨a,b⟩,c⟩ := e
  obtain ⟨r,used,support⟩ := entry_names seen
  exact List.mem_flatten.mpr ⟨r,used,List.mem_toFinset.mp (support ▸ List.mem_toFinset.mpr name)⟩

private theorem tag_distinct {B : Rows} (simple : ∀ r ∈ B,r.Nodup)
    {a b c : Nat} (seen : ((a,b),c) ∈ index B) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨r,used,tag⟩ := List.mem_flatMap.mp seen
  have nodup := simple r used
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp [emit] at tag
  rcases tag with h | h | h | h | h | h <;>
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ <;>
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nodup <;>
    aesop

/-- The two opposite edges that use the same port must have the same owner. -/
private theorem same_opposite {cut : Finset Nat} {blocks : List Rows}
    (small : cut.card ≤ 2) (separated : PrivateOff cut blocks)
    {A B : Rows} (inA : A ∈ blocks) (inB : B ∈ blocks)
    {a b c d port : Nat} (ab : a ≠ b) (cd : c ≠ d)
    (ap : a ≠ port) (bp : b ≠ port) (cp : c ≠ port) (dp : d ≠ port)
    (left : ∀ x ∈ [a,b,port],x ∈ A.flatten)
    (right : ∀ x ∈ [c,d,port],x ∈ B.flatten)
    (cross : ∀ x ∈ [a,b], ∀ y ∈ [c,d],
      ∃ C ∈ blocks, x ∈ C.flatten ∧ y ∈ C.flatten) : A = B := by
  by_cases privatePort : port ∉ cut
  · exact separated privatePort inA inB (left port (by simp)) (right port (by simp))
  have freeLeft : ∃ x ∈ [a,b], x ∉ cut := by
    rcases outside_three small ab ap bp with ha | hb | hp
    · exact ⟨a,by simp,ha⟩
    · exact ⟨b,by simp,hb⟩
    · exact (privatePort hp).elim
  have freeRight : ∃ y ∈ [c,d], y ∉ cut := by
    rcases outside_three small cd cp dp with hc | hd | hp
    · exact ⟨c,by simp,hc⟩
    · exact ⟨d,by simp,hd⟩
    · exact (privatePort hp).elim
  obtain ⟨x,hx,fx⟩ := freeLeft
  obtain ⟨y,hy,fy⟩ := freeRight
  obtain ⟨C,hC,xC,yC⟩ := cross x hx y hy
  have xA := left x (by simpa using List.mem_append_left [port] hx)
  have yB := right y (by simpa using List.mem_append_left [port] hy)
  exact (separated fx inA hC xA xC).trans (separated fy hC inB yC yB)

theorem global_tag {blocks : List Rows} {e : Entry} :
    e ∈ index blocks.flatten ↔ ∃ B ∈ blocks,e ∈ index B := by
  simp only [List.flatten_eq_flatMap, index,List.flatMap_assoc,List.mem_flatMap]
  exact ⟨fun ⟨B,hB,r,hr,h⟩ => ⟨B,hB,r,hr,h⟩,fun ⟨B,hB,r,hr,h⟩ => ⟨B,hB,r,hr,h⟩⟩

theorem valid_localizes {cut : Finset Nat} {blocks : List Rows}
    (small : cut.card ≤ 2) (separated : PrivateOff cut blocks)
    (simple : ∀ B ∈ blocks, ∀ r ∈ B,r.Nodup)
    {s : Site} (ab : s.1.1 < s.1.2.1) (bc : s.1.2.1 < s.1.2.2) (cd : s.1.2.2 < s.2.1) :
    valid (index blocks.flatten,s) = true ↔ ∃ B ∈ blocks,valid (index B,s) = true := by
  constructor
  swap
  · rintro ⟨B,hB,localValid⟩
    apply List.all_eq_true.mpr
    intro e seen
    have h := List.contains_iff_mem.mp (List.all_eq_true.mp localValid e seen)
    exact List.contains_iff_mem.mpr (global_tag.mpr ⟨B,hB,h⟩)
  intro every
  obtain ⟨⟨a,b,c⟩,d,u,v,w⟩ := s
  change a < b at ab
  change b < c at bc
  change c < d at cd
  have owner (e : Entry) (part : e ∈ requirements ((a,b,c),d,u,v,w)) :
      ∃ B ∈ blocks,e ∈ index B :=
    global_tag.mp (List.contains_iff_mem.mp (List.all_eq_true.mp every e part))
  obtain ⟨AB,hAB,tAB⟩ := owner ((a,b),u) (by simp [requirements])
  obtain ⟨CD,hCD,tCD⟩ := owner ((u,c),d) (by simp [requirements])
  obtain ⟨AC,hAC,tAC⟩ := owner ((a,c),v) (by simp [requirements])
  obtain ⟨BD,hBD,tBD⟩ := owner ((b,d),v) (by simp [requirements])
  obtain ⟨AD,hAD,tAD⟩ := owner ((a,d),w) (by simp [requirements])
  obtain ⟨BC,hBC,tBC⟩ := owner ((b,c),w) (by simp [requirements])
  have inAB : ∀ x ∈ [a,b,u],x ∈ AB.flatten := fun _ h => hits tAB h
  have inCD : ∀ x ∈ [c,d,u],x ∈ CD.flatten := fun _ h =>
    hits tCD (by simpa [or_comm,or_left_comm] using h)
  have inAC : ∀ x ∈ [a,c,v],x ∈ AC.flatten := fun _ h => hits tAC h
  have inBD : ∀ x ∈ [b,d,v],x ∈ BD.flatten := fun _ h => hits tBD h
  have inAD : ∀ x ∈ [a,d,w],x ∈ AD.flatten := fun _ h => hits tAD h
  have inBC : ∀ x ∈ [b,c,w],x ∈ BC.flatten := fun _ h => hits tBC h
  obtain ⟨_,au,bu⟩ := tag_distinct (simple AB hAB) tAB
  obtain ⟨uc,ud,_⟩ := tag_distinct (simple CD hCD) tCD
  obtain ⟨_,av,cv⟩ := tag_distinct (simple AC hAC) tAC
  obtain ⟨_,bv,dv⟩ := tag_distinct (simple BD hBD) tBD
  obtain ⟨_,aw,dw⟩ := tag_distinct (simple AD hAD) tAD
  obtain ⟨_,bw,cw⟩ := tag_distinct (simple BC hBC) tBC
  have eqU : AB = CD := by
    refine same_opposite small separated hAB hCD (by omega) (by omega) au bu (Ne.symm uc)
      (Ne.symm ud) inAB inCD ?_
    intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨AC,hAC,inAC _ (by simp),inAC _ (by simp)⟩
    · exact ⟨AD,hAD,inAD _ (by simp),inAD _ (by simp)⟩
    · exact ⟨BC,hBC,inBC _ (by simp),inBC _ (by simp)⟩
    · exact ⟨BD,hBD,inBD _ (by simp),inBD _ (by simp)⟩
  have eqV : AC = BD := by
    refine same_opposite small separated hAC hBD (by omega) (by omega) av cv bv dv inAC inBD ?_
    intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨AB,hAB,inAB _ (by simp),inAB _ (by simp)⟩
    · exact ⟨AD,hAD,inAD _ (by simp),inAD _ (by simp)⟩
    · exact ⟨BC,hBC,inBC _ (by simp),inBC _ (by simp)⟩
    · exact ⟨CD,hCD,inCD _ (by simp),inCD _ (by simp)⟩
  have eqW : AD = BC := by
    refine same_opposite small separated hAD hBC (by omega) (by omega) aw dw bw cw inAD inBC ?_
    intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨AB,hAB,inAB _ (by simp),inAB _ (by simp)⟩
    · exact ⟨AC,hAC,inAC _ (by simp),inAC _ (by simp)⟩
    · exact ⟨BD,hBD,inBD _ (by simp),inBD _ (by simp)⟩
    · exact ⟨CD,hCD,inCD _ (by simp),inCD _ (by simp)⟩
  have pivot (x : Nat) (member : x ∈ [a,b,c]) :
      x ∈ AB.flatten ∧ x ∈ AC.flatten ∧ x ∈ AD.flatten := by
    rw [← eqU] at inCD
    rw [← eqV] at inBD
    rw [← eqW] at inBC
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨inAB _ (by simp),inAC _ (by simp),inAD _ (by simp)⟩
    · exact ⟨inAB _ (by simp),inBD _ (by simp),inBC _ (by simp)⟩
    · exact ⟨inCD _ (by simp),inAC _ (by simp),inBC _ (by simp)⟩
  have unite (x : Nat) (member : x ∈ [a,b,c]) (free : x ∉ cut) : AB = AC ∧ AB = AD := by
    obtain ⟨pA,pC,pD⟩ := pivot x member
    exact ⟨separated free hAB hAC pA pC,separated free hAB hAD pA pD⟩
  have same : AB = AC ∧ AB = AD := by
    rcases outside_three small (show a ≠ b by omega) (show a ≠ c by omega)
      (show b ≠ c by omega) with ha | hb | hc
    · exact unite a (by simp) ha
    · exact unite b (by simp) hb
    · exact unite c (by simp) hc
  refine ⟨AB,hAB,List.all_eq_true.mpr ?_⟩
  intro e part
  apply List.contains_iff_mem.mpr
  rw [← eqU] at tCD
  rw [← eqV,← same.1] at tBD
  rw [← same.1] at tAC
  rw [← eqW,← same.2] at tBC
  rw [← same.2] at tAD
  simp only [requirements,List.mem_cons,List.not_mem_nil,or_false] at part
  rcases part with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem raw_catalog_localizes {cut : Finset Nat} {blocks : List Rows}
    (small : cut.card ≤ 2) (separated : PrivateOff cut blocks)
    (shape : ∀ B ∈ blocks, ∀ r ∈ B,r.length = 3 ∧ r.Nodup)
    {base : CNF Nat} (binary : LocalBinary.Binary base) {s : Site} :
    s ∈ catalog (base ++ encodeRows blocks.flatten) ↔
      increasingSeed s.1 = true ∧ s.1.2.2 < s.2.1 ∧ ∃ B ∈ blocks, valid (index B,s) = true := by
  have recovery := recover_encoded base blocks.flatten binary (fun r hr => by
    obtain ⟨B,hB,used⟩ := List.mem_flatten.mp hr
    exact (shape B hB r used).1)
  have simple (B : Rows) (hB : B ∈ blocks) (r : List Nat) (used : r ∈ B) := (shape B hB r used).2
  constructor
  · intro seen
    obtain ⟨ab,bc,cd⟩ := catalog_sorted seen
    have fits := catalog_checked seen
    rw [recovery] at fits
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ab,decide_eq_true bc⟩,cd,
      (valid_localizes small separated simple ab bc cd).mp fits⟩
  · rintro ⟨ordered,cd,localValid⟩
    obtain ⟨ab,bc⟩ := Bool.and_eq_true_iff.mp ordered
    apply catalog_complete ordered cd
    rw [recovery]
    exact (valid_localizes small separated simple (of_decide_eq_true ab) (of_decide_eq_true bc) cd).mpr localValid

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator
