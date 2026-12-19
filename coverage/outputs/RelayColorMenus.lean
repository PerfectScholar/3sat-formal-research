
import ActualRelayForest

namespace CanonicalResidual.Coverage.HallForest

open Cslib.Logic.PL Finset
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit

def Mixed (f : CNF Nat) (v : Nat) : Prop := ∀ sign : Bool, (v,sign) ∈ f.flatten

private theorem no_loop (f : CNF Nat) (v : Vertex) : blocked (labeled f) v v = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have bad := blocked_exact.mp hit
  have edge : (v,v) ∈ (ConflictTransversal.encode f).2 := bad.elim id id
  obtain ⟨l,r,hl,hr,yes,no,_⟩ := edge_iff.mp edge
  have eq := Option.some.inj (hl.symm.trans hr)
  subst r
  rw [yes] at no
  contradiction

private theorem single_label {f : CNF Nat} {v : Vertex} {l : Literal Nat}
    (hl : actual f v = some l) (mixed : Mixed f l.1) :
    ∀ c : Color, HasColor (labeled f) v c ↔ c = Sum.inl l.1 := by
  have found : (v,l) ∈ sites f := site_iff.mpr hl
  have existsOpp : ∃ p ∈ sites f, p.2 = (l.1,!l.2) := by
    apply List.mem_map.mp
    rw [sites_values]
    exact mixed (!l.2)
  obtain ⟨p,hp,opp⟩ := existsOpp
  have yes : opposite (v,l) p = true := by
    simp [opposite,opp]
  have hue : color (sites f) (v,l) = Sum.inl l.1 := by
    simp [color,List.any_eq_true.mpr ⟨p,hp,yes⟩]
  intro c
  constructor
  · intro h
    obtain ⟨⟨x,m⟩,used,eq⟩ := List.mem_map.mp h
    have atX : x = v := congrArg Prod.fst eq
    subst x
    have hm : m = l := Option.some.inj ((site_iff.mp used).symm.trans hl)
    subst m
    exact (congrArg Prod.snd eq).symm.trans hue
  · intro eq
    exact List.mem_map.mpr ⟨(v,l),found,Prod.ext rfl (hue.trans eq.symm)⟩

private theorem offered_iff (f : CNF Nat) (i : At (labeled f)) (c : Color) :
    c ∈ HallProbe.colors (labeled f) i ↔ ∃ v ∈ (labeled f).1.1[i.val], HasColor (labeled f) v c := by
  unfold HallProbe.colors menu HasColor
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter,Bool.and_eq_true,
    List.contains_iff_mem,no_loop,Bool.not_false, and_true]
  constructor
  · rintro ⟨⟨v,d⟩,⟨label,inRow⟩,rfl⟩
    exact ⟨v,inRow,label⟩
  · rintro ⟨v,inRow,label⟩
    exact ⟨(v,c),⟨label,inRow⟩,rfl⟩

/-- For a row of mixed names the real #373 menu is exactly its set of names.
This theorem does not impose any condition on the names in other rows. -/
theorem color_row_mixed (f : CNF Nat) (i : At (labeled f)) (r : Clause Nat)
    (row : f[i.val]? = some r) (mixed : ∀ l ∈ r, Mixed f l.1) :
    HallProbe.colors (labeled f) i = r.toFinset.image (fun l => Sum.inl l.1) := by
  obtain ⟨b,eq⟩ := List.getElem?_eq_some_iff.mp row
  have blockAt : (labeled f).1.1[i.val] = block (r,i.val) := by
    simp only [labeled,ConflictTransversal.encode,blocks,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    rw [eq]
  ext c
  rw [offered_iff,blockAt]
  constructor
  · rintro ⟨⟨v,j⟩,inBlock,label⟩
    obtain ⟨idx,hj⟩ := block_iff.mp inBlock
    change v = i.val at idx
    subst v
    let l := r[j]
    have used : l ∈ r := List.getElem_mem hj
    have atJ : actual f (i.val,j) = some l := by
      simp [actual,row,List.getElem?_eq_getElem hj,l]
    have colorEq := (single_label atJ (mixed l used) c).mp label
    exact mem_image.mpr ⟨l,List.mem_toFinset.mpr used,colorEq.symm⟩
  · intro hit
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hit
    have used := List.mem_toFinset.mp hl
    obtain ⟨j,hj,eqj⟩ := List.mem_iff_getElem.mp used
    have atJ : actual f (i.val,j) = some l := by
      simp [actual,row,List.getElem?_eq_getElem hj,eqj]
    exact ⟨(i.val,j),block_iff.mpr ⟨rfl,hj⟩,(single_label atJ (mixed l used) _).mpr rfl⟩

end CanonicalResidual.Coverage.HallForest

#print axioms CanonicalResidual.Coverage.HallForest.color_row_mixed
