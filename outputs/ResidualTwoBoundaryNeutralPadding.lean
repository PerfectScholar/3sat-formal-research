import ResidualTwoBoundaryNeutralTable
import ResidualFourLiteralCollapseTemplatePadding

/-! Two shared hubs and disjoint two-port blocks keep the primal graph connected after one deletion. -/
namespace CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding

open Cslib.Logic.PL
open CanonicalResidual.FourLiteralCollapse
open DistinctSupports (support support_mem)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel relabel_linear)

abbrev Tag := Option (Nat × Bool)
abbrev Row := Clause Nat

def source (v : Nat) : Nat := 16*v+1
def spare (v : Nat) : Nat := 16*v+2
def hub (b : Bool) : Nat := if b then 3 else 0

def isSpoke (v : Nat) : Prop := v % 16 = 1 ∨ v % 16 = 2

def Legal : Tag → Prop
  | none => True
  | some (s,_) => isSpoke s

def ends : Tag → Nat × Nat
  | none => (hub false,hub true)
  | some (s,b) => (s,hub b)

def serial : Tag → Nat
  | none => 0
  | some (s,b) => 2*s + if b then 2 else 1

def place (t : Tag) (v : Nat) : Nat :=
  if v = 0 then (ends t).1 else if v = 7 then (ends t).2 else
    if v < 9 then 16*serial t + v + 4 else 16*v + 15

def spokes (cap : Nat) (f : CNF Nat) : List Nat :=
  f.distinctVars.map source ++ (List.range (cap+2)).map spare

def tags (cap : Nat) (f : CNF Nat) : List Tag :=
  none :: (spokes cap f).flatMap fun s => [some (s,false),some (s,true)]

def gadget (t : Tag) : CNF Nat := BalancedTable.table.relabel (place t)

def pad (cap : Nat) (f : CNF Nat) : CNF Nat := f.relabel source ++ (tags cap f).flatMap gadget

def scope (t : Tag) : Finset Nat := (Finset.range 9).image (place t)

def ports (t : Tag) : Finset Nat := {(ends t).1,(ends t).2}

theorem source_inj : Function.Injective source := by intro a b h; unfold source at h; omega

theorem spare_inj : Function.Injective spare := by intro a b h; unfold spare at h; omega

private theorem serial_inj : Function.Injective serial := by
  rintro (_ | ⟨a,x⟩) (_ | ⟨b,y⟩) h
  · rfl
  · cases y <;> simp only [serial,ite_true,ite_false,Bool.false_eq_true] at h <;> omega
  · cases x <;> simp only [serial,ite_true,ite_false,Bool.false_eq_true] at h <;> omega
  · cases x <;> cases y <;> simp [serial] at h ⊢ <;> omega

theorem spoke_not_hub {v : Nat} (hs : isSpoke v) (b : Bool) : v ≠ hub b := by
  intro eq
  rw [eq] at hs
  cases b <;> simp [isSpoke,hub] at hs

theorem ends_ne {t : Tag} (legal : Legal t) : (ends t).1 ≠ (ends t).2 := by
  rcases t with _ | ⟨s,b⟩
  · decide
  · exact spoke_not_hub legal b

private theorem endpoints_residues {t : Tag} (legal : Legal t) :
    (ends t).1 % 16 ≤ 3 ∧ (ends t).2 % 16 ≤ 3 := by
  rcases t with _ | ⟨s,b⟩
  · decide
  · have one : isSpoke s := legal
    cases b <;> simp [ends,hub] <;> unfold isSpoke at one <;> omega

theorem private_residue {t : Tag} {k : Nat} (free0 : k ≠ 0) (free7 : k ≠ 7) : 4 ≤ place t k % 16 := by
  by_cases hk : k < 9
  · simp [place,free0,free7,hk]
    omega
  · simp [place,free0,free7,hk]

theorem place_inj {t : Tag} (legal : Legal t) : Function.Injective (place t) := by
  intro x y same
  have publicX (h : x = 0 ∨ x = 7) : x = y := by
    have residues := endpoints_residues legal
    by_cases atY : y = 0 ∨ y = 7
    · rcases h with rfl | rfl <;> rcases atY with rfl | rfl <;> simp [place,ends_ne legal,Ne.symm (ends_ne legal)] at same ⊢
    · have within : place t x % 16 ≤ 3 := by
        rcases h with rfl | rfl
        · simpa [place] using residues.1
        · simpa [place] using residues.2
      have outside := private_residue (t := t) (fun eq => atY (.inl eq)) (fun eq => atY (.inr eq))
      rw [same] at within
      omega
  by_cases tx : x = 0 ∨ x = 7
  · exact publicX tx
  by_cases ty : y = 0 ∨ y = 7
  · have residues := endpoints_residues legal
    have inside : place t y % 16 ≤ 3 := by
      rcases ty with rfl | rfl
      · simpa [place] using residues.1
      · simpa [place] using residues.2
    have outside := private_residue (t := t) (fun eq => tx (.inl eq)) (fun eq => tx (.inr eq))
    rw [same] at outside
    omega
  have x0 : x ≠ 0 := fun h => tx (.inl h)
  have x7 : x ≠ 7 := fun h => tx (.inr h)
  have y0 : y ≠ 0 := fun h => ty (.inl h)
  have y7 : y ≠ 7 := fun h => ty (.inr h)
  by_cases xSmall : x < 9 <;> by_cases ySmall : y < 9 <;> simp [place,x0,x7,y0,y7,xSmall,ySmall] at same <;> omega

theorem spokes_legal {cap : Nat} {f : CNF Nat} {s : Nat} (used : s ∈ spokes cap f) : isSpoke s := by
  rcases List.mem_append.mp used with core | fresh
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp core
    exact .inl (by unfold source; omega)
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp fresh
    exact .inr (by unfold spare; omega)

theorem tag_legal {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f) : Legal t := by
  rcases List.mem_cons.mp used with rfl | extra
  · trivial
  · obtain ⟨s,hs,row⟩ := List.mem_flatMap.mp extra
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl <;> exact spokes_legal hs

theorem spoke_tag {cap : Nat} {f : CNF Nat} {s : Nat} (hs : s ∈ spokes cap f) (b : Bool) :
    some (s,b) ∈ tags cap f :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s,hs,by cases b <;> simp⟩)

theorem tags_nodup (cap : Nat) (f : CNF Nat) : (tags cap f).Nodup := by
  have unique : (spokes cap f).Nodup := by
    apply List.Nodup.append
    · exact (CNF.nodup_distinctVars f).map source_inj
    · exact (List.nodup_range).map spare_inj
    · apply List.disjoint_left.mpr
      intro x h g
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨w,_,eq⟩ := List.mem_map.mp g
      unfold source spare at eq
      omega
  unfold tags
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_flatMap.mpr ⟨?_,?_⟩⟩
  · intro no
    obtain ⟨_,_,impossible⟩ := List.mem_flatMap.mp no
    simp at impossible
  · intro s _
    simp
  · exact unique.pairwise_of_forall_ne (by
      intro x _ y _ ne
      apply List.disjoint_left.mpr
      intro e h g
      simp at h g
      rcases h with rfl | rfl <;> simpa [ne,Ne.symm ne] using g)

theorem row_scope {t : Tag} {r : Row} (used : r ∈ gadget t) : support r ⊆ scope t := by
  intro v seen
  obtain ⟨old,body,rfl⟩ := List.mem_map.mp used
  rw [support_relabel] at seen
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp seen
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hk
  exact Finset.mem_image.mpr ⟨l.1,Finset.mem_range.mpr (BalancedTable.range body hl),rfl⟩

theorem scope_public_or_private {t : Tag} {x : Nat} (used : x ∈ scope t) :
    x ∈ ports t ∨ ∃ k < 9,k ≠ 0 ∧ k ≠ 7 ∧ x = 16*serial t + k + 4 := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp used
  have bound := Finset.mem_range.mp hk
  by_cases h0 : k = 0
  · exact .inl (by simp [ports,place,h0])
  by_cases h7 : k = 7
  · exact .inl (by simp [ports,place,h7])
  exact .inr ⟨k,bound,h0,h7,by simp [place,h0,h7,bound]⟩

theorem private_owner {s t : Tag} (legal : Legal s) {k : Nat} (small : k < 9)
    (free0 : k ≠ 0) (free7 : k ≠ 7) (used : place t k ∈ scope s) : s = t := by
  have outside := private_residue (t := t) free0 free7
  rcases scope_public_or_private used with atPort | ⟨j,hj,_,_,eq⟩
  · have residues := endpoints_residues legal
    simp only [ports,Finset.mem_insert,Finset.mem_singleton] at atPort
    rcases atPort with a | b
    · rw [a] at outside
      omega
    · rw [b] at outside
      omega
  · simp [place,free0,free7,small] at eq
    exact serial_inj (by omega)

theorem ports_subset (t : Tag) : ports t ⊆ scope t := by
  intro x hx
  simp only [ports,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_image.mpr ⟨0,by decide,by simp [place]⟩
  · exact Finset.mem_image.mpr ⟨7,by decide,by simp [place]⟩

private theorem ports_card {t : Tag} (legal : Legal t) : (ports t).card = 2 := by
  simp [ports,Finset.card_insert_of_notMem,ends_ne legal]

private theorem legal_ports_inj {s t : Tag} (hs : Legal s) (ht : Legal t) (same : ports s = ports t) : s = t := by
  rcases s with _ | ⟨u,b⟩ <;> rcases t with _ | ⟨v,c⟩
  · rfl
  · have hu := (show v ∈ ports (some (v,c)) by simp [ports,ends])
    rw [← same] at hu
    simp only [ports,ends,Finset.mem_insert,Finset.mem_singleton] at hu
    exact (hu.elim (spoke_not_hub ht false) (spoke_not_hub ht true)).elim
  · have hu := (show u ∈ ports (some (u,b)) by simp [ports,ends])
    rw [same] at hu
    simp only [ports,ends,Finset.mem_insert,Finset.mem_singleton] at hu
    exact (hu.elim (spoke_not_hub hs false) (spoke_not_hub hs true)).elim
  · have first := (show u ∈ ports (some (u,b)) by simp [ports,ends])
    have second := (show hub b ∈ ports (some (u,b)) by simp [ports,ends])
    rw [same] at first second
    simp only [ports,ends,Finset.mem_insert,Finset.mem_singleton] at first second
    have eq := first.resolve_right (spoke_not_hub hs c)
    have bits := second.resolve_left (Ne.symm (spoke_not_hub ht b))
    have sameBit : b = c := by cases b <;> cases c <;> simp [hub] at bits ⊢
    rw [eq,sameBit]

theorem scope_overlap {s t : Tag} (hs : Legal s) (ht : Legal t) (different : s ≠ t) :
    (scope s ∩ scope t).card ≤ 1 := by
  have only : scope s ∩ scope t ⊆ ports s ∩ ports t := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    have side {u v : Tag} (near : x ∈ scope u) (far : x ∈ scope v) (legal : Legal v) (apart : v ≠ u) :
        x ∈ ports u := by
      rcases scope_public_or_private near with atPort | ⟨k,hk,free0,free7,eq⟩
      · exact atPort
      · have locate : place u k = x := by simp [place,free0,free7,hk,eq]
        exact (apart (private_owner legal hk free0 free7 (locate.symm ▸ far))).elim
    exact Finset.mem_inter.mpr ⟨side a b ht (Ne.symm different),side b a hs different⟩
  apply (Finset.card_le_card only).trans
  by_contra! both
  have cardS := ports_card hs
  have cardT := ports_card ht
  have sameS : ports s ∩ ports t = ports s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have sameT : ports s ∩ ports t = ports t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact different (legal_ports_inj hs ht (sameS.symm.trans sameT))

theorem source_in_scope {w : Nat} {t : Tag} (legal : Legal t) (used : source w ∈ scope t) :
    source w = (ends t).1 := by
  rcases scope_public_or_private used with atPort | ⟨k,hk,_,_,eq⟩
  · simp only [ports,Finset.mem_insert,Finset.mem_singleton] at atPort
    refine atPort.resolve_right ?_
    rcases t with _ | ⟨s,b⟩
    · exact spoke_not_hub (.inl (by unfold source; omega)) true
    · exact spoke_not_hub (.inl (by unfold source; omega)) b
  · unfold source at eq
    omega

theorem pad_linear (cap : Nat) {f : CNF Nat} (shape : HornPair.LinearThree f) : HornPair.LinearThree (pad cap f) := by
  have base := relabel_linear shape source_inj
  have each {t : Tag} (ht : t ∈ tags cap f) : HornPair.LinearThree (gadget t) :=
    relabel_linear BalancedTable.table_linear (place_inj (tag_legal ht))
  have across {r s : Row} {t : Tag} (ht : t ∈ tags cap f) (hr : r ∈ f.relabel source) (hs : s ∈ gadget t) :
      (support r ∩ support s).card ≤ 1 := by
    have sub : support r ∩ support s ⊆ {(ends t).1} := by
      intro x hx
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
      obtain ⟨r0,_,rfl⟩ := List.mem_map.mp hr
      rw [support_relabel] at a
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp a
      exact Finset.mem_singleton.mpr (source_in_scope (tag_legal ht) (row_scope hs b))
    simpa using Finset.card_le_card sub
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with left | right
    · exact base.1 r left
    · obtain ⟨t,ht,row⟩ := List.mem_flatMap.mp right
      exact (each ht).1 r row
  · intro r hr s hs different
    rcases List.mem_append.mp hr with a | a <;> rcases List.mem_append.mp hs with b | b
    · exact base.2 r a s b different
    · obtain ⟨t,ht,row⟩ := List.mem_flatMap.mp b
      exact across ht a row
    · obtain ⟨t,ht,row⟩ := List.mem_flatMap.mp a
      rw [Finset.inter_comm]
      exact across ht b row
    · obtain ⟨t,ht,left⟩ := List.mem_flatMap.mp a
      obtain ⟨u,hu,right⟩ := List.mem_flatMap.mp b
      by_cases same : t = u
      · subst u
        exact (each ht).2 r left s right different
      · have sub : support r ∩ support s ⊆ scope t ∩ scope u := fun _ h => Finset.mem_inter.mpr
          ⟨row_scope left (Finset.mem_inter.mp h).1,row_scope right (Finset.mem_inter.mp h).2⟩
        exact (Finset.card_le_card sub).trans (scope_overlap (tag_legal ht) (tag_legal hu) same)

def lift (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 16 = 1 then a (v / 16) else (v % 16 == 8) || (v % 16 == 12)

theorem lift_source (a : Nat → Bool) : lift a ∘ source = a := by
  funext v
  have m : source v % 16 = 1 := by unfold source; omega
  have d : source v / 16 = v := by unfold source; omega
  simp [lift,m,d]

theorem gadget_lift (t : Tag) (a : Nat → Bool) : (gadget t).eval (lift a) = true := by
  rw [gadget,CNF.eval_relabel]
  let model (k : Nat) := if k = 0 then lift a (ends t).1 else if k = 7 then lift a (ends t).2 else
    (k == 4) || (k == 8)
  have good : BalancedTable.table.eval model = true := TwoBoundaryNeutral.pair_extends _ _
  have agree (k : Nat) (used : k ∈ BalancedTable.table.vars) : (lift a ∘ place t) k = model k := by
    obtain ⟨r,hr,b,atK⟩ := CNF.mem_vars.mp used
    have small := BalancedTable.range hr atK
    by_cases zero : k = 0
    · simp [model,place,zero]
    by_cases seven : k = 7
    · simp [model,place,seven]
    have residue : place t k % 16 = k + 4 := by simp [place,zero,seven,small]; omega
    have out : k+4 ≠ 1 := by omega
    simp [model,lift,residue,out,zero,seven]
  exact (CNF.eval_congr agree).trans good

theorem pad_pointwise (cap : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ source = a ∧ (pad cap f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,same,good⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same] at good
    exact good.1
  · intro good
    refine ⟨lift a,lift_source a,?_⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,lift_source]
    refine ⟨good,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨t,_,inside⟩ := List.mem_flatMap.mp hr
    exact (CNF.eval_eq_true_iff ..).mp (gadget_lift t a) r inside

theorem pad_sat (cap : Nat) (f : CNF Nat) : (pad cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ source,(pad_pointwise cap f _).mp ⟨b,rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,model⟩ := (pad_pointwise cap f a).mpr model
    exact ⟨b,model⟩

end CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding
