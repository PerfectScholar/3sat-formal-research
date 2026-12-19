import ResidualHornPairDepthOne

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL DistinctSupports
open ParityReach (Edge)

def Shares (f : CNF Nat) (u v : Nat) : Prop :=
  ∃ r ∈ f, u ∈ support r ∧ v ∈ support r

def Nearby (f : CNF Nat) (u v : Nat) : Prop :=
  Shares f u v ∨ ∃ w, Shares f u w ∧ Shares f v w

def sharesCheck (f : CNF Nat) (u v : Nat) : Bool :=
  f.any fun r => (r.any fun l => l.1 == u) && (r.any fun l => l.1 == v)

def nearbyCheck (f : CNF Nat) (u v : Nat) : Bool :=
  sharesCheck f u v || f.distinctVars.any fun w => sharesCheck f u w && sharesCheck f v w

theorem sharesCheck_iff {f : CNF Nat} {u v : Nat} :
    sharesCheck f u v = true ↔ Shares f u v := by
  simp only [sharesCheck,Shares,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,support_mem]

theorem nearbyCheck_iff {f : CNF Nat} {u v : Nat} :
    nearbyCheck f u v = true ↔ Nearby f u v := by
  simp only [nearbyCheck,Nearby,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,sharesCheck_iff]
  refine ⟨fun h => h.imp id (fun ⟨w,_,left,right⟩ => ⟨w,left,right⟩),?_⟩
  rintro (direct | ⟨w,left,right⟩)
  · exact Or.inl direct
  · obtain ⟨r,hr,hu,hw⟩ := left
    obtain ⟨l,hl,same⟩ := support_mem.mp hw
    exact Or.inr ⟨w,CNF.mem_distinctVars.mpr (same ▸ CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩),
      ⟨r,hr,hu,hw⟩,right⟩

private theorem two_pins_wide_of_no_share {f : CNF Nat} (shape : LinearThree f)
    {u v : Nat} (apart : ¬ Shares f u v) (a b : Bool) :
    ∀ q ∈ (f.restrict u a).restrict v b, 2 ≤ q.length := by
  intro q hq
  obtain ⟨r,hr,eq⟩ := restrictList_view (pins := [(u,a),(v,b)]) hq
  rw [pins_pair] at eq
  have small : (support r ∩ {u,v}).card ≤ 1 := by
    by_contra! large
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp large
    obtain ⟨xr,xuv⟩ := Finset.mem_inter.mp hx
    obtain ⟨yr,yuv⟩ := Finset.mem_inter.mp hy
    have casesX : x = u ∨ x = v := by simpa using xuv
    have casesY : y = u ∨ y = v := by simpa using yuv
    rcases casesX with rfl | rfl <;> rcases casesY with rfl | rfl
    · exact ne rfl
    · exact apart ⟨r,hr,xr,yr⟩
    · exact apart ⟨r,hr,yr,xr⟩
    · exact ne rfl
  have left := row_width r {u,v}
  rw [← eq] at left
  have full := (shape.1 r hr).2
  have parts := Finset.card_sdiff_add_card_inter (support r) ({u,v} : Finset Nat)
  omega

private theorem unit_fixed_of_wide {f : CNF Nat} (wide : ∀ r ∈ f, 2 ≤ r.length) :
    f.unitPropagate = f := by
  have none := CNF.findUnit?_eq_none_iff.mpr (fun r hr => by have := wide r hr; omega)
  have aux (n : Nat) : CNF.unitPropagateWithTrailAux n f = ([],f) := by
    cases n <;> simp [CNF.unitPropagateWithTrailAux,none]
  simp [CNF.unitPropagate,CNF.unitPropagateWithTrail,aux]

theorem scan_one_nearby {f : CNF Nat} (shape : LinearThree f) {u v : Nat}
    (a b : Bool) (hit : Probe.scan 1 ((f.restrict u a).restrict v b) = true) :
    Nearby f u v := by
  by_cases neighbors : Shares f u v
  · exact Or.inl neighbors
  · right
    let g := (f.restrict u a).restrict v b
    have frozen : g.unitPropagate = g := unit_fixed_of_wide
      (two_pins_wide_of_no_share shape neighbors a b)
    have nonemptyRows : Probe.emptyRow g = false := by
      have missed := scans_two_pins_false shape u v a b
      change Probe.emptyRow g.unitPropagate = false at missed
      simpa only [frozen] using missed
    have unique : UniqueLits g := ((linear_unique shape).restrict u a).restrict v b
    change Probe.scan 1 g = true at hit
    rw [← scanOne_eq unique] at hit
    simp only [scanOne,frozen,nonemptyRows,Bool.false_or] at hit
    obtain ⟨z,candidate,_⟩ := List.any_eq_true.mp hit
    have mixed : mixedBinary g z = true := (List.mem_filter.mp candidate).2
    obtain ⟨r,hr,q,hq,x,hx,y,hy,ne,xr,yq,zn,zp⟩ :=
      mixed_binary_sources shape [(u,a),(v,b)] z mixed
    rw [pins_pair] at hx hy
    have rZ : z ∈ support r := support_mem.mpr ⟨_,zn,rfl⟩
    have qZ : z ∈ support q := support_mem.mpr ⟨_,zp,rfl⟩
    have casesX : x = u ∨ x = v := by simpa using hx
    have casesY : y = u ∨ y = v := by simpa using hy
    rcases casesX with rfl | rfl <;> rcases casesY with rfl | rfl
    · exact (ne rfl).elim
    · exact ⟨z,⟨r,hr,xr,rZ⟩,⟨q,hq,yq,qZ⟩⟩
    · exact ⟨z,⟨q,hq,yq,qZ⟩,⟨r,hr,xr,rZ⟩⟩
    · exact (ne rfl).elim

theorem depth_one_pair_nearby {f : CNF Nat} (shape : LinearThree f) {e : Edge}
    (hit : detectsAt 1 f e = true) : Nearby f e.1 e.2.1 :=
  scan_one_nearby shape _ _ (Bool.and_eq_true_iff.mp hit).1

theorem nearby_filter_preserves_evidence {f : CNF Nat} (shape : LinearThree f) :
    (((pairs f.distinctVars).filter fun e => nearbyCheck f e.1 e.2.1).filter (detectsAt 1 f)) =
      evidenceAt 1 f := by
  unfold evidenceAt
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  cases result : detectsAt 1 f e
  · simp
  · simp [nearbyCheck_iff.mpr (depth_one_pair_nearby shape result)]

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.scan_one_nearby
#print axioms CanonicalResidual.HornPair.depth_one_pair_nearby
#print axioms CanonicalResidual.HornPair.nearby_filter_preserves_evidence
