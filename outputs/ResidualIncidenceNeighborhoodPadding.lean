import ResidualIncidenceNeighborhoodTable

/-! Enlarge the #718 blocks while retaining their shared connector names. -/
namespace CanonicalResidual.TwoTerminal.IncidencePadding

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel relabel_linear)

abbrev Tag := ThreeBoundaryPadding.Tag
abbrev Legal := ThreeBoundaryPadding.Legal
abbrev tags := ThreeBoundaryPadding.tags
abbrev Row := Clause Nat

def evenName (x : Nat) : Nat := 2*x
def source (v : Nat) : Nat := evenName (ThreeBoundaryPadding.source v)
def serial (t : Tag) : Nat := 3*t.1+t.2

def place (t : Tag) (k : Nat) : Nat :=
  if k < 9 then evenName (ThreeBoundaryPadding.place t k) else
    if k < 21 then 2*(64*serial t+k)+1 else 2*(64*k+63)+1

def gadget (t : Tag) : CNF Nat := IncidenceCell.table.relabel (place t)
def pad (cap : Nat) (f : CNF Nat) : CNF Nat := f.relabel source ++ (tags cap f).flatMap gadget
def scope (t : Tag) : Finset Nat := (Finset.range 21).image (place t)

theorem even_inj : Function.Injective evenName := by
  intro x y h
  unfold evenName at h
  omega

theorem source_inj : Function.Injective source :=
  even_inj.comp ThreeBoundaryPadding.source_inj

theorem old_place {t : Tag} {k : Nat} (h : k < 9) : place t k = evenName (ThreeBoundaryPadding.place t k) := by
  simp [place,h]

theorem new_place {t : Tag} {k : Nat} (new : 9 ≤ k) (small : k < 21) :
    place t k = 2*(64*serial t+k)+1 := by simp [place,Nat.not_lt.mpr new,small]

private theorem serial_inj {s t : Tag} (ls : Legal s) (lt : Legal t) (same : serial s = serial t) : s = t := by
  have a : s.2 < 3 := ls
  have b : t.2 < 3 := lt
  unfold serial at same
  exact Prod.ext (by omega) (by omega)

private theorem same_new {s t : Tag} {i j : Nat} (hi : 9 ≤ i) (hj : 9 ≤ j) (bi : i < 21) (bj : j < 21)
    (eq : place s i = place t j) : serial s = serial t ∧ i = j := by
  rw [new_place hi bi,new_place hj bj] at eq
  exact ⟨by omega,by omega⟩

theorem place_inj {t : Tag} (legal : Legal t) : Function.Injective (place t) := by
  intro x y hit
  by_cases hx : x < 9 <;> by_cases hy : y < 9
  · rw [old_place hx,old_place hy] at hit
    exact ThreeBoundaryPadding.place_inj legal (even_inj hit)
  · by_cases hy21 : y < 21 <;> simp [place,hx,hy,hy21,evenName] at hit <;> omega
  · by_cases hx21 : x < 21 <;> simp [place,hx,hy,hx21,evenName] at hit <;> omega
  · by_cases hx21 : x < 21 <;> by_cases hy21 : y < 21
    · exact (same_new (by omega) (by omega) hx21 hy21 hit).2
    · have modular := congrArg (fun z : Nat => (z/2)%64) hit
      simp [place,hx,hy,hx21,hy21] at modular
      omega
    · have modular := congrArg (fun z : Nat => (z/2)%64) hit
      simp [place,hx,hy,hx21,hy21] at modular
      omega
    · simp [place,hx,hy,hx21,hy21] at hit
      omega

theorem own {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f) : gadget t ⊆ pad cap f :=
  fun _ hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,used,hr⟩)

theorem tag_legal {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f) : Legal t :=
  ThreeBoundaryPadding.tag_legal used

theorem row_scope {t : Tag} {r : Row} (used : r ∈ gadget t) : support r ⊆ scope t := by
  intro v seen
  obtain ⟨old,body,rfl⟩ := List.mem_map.mp used
  rw [support_relabel] at seen
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp seen
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hk
  exact Finset.mem_image.mpr ⟨l.1,Finset.mem_range.mpr (IncidenceCell.range body hl),rfl⟩

theorem scope_old {t : Tag} {v : Nat} (seen : v ∈ ThreeBoundaryPadding.scope t) : evenName v ∈ scope t := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp seen
  have small := Finset.mem_range.mp hk
  exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),old_place small⟩

theorem same_old {s t : Tag} (ls : Legal s) (lt : Legal t) (ne : s ≠ t) {i j : Nat}
    (hi : i < 21) (hj : j < 21) (same : place s i = place t j) : i < 9 ∧ j < 9 := by
  by_cases a : i < 9 <;> by_cases b : j < 9
  · exact ⟨a,b⟩
  · rw [old_place a,new_place (by omega) hj] at same
    unfold evenName at same
    omega
  · rw [new_place (by omega) hi,old_place b] at same
    unfold evenName at same
    omega
  · exact (ne (serial_inj ls lt (same_new (by omega) (by omega) hi hj same).1)).elim

theorem private_owner {s t : Tag} (ls : Legal s) (lt : Legal t) {k : Nat} (small : k < 21)
    (priv : ¬ ThreeBoundaryPadding.exposed k) (used : place t k ∈ scope s) : s = t := by
  by_contra ne
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp used
  obtain ⟨before,after⟩ := same_old ls lt ne (Finset.mem_range.mp hj) small eq
  rw [old_place before,old_place after] at eq
  have oldHit : ThreeBoundaryPadding.place t k ∈ ThreeBoundaryPadding.scope s :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr before,even_inj eq⟩
  exact ne (ThreeBoundaryPadding.private_owner ls lt after priv oldHit)

theorem scope_overlap {s t : Tag} (ls : Legal s) (lt : Legal t) (ne : s ≠ t) :
    (scope s ∩ scope t).card ≤ 1 := by
  have sub : scope s ∩ scope t ⊆ (ThreeBoundaryPadding.scope s ∩ ThreeBoundaryPadding.scope t).image evenName := by
    intro x hx
    obtain ⟨left,right⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp left
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp right
    obtain ⟨a,b⟩ := same_old ls lt ne (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (ei.trans ej.symm)
    rw [old_place a] at ei
    rw [old_place b] at ej
    exact Finset.mem_image.mpr ⟨_,Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr a,rfl⟩,
        Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr b,even_inj (ej.trans ei.symm)⟩⟩,ei⟩
  have bound := Finset.card_image_le (f := evenName) (s := ThreeBoundaryPadding.scope s ∩ ThreeBoundaryPadding.scope t)
  exact ((Finset.card_le_card sub).trans bound).trans (ThreeBoundaryPadding.scope_overlap ls lt ne)

theorem source_in_scope {t : Tag} (legal : Legal t) {v : Nat} (used : source v ∈ scope t) :
    source v = evenName (ThreeBoundaryPadding.label t.1 3) := by
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp used
  have small := Finset.mem_range.mp hk
  by_cases old : k < 9
  · rw [old_place old] at eq
    have oldHit : ThreeBoundaryPadding.source v ∈ ThreeBoundaryPadding.scope t :=
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr old,even_inj eq⟩
    exact congrArg evenName (ThreeBoundaryPadding.source_in_scope legal oldHit)
  · rw [new_place (by omega) small] at eq
    unfold source evenName at eq
    omega

theorem private_not_source {t : Tag} (legal : Legal t) {k : Nat} (small : k < 21)
    (priv : ¬ ThreeBoundaryPadding.exposed k) (v : Nat) : place t k ≠ source v := by
  intro eq
  by_cases old : k < 9
  · rw [old_place old] at eq
    have same := even_inj eq
    have outside := ThreeBoundaryPadding.private_residue legal priv
    rw [same,ThreeBoundaryPadding.source_residue] at outside
    omega
  · rw [new_place (by omega) small] at eq
    unfold source evenName at eq
    omega

theorem body_overlap {t : Tag} {r : Row} {f : CNF Nat} (legal : Legal t) (used : r ∈ f.relabel source) :
    (support r ∩ scope t).card ≤ 1 := by
  have sub : support r ∩ scope t ⊆ {evenName (ThreeBoundaryPadding.label t.1 3)} := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    obtain ⟨r0,_,rfl⟩ := List.mem_map.mp used
    rw [support_relabel] at a
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp a
    exact Finset.mem_singleton.mpr (source_in_scope legal b)
  simpa using Finset.card_le_card sub

theorem gadget_linear {t : Tag} (legal : Legal t) : HornPair.LinearThree (gadget t) :=
  relabel_linear IncidenceCell.table_linear (place_inj legal)

theorem pad_linear (cap : Nat) {f : CNF Nat} (shape : HornPair.LinearThree f) :
    HornPair.LinearThree (pad cap f) := by
  have base := relabel_linear shape source_inj
  have across {r s : Row} {t : Tag} (ht : t ∈ tags cap f) (hr : r ∈ f.relabel source) (hs : s ∈ gadget t) :
      (support r ∩ support s).card ≤ 1 :=
    (Finset.card_le_card (Finset.inter_subset_inter_left (row_scope hs))).trans (body_overlap (tag_legal ht) hr)
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with left | right
    · exact base.1 r left
    · obtain ⟨t,ht,row⟩ := List.mem_flatMap.mp right
      exact (gadget_linear (tag_legal ht)).1 r row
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
        exact (gadget_linear (tag_legal ht)).2 r left s right different
      · exact (Finset.card_le_card (Finset.inter_subset_inter (row_scope left) (row_scope right))).trans
          (scope_overlap (tag_legal ht) (tag_legal hu) same)

def lift (a : Nat → Bool) (x : Nat) : Bool :=
  if x % 2 = 0 then
    if (x/2) % 64 = 3 then a ((x/2)/128) else ((((x/2) % 64 - 8) % 10) % 3 == 1)
  else (((x/2) % 64) % 3 == 1)

theorem lift_source (a : Nat → Bool) : lift a ∘ source = a := by
  funext v
  have half : source v / 2 = ThreeBoundaryPadding.source v := by simp [source,evenName]
  have par : source v % 2 = 0 := by simp [source,evenName]
  have recover : ThreeBoundaryPadding.source v / 128 = v := by
    simp [ThreeBoundaryPadding.source,ThreeBoundaryPadding.label]
    omega
  simp [lift,half,par,ThreeBoundaryPadding.source_residue,recover]

theorem gadget_lift {t : Tag} (legal : Legal t) (a : Nat → Bool) : (gadget t).eval (lift a) = true := by
  rw [gadget,CNF.eval_relabel]
  let model (k : Nat) := if k = 0 then lift a (place t 0) else
    if k = 2 then lift a (place t 2) else if k = 8 then lift a (place t 8) else k % 3 == 1
  have good : IncidenceCell.table.eval model = true := IncidenceCell.extends_ports _ _ _
  apply (CNF.eval_congr (τ := model) ?_).trans good
  intro k seen
  obtain ⟨r,hr,b,atK⟩ := CNF.mem_vars.mp seen
  have small := IncidenceCell.range hr atK
  by_cases root : ThreeBoundaryPadding.exposed k
  · rcases root with rfl | rfl | rfl <;> simp [model]
  have away : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 8 := by simpa [ThreeBoundaryPadding.exposed] using root
  by_cases old : k < 9
  · have j : t.2 < 3 := legal
    have natural : (ThreeBoundaryPadding.place t k) % 64 = 10*t.2+k+8 := by
      rw [ThreeBoundaryPadding.private_place old root]
      omega
    have residue : ((ThreeBoundaryPadding.place t k % 64 - 8) % 10) = k := by rw [natural]; omega
    have out : ThreeBoundaryPadding.place t k % 64 ≠ 3 := by omega
    simp [model,old_place old,evenName,lift,away.1,away.2.1,away.2.2,out,residue]
  · have parity : place t k % 2 ≠ 0 := by rw [new_place (by omega) small]; omega
    have half : place t k / 2 % 64 = k := by rw [new_place (by omega) small]; omega
    simp [model,lift,parity,half,away.1,away.2.1,away.2.2]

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
    obtain ⟨t,ht,inside⟩ := List.mem_flatMap.mp hr
    exact (CNF.eval_eq_true_iff ..).mp (gadget_lift (tag_legal ht) a) r inside

theorem pad_sat (cap : Nat) (f : CNF Nat) : (pad cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ source,(pad_pointwise cap f _).mp ⟨b,rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,model⟩ := (pad_pointwise cap f a).mpr model
    exact ⟨b,model⟩

end CanonicalResidual.TwoTerminal.IncidencePadding
