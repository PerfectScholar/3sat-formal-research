import ResidualColourDomain

/-! A deficient subset of a vertex's menu guarantees an extension over that vertex. -/
namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel

def submenus : List (List Nat) :=
  [[],[0],[1],[2],[0,1],[0,2],[1,2],[0,1,2]]

def neighbourhood (g : Graph) (v : Nat) : List Nat := (shadows g v).dedup

abbrev Frame := Table × List Nat

def offers (p : Frame) (cs : List Nat) : List Nat :=
  p.2.filter fun u => cs.any fun c => p.1.contains (u,c)

def deficient (p : Frame) (v : Nat) (cs : List Nat) : Bool :=
  (cs.all fun c => p.1.contains (v,c)) && decide ((offers p cs).length < cs.length)

def removable (q : State) (v : Nat) : Bool :=
  let ns := neighbourhood q.1 v
  !adjacent q.1 v v && submenus.any (deficient (q.2,ns) v)

theorem mem_neighbourhood {g : Graph} {u v : Nat} :
    u ∈ neighbourhood g v ↔ u ∈ g.1 ∧ adjacent g v u = true :=
  List.mem_dedup.trans mem_shadows

theorem mem_offers {p : Frame} {cs : List Nat} {u : Nat} :
    u ∈ offers p cs ↔ u ∈ p.2 ∧ ∃ c ∈ cs,(u,c) ∈ p.1 := by
  simp only [offers,List.mem_filter,List.any_eq_true,List.contains_iff_mem]

theorem deficient_exact {p : Frame} {cs : List Nat} {v : Nat} :
    deficient p v cs = true ↔ (∀ c ∈ cs,(v,c) ∈ p.1) ∧ (offers p cs).length < cs.length := by
  simp only [deficient,Bool.and_eq_true_iff,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq]

theorem removable_exact {q : State} {v : Nat} :
    removable q v = true ↔ adjacent q.1 v v = false ∧ ∃ cs ∈ submenus,
      (∀ c ∈ cs,(v,c) ∈ q.2) ∧ (offers (q.2,neighbourhood q.1 v) cs).length < cs.length := by
  simp only [removable,Bool.and_eq_true_iff,Bool.not_eq_true',List.any_eq_true,deficient_exact]

theorem submenu_nodup {cs : List Nat} (used : cs ∈ submenus) : cs.Nodup := by
  have all : submenus.all (fun s => decide s.Nodup) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all cs used)

theorem submenu_range {cs : List Nat} (used : cs ∈ submenus) {c : Nat} (here : c ∈ cs) : c < 3 := by
  have all : submenus.all (fun s => s.all fun n => decide (n < 3)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all cs used) c here)

theorem offers_nodup (q : State) (v : Nat) (cs : List Nat) :
    (offers (q.2,neighbourhood q.1 v) cs).Nodup :=
  (List.nodup_dedup _).filter _

theorem free_colour {q : State} {v : Nat} (erase : removable q v = true) {xs : List Nat}
    (scope : xs ⊆ q.1.1) (f : Nat → Fin 3) (menus : ∀ u ∈ xs,(u,(f u).val) ∈ q.2) :
    ∃ c : Fin 3,(v,c.val) ∈ q.2 ∧ ∀ u ∈ xs,adjacent q.1 v u = true → c ≠ f u := by
  obtain ⟨_,cs,listed,allowed,short⟩ := removable_exact.mp erase
  let available := offers (q.2,neighbourhood q.1 v) cs
  by_contra noColour
  have covers : cs.toFinset ⊆ available.toFinset.image (fun u => (f u).val) := by
    intro c used
    have here := List.mem_toFinset.mp used
    let paint : Fin 3 := ⟨c,submenu_range listed here⟩
    have blocker : ∃ u ∈ xs,adjacent q.1 v u = true ∧ paint = f u := by
      by_contra absent
      apply noColour
      refine ⟨paint,allowed c here,fun u hu near same => absent ⟨u,hu,near,same⟩⟩
    obtain ⟨u,hu,near,same⟩ := blocker
    apply Finset.mem_image.mpr
    refine ⟨u,List.mem_toFinset.mpr (mem_offers.mpr ?_), (congrArg Fin.val same).symm⟩
    exact ⟨mem_neighbourhood.mpr ⟨scope hu,near⟩, (f u).val,
      (congrArg Fin.val same) ▸ here,menus u hu⟩
  have enough := (Finset.card_le_card covers).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup (submenu_nodup listed),
    List.toFinset_card_of_nodup (offers_nodup q v cs)] at enough
  exact (Nat.not_lt_of_ge enough) short

theorem fits_on_subset {q : State} {xs ys : List Nat} {f : Nat → Fin 3}
    (sub : xs ⊆ ys) (fits : Fits (induce q.1 ys,q.2) f) :
    Fits (induce q.1 xs,q.2) f := by
  refine ⟨fun x hx y hy near => ?_,fun u hu => fits.2 u (sub hu)⟩
  have old := (induced_adjacent (g := q.1) hx hy).symm.trans near
  exact fits.1 x (sub hx) y (sub hy) ((induced_adjacent (g := q.1) (sub hx) (sub hy)).trans old)

theorem fits_induced_all (q : State) (f : Nat → Fin 3) :
    Fits (induce q.1 q.1.1,q.2) f ↔ Fits q f := by
  constructor
  · rintro ⟨proper,menu⟩
    exact ⟨fun x hx y hy near => proper x hx y hy ((induced_adjacent (g := q.1) hx hy).trans near),menu⟩
  · rintro ⟨proper,menu⟩
    exact ⟨fun x hx y hy near => proper x hx y hy ((induced_adjacent (g := q.1) hx hy).symm.trans near),menu⟩

theorem extend_one {q : State} {v : Nat} {xs : List Nat} {f : Nat → Fin 3}
    (erase : removable q v = true) (scope : xs ⊆ q.1.1) (outside : v ∉ xs)
    (fits : Fits (induce q.1 xs,q.2) f) :
    ∃ h,Fits (induce q.1 (v::xs),q.2) h ∧ ∀ u ∈ xs,h u = f u := by
  obtain ⟨c,allowC,clear⟩ := free_colour erase scope f fits.2
  have loop := (removable_exact.mp erase).1
  let h (u : Nat) := if u = v then c else f u
  have here : h v = c := by simp [h]
  have stays {u : Nat} (use : u ∈ xs) : h u = f u :=
    ite_eq_right (show u ≠ v from fun same => outside (same ▸ use))
  refine ⟨h,⟨?_,?_⟩,fun _ use => stays use⟩
  · intro x hx y hy edge
    have before : adjacent q.1 x y = true := (induced_adjacent (g := q.1) hx hy).symm.trans edge
    rcases List.mem_cons.mp hx with rfl | ix
    · rcases List.mem_cons.mp hy with rfl | iy
      · rw [loop] at before
        contradiction
      · simpa only [here,stays iy] using clear y iy before
    · rcases List.mem_cons.mp hy with rfl | iy
      · have back := (adjacent_symm q.1 _ x).trans before
        simpa only [here,stays ix] using (clear x ix back).symm
      · have old := (induced_adjacent (g := q.1) ix iy).trans before
        simpa only [stays ix,stays iy] using fits.1 x ix y iy old
  · intro u use
    rcases List.mem_cons.mp use with rfl | listed
    · simpa only [here] using allowC
    · simpa only [stays listed] using fits.2 u listed

theorem extend_many {q : State} {left kept : List Nat} {f : Nat → Fin 3}
    (distinct : left.Nodup) (scope : left ++ kept ⊆ q.1.1)
    (outside : ∀ v ∈ left,v ∉ kept) (loose : ∀ v ∈ left,removable q v = true)
    (fits : Fits (induce q.1 kept,q.2) f) :
    ∃ h,Fits (induce q.1 (left ++ kept),q.2) h ∧ ∀ u ∈ kept,h u = f u := by
  induction left with
  | nil => exact ⟨f,fits,fun _ _ => rfl⟩
  | cons v tail ih =>
    have tailScope : tail ++ kept ⊆ q.1.1 := fun _ h => scope (List.mem_cons_of_mem _ h)
    have split := List.nodup_cons.mp distinct
    obtain ⟨mid,fitMid,midAgrees⟩ := ih split.2 tailScope
      (fun x hx => outside x (List.mem_cons_of_mem _ hx))
      (fun x hx => loose x (List.mem_cons_of_mem _ hx))
    have vOut : v ∉ tail ++ kept := fun h =>
      (List.mem_append.mp h).elim split.1 (outside v (List.mem_cons_self ..))
    obtain ⟨out,fitOut,outAgrees⟩ := extend_one (loose v (List.mem_cons_self ..)) tailScope vOut fitMid
    exact ⟨out,fitOut,fun u hu => (outAgrees u (List.mem_append_right _ hu)).trans (midAgrees u hu)⟩

def keep (q : State) : List Nat := q.1.1.filter fun v => !removable q v

def Projection (q : State) (xs : List Nat) : Prop :=
  ∀ f : Nat → Fin 3, Fits (induce q.1 xs,q.2) f ↔
    ∃ h,Fits q h ∧ ∀ u ∈ xs,h u = f u

theorem keep_projection (q : State) : Projection q (keep q) := by
  intro f
  have safe : keep q ⊆ q.1.1 := List.filter_sublist.subset
  constructor
  · intro fit
    let drop := (q.1.1.filter (removable q)).dedup
    have origin (v : Nat) (live : v ∈ drop) : v ∈ q.1.1 ∧ removable q v = true :=
      List.mem_filter.mp (List.mem_dedup.mp live)
    have allIn : drop ++ keep q ⊆ q.1.1 := fun v h =>
      (List.mem_append.mp h).elim (fun hp => (origin v hp).1) (fun hp => safe hp)
    have noDouble (v : Nat) (left : v ∈ drop) : v ∉ keep q := by
      intro right
      have conflict := (List.mem_filter.mp right).2
      simp [(origin v left).2] at conflict
    obtain ⟨out,fitOut,agrees⟩ := extend_many (List.nodup_dedup _) allIn noDouble
      (fun v hv => (origin v hv).2) fit
    have sameNames : q.1.1 ⊆ drop ++ keep q := by
      intro v live
      cases h : removable q v
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨live,by simp [h]⟩)
      · exact List.mem_append_left _ (List.mem_dedup.mpr (List.mem_filter.mpr ⟨live,h⟩))
    exact ⟨out,(fits_induced_all q out).mp (fits_on_subset sameNames fitOut),agrees⟩
  · rintro ⟨h,old,agrees⟩
    have fits := fits_on_subset safe ((fits_induced_all q h).mpr old)
    refine ⟨fun x hx y hy link different => fits.1 x hx y hy link ?_,
      fun v hv => agrees v hv ▸ fits.2 v hv⟩
    rw [agrees x hx,agrees y hy]
    exact different

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel
