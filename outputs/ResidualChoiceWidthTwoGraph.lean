import ResidualPhaseChoicePairDegreeTwo

/-! A graph that admits an elimination order of width two survives any legal first move. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.WidthGraph

abbrev Rel := Nat → Nat → Prop

noncomputable def near (v : Finset Nat) (e : Rel) (r : Nat) : Finset Nat := by
  classical
  exact v.filter (fun u => u ≠ r ∧ e r u)

theorem mem_near {v : Finset Nat} {e : Rel} {r u : Nat} :
    u ∈ near v e r ↔ u ∈ v ∧ u ≠ r ∧ e r u := by
  classical
  simp only [near,Finset.mem_filter]

def fill (e : Rel) (r : Nat) : Rel := fun x y => e x y ∨ (e x r ∧ e r y)

theorem fill_symm {e : Rel} (symm : Std.Symm e) (r : Nat) : Std.Symm (fill e r) := by
  constructor
  intro x y edge
  exact edge.elim (fun h => Or.inl (symm.symm _ _ h)) (fun h => Or.inr ⟨symm.symm _ _ h.2,symm.symm _ _ h.1⟩)

inductive WidthTwo : Finset Nat → Rel → Prop
  | empty (e : Rel) : WidthTwo ∅ e
  | step {v : Finset Nat} {e : Rel} (r : Nat) (present : r ∈ v) (degree : (near v e r).card ≤ 2)
    (next : WidthTwo (v.erase r) (fill e r)) : WidthTwo v e

theorem exists_low {v : Finset Nat} {e : Rel} (h : WidthTwo v e) (vLive : v.Nonempty) :
    ∃ r ∈ v,(near v e r).card ≤ 2 := by
  cases h with
  | empty => exact (Finset.not_nonempty_empty vLive).elim
  | step r present degree _ => exact ⟨r,present,degree⟩

theorem under_embedding {v w : Finset Nat} {e g : Rel} (known : WidthTwo w g) (f : Nat → Nat)
    (inj : Function.Injective f) (inside : ∀ x ∈ v, f x ∈ w)
    (edges : ∀ x ∈ v,∀ y ∈ v,x ≠ y → e x y → g (f x) (f y)) : WidthTwo v e := by
  classical
  induction known generalizing v e with
  | empty =>
    have no : v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => Finset.notMem_empty _ (inside x hx)
    rw [no]
    exact .empty _
  | @step w g r rIn degree known ih =>
    by_cases found : ∃ a ∈ v,f a = r
    · obtain ⟨a,ha,fa⟩ := found
      have small : (near v e a).card ≤ (near w g r).card := by
        calc
          _ = ((near v e a).image f).card := (Finset.card_image_of_injective _ inj).symm
          _ ≤ _ := Finset.card_le_card (by
            intro z hz
            obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
            obtain ⟨used,ne,h⟩ := mem_near.mp hx
            exact mem_near.mpr ⟨inside x used,fa ▸ fun eq => ne (inj eq),
              fa ▸ edges a ha x used (Ne.symm ne) h⟩)
      apply WidthTwo.step a ha (small.trans degree)
      apply ih
      · intro x hx
        obtain ⟨away,used⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨fun eq => away (inj (eq.trans fa.symm)),inside x used⟩
      · intro x hx y hy ne added
        have xIn := (Finset.mem_erase.mp hx).2
        have yIn := (Finset.mem_erase.mp hy).2
        rcases added with old | ⟨toA,fromA⟩
        · exact Or.inl (edges x xIn y yIn ne old)
        · exact Or.inr ⟨fa ▸ edges x xIn a ha (Finset.mem_erase.mp hx).1 toA,
            fa ▸ edges a ha y yIn (Finset.mem_erase.mp hy).1.symm fromA⟩
    · apply ih
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun eq => found ⟨x,hx,eq⟩,inside x hx⟩
      · exact fun x hx y hy ne link => Or.inl (edges x hx y hy ne link)

theorem under_subgraph {v w : Finset Nat} {e g : Rel} (known : WidthTwo w g)
    (inside : v ⊆ w) (edges : ∀ x ∈ v,∀ y ∈ v,x ≠ y → e x y → g x y) : WidthTwo v e :=
  under_embedding known id Function.injective_id (fun _ hx => inside hx) edges

def joinInto (e : Rel) (x y : Nat) : Rel := fun a b =>
  e a b ∨ (a = x ∧ e y b) ∨ (b = x ∧ e a y)

private def identify (x y r : Nat) : Nat := if r = y then x else r

private def exchange (x y r : Nat) : Nat := if r = x then y else if r = y then x else r

private theorem exchange_involutive {x y : Nat} (xy : x ≠ y) : Function.Involutive (exchange x y) := by
  intro r
  by_cases rx : r = x
  · subst r
    simp [exchange,xy.symm]
  · by_cases ry : r = y
    · subst r
      simp [exchange,xy.symm]
    · simp [exchange,rx,ry]

private theorem merge_after_last {v : Finset Nat} {e : Rel} {x y : Nat}
    (xy : e x y) (yx : e y x) (h : WidthTwo (v.erase y) (fill e y)) :
    WidthTwo (v.erase y) (joinInto e x y) := by
  apply under_subgraph h (fun _ a => a)
  intro a _ b _ _ link
  rcases link with old | ⟨rfl,more⟩ | ⟨rfl,more⟩
  · exact Or.inl old
  · exact Or.inr ⟨xy,more⟩
  · exact Or.inr ⟨more,yx⟩

private theorem merge_swap {v : Finset Nat} {e : Rel} {x y : Nat}
    (yIn : y ∈ v) (xy : x ≠ y)
    (known : WidthTwo (v.erase x) (joinInto e y x)) :
    WidthTwo (v.erase y) (joinInto e x y) := by
  apply under_embedding known (exchange x y) (exchange_involutive xy).injective
  · intro a ha
    obtain ⟨away,used⟩ := Finset.mem_erase.mp ha
    by_cases ax : a = x
    · exact Finset.mem_erase.mpr ⟨by simp [exchange,ax,xy.symm],by simpa [exchange,ax] using yIn⟩
    · simpa [exchange,ax,away] using Finset.mem_erase.mpr ⟨ax,used⟩
  · intro a ha b hb ab h
    have ay := (Finset.mem_erase.mp ha).1
    have by' := (Finset.mem_erase.mp hb).1
    by_cases ax : a = x
    · subst a
      simp [joinInto,exchange,ab.symm,by'] at h ⊢
      tauto
    · by_cases bx : b = x
      · subst b
        simp [joinInto,exchange,ax,ay] at h ⊢
        tauto
      · simpa [joinInto,exchange,ax,bx,ay,by'] using h

private theorem degree_join_le {v : Finset Nat} {e : Rel} {x y z : Nat}
    (yIn : y ∈ v) (zx : z ≠ x) (zy : z ≠ y) :
    (near (v.erase y) (joinInto e x y) z).card ≤ (near v e z).card := by
  classical
  apply le_trans (b := ((near v e z).image (identify x y)).card) ?_ Finset.card_image_le
  apply Finset.card_le_card
  intro a ha
  obtain ⟨alive,away,edge⟩ := mem_near.mp ha
  obtain ⟨neY,inside⟩ := Finset.mem_erase.mp alive
  rcases edge with old | ⟨bad,_⟩ | ⟨rfl,new⟩
  · exact Finset.mem_image.mpr ⟨a,mem_near.mpr ⟨inside,away,old⟩,by simp [identify,neY]⟩
  · exact (zx bad).elim
  · exact Finset.mem_image.mpr ⟨y,mem_near.mpr ⟨yIn,zy.symm,new⟩,by simp [identify]⟩

private theorem fill_join_sub {e : Rel} {x y z a b : Nat}
    (zx : z ≠ x) (ab : a ≠ b)
    (link : fill (joinInto e x y) z a b) : joinInto (fill e z) x y a b := by
  by_cases ax : a = x
  · subst a
    simp [fill,joinInto,zx,ab.symm] at link ⊢
    tauto
  · by_cases bx : b = x
    · subst b
      simp [fill,joinInto,zx,ax] at link ⊢
      tauto
    · simp [fill,joinInto,zx,ax,bx] at link ⊢
      exact link

theorem width_join {v : Finset Nat} {e : Rel} (known : WidthTwo v e) (symm : Std.Symm e)
    {x y : Nat} (xIn : x ∈ v) (yIn : y ∈ v) (distinct : x ≠ y) (edge : e x y) :
    WidthTwo (v.erase y) (joinInto e x y) := by
  induction known with
  | empty => exact (Finset.notMem_empty _ xIn).elim
  | @step v e z zIn cap known ih =>
    by_cases atY : z = y
    · subst z
      exact merge_after_last edge (symm.symm _ _ edge) known
    · by_cases atX : z = x
      · subst z
        exact merge_swap yIn distinct (merge_after_last (symm.symm _ _ edge) edge known)
      · apply WidthTwo.step z (Finset.mem_erase.mpr ⟨atY,zIn⟩) ((degree_join_le yIn atX atY).trans cap)
        have merged := ih (fill_symm symm z) (Finset.mem_erase.mpr ⟨Ne.symm atX,xIn⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm atY,yIn⟩) (Or.inl edge)
        apply under_subgraph merged
        · intro r hr
          obtain ⟨notZ,rest⟩ := Finset.mem_erase.mp hr
          obtain ⟨notY,used⟩ := Finset.mem_erase.mp rest
          exact Finset.mem_erase.mpr ⟨notY,Finset.mem_erase.mpr ⟨notZ,used⟩⟩
        · exact fun a _ b _ ab h => fill_join_sub atX ab h

theorem width_fill_of_low {v : Finset Nat} {e : Rel} (known : WidthTwo v e) (symm : Std.Symm e)
    {r : Nat} (rIn : r ∈ v) (cap : (near v e r).card ≤ 2) :
    WidthTwo (v.erase r) (fill e r) := by
  classical
  by_cases hasPair : ∃ a ∈ near v e r, ∃ b ∈ near v e r, a ≠ b
  · obtain ⟨a,ha,b,hb,ab⟩ := hasPair
    have allNear : near v e r ⊆ {a,b} := by
      have included : ({a,b} : Finset Nat) ⊆ near v e r := by
        intro w hw
        simp only [Finset.mem_insert,Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ha
        · exact hb
      have same := Finset.eq_of_subset_of_card_le included (by simpa [Finset.card_pair ab] using cap)
      exact same.ge
    have joined := width_join known symm (mem_near.mp ha).1 rIn (mem_near.mp ha).2.1
      (symm.symm _ _ (mem_near.mp ha).2.2)
    apply under_subgraph joined (fun _ hx => hx)
    intro x hx y hy ne access
    rcases access with old | ⟨fromX,toY⟩
    · exact Or.inl old
    · have xNear : x ∈ near v e r :=
        mem_near.mpr ⟨(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hx).1,symm.symm _ _ fromX⟩
      have yNear : y ∈ near v e r :=
        mem_near.mpr ⟨(Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1,toY⟩
      have xEither : x = a ∨ x = b := by simpa using allNear xNear
      have yEither : y = a ∨ y = b := by simpa using allNear yNear
      rcases xEither with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl,toY⟩)
      · exact Or.inr (Or.inr ⟨yEither.resolve_right (fun eq => ne eq.symm),fromX⟩)
  · apply under_subgraph known (Finset.erase_subset _ _)
    intro x hx y hy ne access
    rcases access with old | ⟨fromX,toY⟩
    · exact old
    · exact (hasPair ⟨x,mem_near.mpr ⟨(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hx).1,symm.symm _ _ fromX⟩,
        y,mem_near.mpr ⟨(Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1,toY⟩,ne⟩).elim

end CanonicalResidual.ProjectionWidth.ChoicePair.WidthGraph
