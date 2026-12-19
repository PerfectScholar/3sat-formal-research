import ResidualProbeSharedSeedPairCoverCliqueRungs

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs

set_option maxHeartbeats 850000

def LaneSafe (allow : Bool) (ns : List Nat) (mask : Finset Nat) : Prop :=
  (∀ x ∈ ns, x ∈ mask → allow = true) ∧
    ∀ x ∈ ns, x ∈ mask → ∀ y ∈ ns, y ∈ mask → x = y

def RungSafe (rs : Edges) (mask : Finset Nat) : Prop :=
  ∀ e ∈ rs, e.1 ∉ mask ∨ e.2 ∉ mask

def Legal (a b : Bool) (rs : Edges) (mask : Finset Nat) : Prop :=
  mask ⊆ (labels rs).toFinset ∧ LaneSafe a (left rs) mask ∧ LaneSafe b (right rs) mask ∧
    RungSafe rs mask

private def tailMask (e : Nat × Nat) (s : Finset Nat) := (s.erase e.1).erase e.2

private theorem lane_congr {allow : Bool} {ns : List Nat} {s t : Finset Nat}
    (same : ∀ x ∈ ns, x ∈ s ↔ x ∈ t) : LaneSafe allow ns s ↔ LaneSafe allow ns t := by
  constructor <;> intro h
  · exact ⟨fun x hx hs => h.1 x hx ((same x hx).mpr hs),
      fun x hx hs y hy ht => h.2 x hx ((same x hx).mpr hs) y hy ((same y hy).mpr ht)⟩
  · exact ⟨fun x hx hs => h.1 x hx ((same x hx).mp hs),
      fun x hx hs y hy ht => h.2 x hx ((same x hx).mp hs) y hy ((same y hy).mp ht)⟩

private theorem lane_cons {a : Bool} {x : Nat} {ns : List Nat} {s : Finset Nat} (fresh : x ∉ ns) :
    LaneSafe a (x::ns) s ↔ (x ∈ s → a = true) ∧
      LaneSafe (if x ∈ s then false else a) ns s := by
  by_cases use : x ∈ s
  · rw [ite_eq_left use]
    constructor
    · intro h
      have absent (y : Nat) (hy : y ∈ ns) (used : y ∈ s) : False :=
        fresh (h.2 y (List.mem_cons_of_mem _ hy) used x List.mem_cons_self use ▸ hy)
      exact ⟨fun _ => h.1 x List.mem_cons_self use,
        ⟨fun y hy used => (absent y hy used).elim,fun y hy used _ _ _ => (absent y hy used).elim⟩⟩
    · rintro ⟨permission,h⟩
      have only (y : Nat) (hy : y ∈ x::ns) (used : y ∈ s) : y = x := by
        rcases List.mem_cons.mp hy with same | tail
        · exact same
        · exact (Bool.false_ne_true (h.1 y tail used)).elim
      exact ⟨fun _ _ _ => permission use,fun y hy ys z hz zs => (only y hy ys).trans (only z hz zs).symm⟩
  · rw [ite_eq_right use]
    constructor
    · intro h
      exact ⟨fun hx => (use hx).elim,
        ⟨fun y hy ys => h.1 y (List.mem_cons_of_mem _ hy) ys,
          fun y hy ys z hz zs => h.2 y (List.mem_cons_of_mem _ hy) ys z (List.mem_cons_of_mem _ hz) zs⟩⟩
    · rintro ⟨_,h⟩
      have lower (y : Nat) (hy : y ∈ x::ns) (used : y ∈ s) : y ∈ ns :=
        (List.mem_cons.mp hy).resolve_left (fun yx => use (yx ▸ used))
      exact ⟨fun y hy ys => h.1 y (lower y hy ys) ys,
        fun y hy ys z hz zs => h.2 y (lower y hy ys) ys z (lower z hz zs) zs⟩

private theorem legal_cons {a b : Bool} {e : Nat × Nat} {rs : Edges} {s : Finset Nat}
    (distinct : (labels (e::rs)).Nodup) :
    Legal a b (e::rs) s ↔
      (e.1 ∈ s → a = true) ∧ (e.2 ∈ s → b = true) ∧ (e.1 ∉ s ∨ e.2 ∉ s) ∧
        Legal (if e.1 ∈ s then false else a) (if e.2 ∈ s then false else b) rs (tailMask e s) := by
  obtain ⟨_,awayL,awayR,_⟩ := fresh_head distinct
  have same (x : Nat) (hx : x ∈ labels rs) : x ∈ s ↔ x ∈ tailMask e s := by
    have xL : x ≠ e.1 := fun eq => awayL (eq ▸ hx)
    have xR : x ≠ e.2 := fun eq => awayR (eq ▸ hx)
    simp [tailMask,xL,xR]
  have active : s ⊆ (labels (e::rs)).toFinset ↔ tailMask e s ⊆ (labels rs).toFinset := by
    constructor
    · intro sub x hx
      have survived : x ≠ e.2 ∧ x ≠ e.1 ∧ x ∈ s := by
        simpa only [tailMask,Finset.mem_erase] using hx
      have present := List.mem_toFinset.mp (sub survived.2.2)
      change x ∈ e.1::e.2::labels rs at present
      exact List.mem_toFinset.mpr ((List.mem_cons.mp
        ((List.mem_cons.mp present).resolve_left survived.2.1)).resolve_left survived.1)
    · intro sub x hx
      apply List.mem_toFinset.mpr
      change x ∈ e.1::e.2::labels rs
      by_cases hL : x = e.1
      · simp [hL]
      by_cases hR : x = e.2
      · simp [hR]
      have inside : x ∈ tailMask e s := by simp [tailMask,hL,hR,hx]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp (sub inside)))
  have sameL := lane_congr (allow := if e.1 ∈ s then false else a) (ns := left rs)
    (fun x hx => same x (labels_left hx))
  have sameR := lane_congr (allow := if e.2 ∈ s then false else b) (ns := right rs)
    (fun x hx => same x (labels_right hx))
  have matchStep : RungSafe (e::rs) s ↔ (e.1 ∉ s ∨ e.2 ∉ s) ∧ RungSafe rs (tailMask e s) := by
    have agree (f : Nat × Nat) (hf : f ∈ rs) : f.1 ∉ s ∨ f.2 ∉ s ↔
        f.1 ∉ tailMask e s ∨ f.2 ∉ tailMask e s := by
      have xf : f.1 ∈ labels rs := List.mem_flatMap.mpr ⟨f,hf,by simp⟩
      have yf : f.2 ∈ labels rs := List.mem_flatMap.mpr ⟨f,hf,by simp⟩
      rw [← same f.1 xf,← same f.2 yf]
    constructor
    · intro h
      exact ⟨h e List.mem_cons_self,fun f hf => (agree f hf).mp (h f (List.mem_cons_of_mem _ hf))⟩
    · rintro ⟨one,other⟩ f hf
      rcases List.mem_cons.mp hf with rfl | later
      · exact one
      · exact (agree f later).mpr (other f later)
  have leftFresh : e.1 ∉ left rs := fun h => awayL (labels_left h)
  have rightFresh : e.2 ∉ right rs := fun h => awayR (labels_right h)
  change (s ⊆ (labels (e::rs)).toFinset ∧ LaneSafe a (e.1::left rs) s ∧
    LaneSafe b (e.2::right rs) s ∧ RungSafe (e::rs) s) ↔ _
  rw [active,lane_cons leftFresh,lane_cons rightFresh,sameL,sameR,matchStep]
  simp only [Legal]
  tauto

private theorem menu_step {rs : Edges} {a b : Bool} {e : Nat × Nat} {s : Finset Nat} :
    s ∈ menus (e::rs) a b ↔ s ∈ menus rs a b ∨
      (a = true ∧ ∃ t ∈ menus rs false b, insert e.1 t = s) ∨
      (b = true ∧ ∃ t ∈ menus rs a false, insert e.2 t = s) := by
  cases a <;> cases b <;> simp [menus]

theorem menus_exact {rs : Edges} (simple : (labels rs).Nodup) {a b : Bool} {s : Finset Nat} :
    s ∈ menus rs a b ↔ Legal a b rs s := by
  induction rs generalizing a b s with
  | nil => simp [menus,Legal,labels,left,right,LaneSafe,RungSafe,Finset.subset_empty]
  | cons e rs ih =>
    obtain ⟨distinct,awayL,awayR,tailSimple⟩ := fresh_head simple
    have missL {t : Finset Nat} {i j : Bool} (h : t ∈ menus rs i j) : e.1 ∉ t :=
      fun used => awayL (List.mem_toFinset.mp (menus_subset h used))
    have missR {t : Finset Nat} {i j : Bool} (h : t ∈ menus rs i j) : e.2 ∉ t :=
      fun used => awayR (List.mem_toFinset.mp (menus_subset h used))
    rw [menu_step,legal_cons simple]
    constructor
    · rintro (old | ⟨aYes,t,ht,rfl⟩ | ⟨bYes,t,ht,rfl⟩)
      · have x := missL old
        have y := missR old
        simpa [x,y,tailMask,Finset.erase_eq_of_notMem x,Finset.erase_eq_of_notMem y] using
          (ih tailSimple).mp old
      · have x : e.1 ∈ insert e.1 t := Finset.mem_insert_self _ _
        have y : e.2 ∉ insert e.1 t := by simp [distinct.symm,missR ht]
        have same : tailMask e (insert e.1 t) = t := by
          ext v
          by_cases vL : v = e.1 <;> by_cases vR : v = e.2 <;>
            simp_all [tailMask,Finset.mem_insert,missL ht,missR ht]
        simp [x,y,aYes,same,(ih tailSimple).mp ht]
      · have x : e.1 ∉ insert e.2 t := by simp [distinct,missL ht]
        have y : e.2 ∈ insert e.2 t := Finset.mem_insert_self _ _
        have same : tailMask e (insert e.2 t) = t := by
          ext v
          by_cases vL : v = e.1 <;> by_cases vR : v = e.2 <;>
            simp_all [tailMask,Finset.mem_insert,missL ht,missR ht]
        simp [x,y,bYes,same,(ih tailSimple).mp ht]
    · rintro ⟨allowL,allowR,separate,legal⟩
      by_cases x : e.1 ∈ s <;> by_cases y : e.2 ∈ s
      · exact ((separate.resolve_left (fun h => h x)) y).elim
      · refine .inr (.inl ⟨allowL x,tailMask e s,(ih tailSimple).mpr ?_,?_⟩)
        · simpa [x,y] using legal
        · ext v
          by_cases vL : v = e.1 <;> by_cases vR : v = e.2 <;>
            simp_all [tailMask,Finset.mem_erase]
      · refine .inr (.inr ⟨allowR y,tailMask e s,(ih tailSimple).mpr ?_,?_⟩)
        · simpa [x,y] using legal
        · ext v
          by_cases vL : v = e.1 <;> by_cases vR : v = e.2 <;>
            simp_all [tailMask,Finset.mem_insert]
      · have same : tailMask e s = s := by
          simp [tailMask,Finset.erase_eq_of_notMem x,Finset.erase_eq_of_notMem y]
        exact .inl ((ih tailSimple).mpr (by simpa [x,y,same] using legal))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs
