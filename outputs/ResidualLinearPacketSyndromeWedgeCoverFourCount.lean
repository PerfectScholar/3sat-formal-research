import ResidualLinearPacketSyndromeWedgeAffineSourceBoundary

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.CoverFour

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem notWedge_iff (w : Wedge) (a : Potential) :
    ¬ wedgeHolds w a ↔ edgeBit a (xy w) = false ∧ edgeBit a (xz w) = false := by
  change ¬ (edgeBit a (xy w) = true ∨ edgeBit a (xz w) = true) ↔ _
  simp only [not_or,Bool.eq_false_iff]

private abbrev Bits (D : Finset Nat) := (↥D → Bool)

private def scope (sys : XORSAT.System) (ws : List Wedge) : Finset Nat :=
  (sys.flatMap (fun e => e.vars) ++ ws.flatMap wedgeNames).toFinset

private def extend {D : Finset Nat} (a : Bits D) : Potential :=
  fun v => if h : v ∈ D then a ⟨v,h⟩ else false

private def restrict (D : Finset Nat) (a : Potential) : Bits D := fun v => a v

private theorem restrict_agrees {D : Finset Nat} (a : Potential) {v : Nat} (hv : v ∈ D) :
    extend (restrict D a) v = a v := by simp [extend,restrict,hv]

private def BaseWithin (D : Finset Nat) (sys : XORSAT.System) : Prop :=
  ∀ e ∈ sys, ∀ v ∈ e.vars, v ∈ D

private def WedgeWithin (D : Finset Nat) (w : Wedge) : Prop :=
  w.1 ∈ D ∧ w.2.1 ∈ D ∧ w.2.2 ∈ D

private theorem baseWithin (sys : XORSAT.System) (ws : List Wedge) : BaseWithin (scope sys ws) sys := by
  intro e he v hv
  exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,hv⟩))

private theorem wedgeWithin (sys : XORSAT.System) {ws : List Wedge} {w : Wedge} (hw : w ∈ ws) :
    WedgeWithin (scope sys ws) w := by
  have inside {v : Nat} (h : v ∈ wedgeNames w) : v ∈ scope sys ws :=
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,h⟩))
  exact ⟨inside (by simp [wedgeNames]),inside (by simp [wedgeNames]),inside (by simp [wedgeNames])⟩

private theorem restrict_holds {D : Finset Nat} {sys : XORSAT.System} (inside : BaseWithin D sys)
    (a : Potential) : sys.Holds (extend (restrict D a)) ↔ sys.Holds a := by
  have agree (e : Cslib.Logic.PL.AffineEquation Nat) (he : e ∈ sys) :
      e.Holds (extend (restrict D a)) ↔ e.Holds a := by
    unfold AffineEquation.Holds
    rw [List.map_congr_left (fun v hv => restrict_agrees a (inside e he v hv))]
  exact ⟨fun m e he => (agree e he).mp (m e he),fun m e he => (agree e he).mpr (m e he)⟩

private def pattern (w : Wedge) (a : Potential) : Bool × Bool := (edgeBit a (xy w),edgeBit a (xz w))

private theorem restrict_pattern {D : Finset Nat} {w : Wedge} (inside : WedgeWithin D w) (a : Potential) :
    pattern w (extend (restrict D a)) = pattern w a := by
  simp only [pattern,edgeBit,xy,xz,restrict_agrees a inside.1,restrict_agrees a inside.2.1,
    restrict_agrees a inside.2.2]

private theorem pattern_blend (w : Wedge) (a b c : Potential) :
    pattern w (blend a b c) =
      ((pattern w a).1 ^^ ((pattern w b).1 ^^ (pattern w c).1),
       (pattern w a).2 ^^ ((pattern w b).2 ^^ (pattern w c).2)) := by
  simp only [pattern,edge_blend]

private noncomputable def ambient (sys : XORSAT.System) (D : Finset Nat) : Finset (Bits D) := by
  classical
  exact Finset.univ.filter (fun a => sys.Holds (extend a))

private theorem mem_ambient {sys : XORSAT.System} {D : Finset Nat} {a : Bits D} :
    a ∈ ambient sys D ↔ sys.Holds (extend a) := by classical simp [ambient]

private noncomputable def fiber (sys : XORSAT.System) (D : Finset Nat) (w : Wedge) (bc : Bool × Bool) :
    Finset (Bits D) := by
  classical
  exact (ambient sys D).filter (fun a => pattern w (extend a) = bc)

private theorem mem_fiber {sys : XORSAT.System} {D : Finset Nat} {w : Wedge} {bc : Bool × Bool}
    {a : Bits D} : a ∈ fiber sys D w bc ↔ sys.Holds (extend a) ∧ pattern w (extend a) = bc := by
  classical
  simp [fiber,mem_ambient]

private theorem to_pattern (w : Wedge) (a : Potential) :
    pattern w a = (false,false) ↔ ¬ wedgeHolds w a := by
  rw [notWedge_iff]
  simp [pattern,Prod.mk.injEq]

private noncomputable def bad (sys : XORSAT.System) (D : Finset Nat) (w : Wedge) : Finset (Bits D) :=
  fiber sys D w (false,false)

private theorem mem_bad {sys : XORSAT.System} {D : Finset Nat} {w : Wedge} {a : Bits D} :
    a ∈ bad sys D w ↔ sys.Holds (extend a) ∧ ¬ wedgeHolds w (extend a) := by
  rw [bad,mem_fiber,to_pattern]

private def move {D : Finset Nat} (p q : Potential) (a : Bits D) : Bits D :=
  restrict D (blend (extend a) p q)

private theorem move_twice {D : Finset Nat} (p q : Potential) (a : Bits D) :
    move p q (move p q a) = a := by
  funext v
  simp only [move,restrict,blend,extend,dite_eq_left v.property]
  cases a v <;> cases p v <;> cases q v <;> rfl

private theorem fiber_eq {D : Finset Nat} {sys : XORSAT.System} {w : Wedge}
    (hd : BaseWithin D sys) (hw : WedgeWithin D w)
    (full : ∀ b c, trial sys w b c = true) (k : Bool × Bool) :
    (fiber sys D w k).card = (bad sys D w).card := by
  obtain ⟨p,px,py,hp⟩ := (trial_exact _ _ _ _).mp (full k.1 k.2)
  obtain ⟨q,qx,qy,hq⟩ := (trial_exact _ _ _ _).mp (full false false)
  have flip (a : Bits D) (ha : sys.Holds (extend a)) :
      sys.Holds (extend (move p q a)) := by
    exact (restrict_holds hd _).mpr (affine_blend ha hp hq)
  have rel (a : Bits D) :
      pattern w (extend (move p q a)) =
        ((pattern w (extend a)).1 ^^ k.1,(pattern w (extend a)).2 ^^ k.2) := by
    rw [move,restrict_pattern hw,pattern_blend]
    simp [pattern,px,py,qx,qy]
  apply Finset.card_nbij' (move p q) (move p q)
  · intro a h
    obtain ⟨base,hit⟩ := mem_fiber.mp h
    exact mem_fiber.mpr ⟨flip a base,by simp [rel,hit]⟩
  · intro a h
    obtain ⟨base,hit⟩ := mem_fiber.mp h
    exact mem_fiber.mpr ⟨flip a base,by simp [rel,hit]⟩
  · intro a _
    exact move_twice p q a
  · intro a _
    exact move_twice p q a

private theorem bad_quarter {D : Finset Nat} {sys : XORSAT.System} {w : Wedge}
    (hd : BaseWithin D sys) (hw : WedgeWithin D w)
    (full : ∀ b c, trial sys w b c = true) :
    (ambient sys D).card = 4 * (bad sys D w).card := by
  classical
  have count := Finset.card_eq_sum_card_fiberwise (s := ambient sys D)
    (t := (Finset.univ : Finset (Bool × Bool))) (f := fun a => pattern w (extend a)) (by simp)
  change (ambient sys D).card = ∑ k : Bool × Bool, (fiber sys D w k).card at count
  simp_rw [fiber_eq hd hw full] at count
  simpa [Fintype.card_prod] using count

private def cover {A : Type*} [DecidableEq A] : List (Finset A) → Finset A
  | [] => ∅
  | f :: fs => f ∪ cover fs

private theorem mem_cover {A : Type*} [DecidableEq A] {fs : List (Finset A)} {a : A} :
    a ∈ cover fs ↔ ∃ f ∈ fs, a ∈ f := by
  induction fs with
  | nil => simp [cover]
  | cons f fs ih => simp [cover,ih,List.mem_cons,or_and_right,exists_or]

private theorem disjoint_cover {A : Type*} [DecidableEq A] (f : Finset A) (fs : List (Finset A)) :
    Disjoint f (cover fs) ↔ ∀ g ∈ fs, Disjoint f g := by
  simp only [Finset.disjoint_left,mem_cover]
  constructor
  · intro sep g hg x hx hx'
    exact sep hx ⟨g,hg,hx'⟩
  · rintro all x hx ⟨g,hg,used⟩
    exact all g hg hx used

private theorem cover_card {A : Type*} [DecidableEq A] (fs : List (Finset A)) (n : Nat)
    (uniform : ∀ f ∈ fs, f.card = n) :
    (cover fs).card ≤ fs.length * n ∧
      ((cover fs).card = fs.length * n ↔ fs.Pairwise Disjoint) := by
  induction fs with
  | nil => simp [cover]
  | cons f fs ih =>
    have hf := uniform f List.mem_cons_self
    have ht := ih (fun g hg => uniform g (List.mem_cons_of_mem _ hg))
    have div := Finset.card_union_add_card_inter f (cover fs)
    rw [hf] at div
    simp only [cover,List.length_cons,Nat.succ_mul,List.pairwise_cons]
    refine ⟨by omega,⟨?_,?_⟩⟩
    · intro equal
      have both : (cover fs).card = fs.length * n ∧ (f ∩ cover fs).card = 0 := by omega
      exact ⟨(disjoint_cover f fs).mp (Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp both.2)),ht.2.mp both.1⟩
    · rintro ⟨all,tail⟩
      have sep := (disjoint_cover f fs).mpr all
      rw [Finset.card_union_of_disjoint sep,hf,ht.2.mpr tail,Nat.add_comm]

private noncomputable def family (sys : XORSAT.System) (ws : List Wedge) : List (Finset (Bits (scope sys ws))) :=
  ws.map (bad sys (scope sys ws))

private theorem uniform_card {sys : XORSAT.System} {ws : List Wedge}
    (full : ∀ w ∈ ws, ∀ b c, trial sys w b c = true) :
    ∀ f ∈ family sys ws, f.card = (ambient sys (scope sys ws)).card / 4 := by
  intro f hf
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
  have count := bad_quarter (baseWithin sys ws) (wedgeWithin sys hw) (full w hw)
  omega

private theorem cover_subset (sys : XORSAT.System) (ws : List Wedge) :
    cover (family sys ws) ⊆ ambient sys (scope sys ws) := by
  classical
  intro a h
  obtain ⟨f,hf,ha⟩ := mem_cover.mp h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hf
  exact mem_ambient.mpr (mem_bad.mp ha).1

def HasModel (sys : XORSAT.System) (ws : List Wedge) : Prop :=
  ∃ a : Potential, sys.Holds a ∧ ∀ w ∈ ws, wedgeHolds w a

private theorem exists_iff_card_lt (sys : XORSAT.System) (ws : List Wedge) :
    HasModel sys ws ↔ (cover (family sys ws)).card < (ambient sys (scope sys ws)).card := by
  classical
  have noBad {a : Bits (scope sys ws)} (base : sys.Holds (extend a)) :
      a ∉ cover (family sys ws) ↔ ∀ w ∈ ws, wedgeHolds w (extend a) := by
    constructor
    · intro clear w hw
      by_contra denied
      exact clear (mem_cover.mpr ⟨_,List.mem_map_of_mem hw,mem_bad.mpr ⟨base,denied⟩⟩)
    · rintro all h
      obtain ⟨f,hf,ha⟩ := mem_cover.mp h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
      exact (mem_bad.mp ha).2 (all w hw)
  constructor
  · rintro ⟨a,base,all⟩
    let t := restrict (scope sys ws) a
    have prior := (restrict_holds (baseWithin sys ws) a).mpr base
    have good : ∀ w ∈ ws, wedgeHolds w (extend t) := by
      intro w hw
      by_contra h
      have pat := (to_pattern w (extend t)).mpr h
      rw [restrict_pattern (wedgeWithin sys hw)] at pat
      exact (to_pattern w a).mp pat (all w hw)
    have off := (noBad prior).mpr good
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨cover_subset sys ws,?_⟩
    intro eq
    exact off (eq.symm ▸ mem_ambient.mpr prior)
  · intro count
    obtain ⟨t,base,off⟩ := Finset.exists_mem_notMem_of_card_lt_card count
    exact ⟨extend t,mem_ambient.mp base,(noBad (mem_ambient.mp base)).mp off⟩

theorem short_hasModel {sys : XORSAT.System} {ws : List Wedge}
    (base : ∃ a : Potential, sys.Holds a) (len : ws.length < 4)
    (full : ∀ w ∈ ws, ∀ b c, trial sys w b c = true) : HasModel sys ws := by
  classical
  cases ws with
  | nil =>
    obtain ⟨a,ha⟩ := base
    exact ⟨a,ha,by simp⟩
  | cons w ws =>
    let all := w :: ws
    let D := scope sys all
    change all.length < 4 at len
    have hcard := (cover_card (family sys all) ((ambient sys D).card / 4) (uniform_card full)).1
    have eqcard := bad_quarter (baseWithin sys all) (wedgeWithin sys (ws := all) List.mem_cons_self)
      (full w List.mem_cons_self)
    have pos : 0 < (ambient sys D).card := by
      obtain ⟨a,ha⟩ := base
      exact Finset.card_pos.mpr ⟨restrict D a,
        mem_ambient.mpr ((restrict_holds (baseWithin sys all) a).mpr ha)⟩
    have hlen : (family sys all).length = all.length := List.length_map _
    have small := Nat.mul_le_mul_right ((ambient sys D).card / 4) (show all.length ≤ 3 by omega)
    rw [hlen] at hcard
    apply (exists_iff_card_lt sys all).mpr
    change (cover (family sys all)).card < (ambient sys D).card
    change (ambient sys D).card = 4 * (bad sys D w).card at eqcard
    omega

def Separated (sys : XORSAT.System) (w v : Wedge) : Prop :=
  ¬ ∃ a : Potential, sys.Holds a ∧ ¬ wedgeHolds w a ∧ ¬ wedgeHolds v a

private theorem disjoint_bad {sys : XORSAT.System} {D : Finset Nat} {w v : Wedge}
    (base : BaseWithin D sys) (first : WedgeWithin D w) (second : WedgeWithin D v) :
    Disjoint (bad sys D w) (bad sys D v) ↔ Separated sys w v := by
  classical
  simp only [Finset.disjoint_left,Separated,mem_bad]
  constructor
  · rintro sep ⟨a,ha,hw,hv⟩
    have m := (restrict_holds base a).mpr ha
    have rw' : ¬ wedgeHolds w (extend (restrict D a)) :=
      (to_pattern _ _).mp ((restrict_pattern first a).trans ((to_pattern _ _).mpr hw))
    have rv : ¬ wedgeHolds v (extend (restrict D a)) :=
      (to_pattern _ _).mp ((restrict_pattern second a).trans ((to_pattern _ _).mpr hv))
    exact sep ⟨m,rw'⟩ ⟨m,rv⟩
  · exact fun sep a hw hv => sep ⟨extend a,hw.1,hw.2,hv.2⟩

theorem four_hasModel_iff {sys : XORSAT.System} {ws : List Wedge}
    (len : ws.length = 4) (full : ∀ w ∈ ws, ∀ b c, trial sys w b c = true) :
    HasModel sys ws ↔ ¬ ws.Pairwise (Separated sys) := by
  classical
  let D := scope sys ws
  have head : ∃ w ∈ ws, True := by
    cases ws with
    | nil => simp at len
    | cons x xs => exact ⟨x,List.mem_cons_self,trivial⟩
  obtain ⟨w,hw,_⟩ := head
  have amt := bad_quarter (baseWithin sys ws) (wedgeWithin sys hw) (full w hw)
  change (ambient sys D).card = 4 * (bad sys D w).card at amt
  have same : (family sys ws).length * ((ambient sys D).card / 4) = (ambient sys D).card := by
    have h : (family sys ws).length = ws.length := List.length_map _
    rw [h,len]
    omega
  have check := cover_card (family sys ws) ((ambient sys D).card / 4) (uniform_card full)
  rw [same] at check
  have relation : (family sys ws).Pairwise Disjoint ↔ ws.Pairwise (Separated sys) := by
    rw [family,List.pairwise_map]
    apply List.Pairwise.iff_of_mem
    intro x y hx hy
    exact disjoint_bad (baseWithin sys ws) (wedgeWithin sys hx) (wedgeWithin sys hy)
  rw [exists_iff_card_lt,← relation,← check.2]
  exact ⟨Nat.ne_of_lt,Nat.lt_of_le_of_ne check.1⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.CoverFour
