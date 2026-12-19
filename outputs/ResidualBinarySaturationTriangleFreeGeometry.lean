import ResidualBinarySaturationTriangleFreePaths
import ResidualProbeLinearSeedTriangleBarrier
import ResidualLinearTwoPinCofactor

/-! The supports of a linear triangle-free cofactor split its binary rows
into isolated rows and pairs. Every surviving ternary row reads each
such group at most once. -/
namespace CanonicalResidual.LocalBinary.TriangleFreeBarrier

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem)
open HornPair (LinearThree)
open LinearTwoPinMinimum (withoutNames without_support support_length_of_residual)
open CanonicalResidual.Probe.SupportClosure.LinearSeeds.TriangleBarrier (union_thin)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree (NoTriangle)

set_option maxHeartbeats 1400000

def pinnedNames (ps : Clause Nat) : Finset Nat := (ps.map Prod.fst).toFinset

def Misses (r ps : Clause Nat) : Prop := ∀ l ∈ ps,l ∉ r

private theorem filter_one {r : Clause Nat} {p : Lit} (absent : p ∉ r) :
    r.filter (fun l => decide (l ≠ (p.1,!p.2))) = r.filter (fun l => decide (l.1 ≠ p.1)) := by
  apply List.filter_congr
  intro l hl
  by_cases same : l.1 = p.1
  · have diff : l.2 ≠ p.2 := fun eq => absent ((Prod.ext same eq) ▸ hl)
    have off : l = (p.1,!p.2) := Prod.ext same (Bool.eq_not_of_ne diff)
    simp [off]
  · have different : l ≠ (p.1,!p.2) := by
      intro eq
      exact same (show l.1 = (p.1,!p.2).1 from congrArg Prod.fst eq)
    simp [same,different]

private theorem trim_cons {r : Clause Nat} {p : Lit} {ps : Clause Nat} (absent : p ∉ r) :
    withoutNames (r.filter fun l => decide (l ≠ (p.1,!p.2))) (pinnedNames ps) =
      withoutNames r (pinnedNames (p::ps)) := by
  rw [filter_one absent]
  unfold withoutNames
  rw [List.filter_filter]
  apply List.filter_congr
  intro l hl
  by_cases same : l.1 = p.1 <;> simp [pinnedNames,same]

theorem restrict_source {f : CNF Nat} {ps : Clause Nat} (distinct : (ps.map Prod.fst).Nodup)
    {d : Clause Nat} :
    d ∈ f.restrictList ps ↔ ∃ r ∈ f, Misses r ps ∧ d = withoutNames r (pinnedNames ps) := by
  induction ps generalizing f d with
  | nil => simp [Misses,pinnedNames,withoutNames]
  | cons p ps ih =>
    have unique := List.nodup_cons.mp distinct
    rw [CNF.restrictList_cons,ih unique.2]
    constructor
    · rintro ⟨g,hg,miss,d_eq⟩
      obtain ⟨r,hr,notPinned,rfl⟩ := CNF.mem_restrict.mp hg
      have clean : p ∉ r := by simpa using notPinned
      refine ⟨r,hr,fun l hl hit => ?_,d_eq.trans (trim_cons clean)⟩
      rcases List.mem_cons.mp hl with rfl | later
      · exact clean hit
      · have name : l.1 ≠ p.1 := fun eq => unique.1 (eq ▸ List.mem_map_of_mem later)
        have keep : l ≠ (p.1,!p.2) := by
          intro eq
          exact name (show l.1 = (p.1,!p.2).1 from congrArg Prod.fst eq)
        exact miss l later (List.mem_filter.mpr ⟨hit,decide_eq_true keep⟩)
    · rintro ⟨r,hr,miss,d_eq⟩
      have clean := miss _ List.mem_cons_self
      refine ⟨_,CNF.mem_restrict.mpr ⟨r,hr,by simpa using clean,rfl⟩,?_,d_eq.trans (trim_cons clean).symm⟩
      intro l hl old
      exact miss l (List.mem_cons_of_mem _ hl) (List.mem_filter.mp old).1

def Protected (f : CNF Nat) (ps : Clause Nat) : Prop :=
  (∃ x y : Nat, pinnedNames ps ⊆ {x,y} ∧ ∀ r ∈ f,(support r ∩ pinnedNames ps).card ≤ 1) ∨
  ∃ r ∈ f, pinnedNames ps = support r ∧ ∃ l ∈ ps,l ∈ r

private theorem source_thin {f : CNF Nat} (shape : LinearThree f) {ps : Clause Nat}
    (safe : Protected f ps) {r : Clause Nat} (hr : r ∈ f) (miss : Misses r ps) :
    (support r ∩ pinnedNames ps).card ≤ 1 := by
  rcases safe with ⟨_,_,_,small⟩ | ⟨d,hd,names,l,hl,hdL⟩
  · exact small r hr
  · rw [names]
    exact shape.2 r hr d hd (fun eq => miss l hl (eq.symm ▸ hdL))

def core (f : CNF Nat) (ps : Clause Nat) : CNF Nat := (LocalBinary.start (f.restrictList ps)).1

def wideRows (f : CNF Nat) (ps : Clause Nat) : CNF Nat := (LocalBinary.start (f.restrictList ps)).2

theorem core_mem {f : CNF Nat} {ps r : Clause Nat} :
    r ∈ core f ps ↔ r ∈ f.restrictList ps ∧ r.length ≤ 2 := by
  simp [core,LocalBinary.start,LocalBinary.isBinary]

theorem wide_mem {f : CNF Nat} {ps r : Clause Nat} :
    r ∈ wideRows f ps ↔ r ∈ f.restrictList ps ∧ 2 < r.length := by
  simp [wideRows,LocalBinary.start,LocalBinary.isBinary]

private theorem tail_wide {f : CNF Nat} (shape : LinearThree f) {ps : Clause Nat}
    (unique : (ps.map Prod.fst).Nodup) (safe : Protected f ps)
    {r : Clause Nat} (hr : r ∈ f.restrictList ps) : 2 ≤ r.length := by
  obtain ⟨src,hs,miss,eq⟩ := (restrict_source unique).mp hr
  have count := Finset.card_sdiff_add_card_inter (support src) (pinnedNames ps)
  rw [← without_support,← eq,support_length_of_residual shape hr,(shape.1 src hs).2] at count
  have small := source_thin shape safe hs miss
  omega

theorem core_binary {f : CNF Nat} (shape : LinearThree f) {ps : Clause Nat}
    (unique : (ps.map Prod.fst).Nodup) (safe : Protected f ps)
    {r : Clause Nat} (hr : r ∈ core f ps) : r.length = 2 ∧ (support r).card = 2 := by
  obtain ⟨old,upper⟩ := core_mem.mp hr
  have eq := Nat.le_antisymm upper (tail_wide shape unique safe old)
  exact ⟨eq,(support_length_of_residual shape old).trans eq⟩

theorem wide_size {f : CNF Nat} (shape : LinearThree f) {ps : Clause Nat}
    {r : Clause Nat} (hr : r ∈ wideRows f ps) : r.length = 3 ∧ (support r).card = 3 := by
  obtain ⟨old,larger⟩ := wide_mem.mp hr
  have eq := support_length_of_residual shape old
  have upper := LinearTwoPinMinimum.residual_at_most_three shape old
  omega

structure Source (f : CNF Nat) (ps : Clause Nat) (r : Clause Nat) where
  row : Clause Nat
  mem : row ∈ f
  misses : Misses row ps
  eq : r = withoutNames row (pinnedNames ps)

private noncomputable def source {f : CNF Nat} {ps : Clause Nat} (unique : (ps.map Prod.fst).Nodup)
    {r : Clause Nat} (hr : r ∈ f.restrictList ps) : Source f ps r :=
  let found := (restrict_source unique).mp hr
  ⟨Classical.choose found,(Classical.choose_spec found).1,(Classical.choose_spec found).2.1,
    (Classical.choose_spec found).2.2⟩

private theorem Source.visible {f : CNF Nat} {ps r : Clause Nat} (s : Source f ps r) :
    support r = support s.row \ pinnedNames ps := (congrArg support s.eq).trans (without_support s.row _)

private theorem Source.original {f : CNF Nat} {ps r : Clause Nat} (s : Source f ps r) {x : Nat}
    (here : x ∈ support r) : x ∈ support s.row ∧ x ∉ pinnedNames ps := by
  simpa only [s.visible,Finset.mem_sdiff] using here

private theorem Source.distinct {f : CNF Nat} {ps r s : Clause Nat}
    (a : Source f ps r) (b : Source f ps s) (diff : r ≠ s) : a.row ≠ b.row := by
  intro same
  exact diff (a.eq.trans (by rw [same,← b.eq]))

private theorem Source.guard {f : CNF Nat} (shape : LinearThree f) {ps r : Clause Nat}
    (s : Source f ps r) (width : (support r).card = 2) : ∃ x ∈ support s.row, x ∈ pinnedNames ps := by
  have count := Finset.card_sdiff_add_card_inter (support s.row) (pinnedNames ps)
  rw [← s.visible,width,(shape.1 s.row s.mem).2] at count
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (support s.row ∩ pinnedNames ps).card by omega)
  exact ⟨x,(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩

private theorem shared_guard_diff {f : CNF Nat} (shape : LinearThree f) {ps r s : Clause Nat}
    (a : Source f ps r) (b : Source f ps s) (different : r ≠ s) {x g h : Nat}
    (seen : x ∈ support r ∩ support s) (ga : g ∈ support a.row) (gb : g ∈ pinnedNames ps)
    (ha : h ∈ support b.row) : g ≠ h := by
  intro eq
  subst h
  obtain ⟨left,notPinned⟩ := a.original (Finset.mem_inter.mp seen).1
  have right := (b.original (Finset.mem_inter.mp seen).2).1
  have eq : x = g := Finset.card_le_one_iff.mp (shape.2 a.row a.mem b.row b.mem (a.distinct b different))
    (Finset.mem_inter.mpr ⟨left,right⟩) (Finset.mem_inter.mpr ⟨ga,ha⟩)
  exact notPinned (eq.symm ▸ gb)

private theorem against_shared_protected {f : CNF Nat}
    (shape : LinearThree f) (triangle : NoTriangle f) {ps d r s : Clause Nat}
    (hd : d ∈ f) (safe : pinnedNames ps = support d)
    (a : Source f ps r) (b : Source f ps s) (different : r ≠ s)
    {x g h : Nat} (seen : x ∈ support r ∩ support s)
    (ga : g ∈ support a.row) (gb : g ∈ pinnedNames ps)
    (ha : h ∈ support b.row) (hb : h ∈ pinnedNames ps) : False := by
  obtain ⟨left,no⟩ := a.original (Finset.mem_inter.mp seen).1
  obtain ⟨right,_⟩ := b.original (Finset.mem_inter.mp seen).2
  have notA : a.row ≠ d := fun eq => no (safe.symm ▸ (eq ▸ left))
  have notB : b.row ≠ d := fun eq => no (safe.symm ▸ (eq ▸ right))
  have apart := shared_guard_diff shape a b different seen ga gb ha
  have cycle := triangle a.row a.mem b.row b.mem d hd (a.distinct b different) notB notA.symm
    x (Finset.mem_inter.mpr ⟨left,right⟩) h (Finset.mem_inter.mpr ⟨ha,safe ▸ hb⟩)
    g (Finset.mem_inter.mpr ⟨safe ▸ gb,ga⟩)
  rcases cycle with same | same | same
  · exact no (same.symm ▸ hb)
  · exact apart same.symm
  · exact no (same ▸ gb)

private theorem neighbours_unique {f : CNF Nat}
    (shape : LinearThree f) (triangle : NoTriangle f) {ps : Clause Nat}
    (unique : (ps.map Prod.fst).Nodup) (safe : Protected f ps)
    {r s t : Clause Nat} (hr : r ∈ core f ps) (hs : s ∈ core f ps) (ht : t ∈ core f ps)
    (rs : r ≠ s) (rt : r ≠ t)
    (joinedS : (support r ∩ support s).Nonempty) (joinedT : (support r ∩ support t).Nonempty) :
    s = t := by
  classical
  let a := source unique (core_mem.mp hr).1
  let b := source unique (core_mem.mp hs).1
  let c := source unique (core_mem.mp ht).1
  obtain ⟨g,ga,gp⟩ := a.guard shape (core_binary shape unique safe hr).2
  obtain ⟨h,hb,hp⟩ := b.guard shape (core_binary shape unique safe hs).2
  obtain ⟨j,jc,jp⟩ := c.guard shape (core_binary shape unique safe ht).2
  obtain ⟨x,hx⟩ := joinedS
  obtain ⟨y,hy⟩ := joinedT
  have gh := shared_guard_diff shape a b rs hx ga gp hb
  have gj := shared_guard_diff shape a c rt hy ga gp jc
  rcases safe with ⟨u,v,keys,small⟩ | ⟨d,hd,keys,selected⟩
  · have eq : h = j := by
      have gin := keys gp
      have hin := keys hp
      have jin := keys jp
      simp only [Finset.mem_insert,Finset.mem_singleton] at gin hin jin
      rcases gin with rfl | rfl
      · exact (hin.resolve_left gh.symm).trans (jin.resolve_left gj.symm).symm
      · exact (hin.resolve_right gh.symm).trans (jin.resolve_right gj.symm).symm
    subst j
    by_contra different
    have left := a.original (Finset.mem_inter.mp hx).1
    have midL := b.original (Finset.mem_inter.mp hx).2
    have midR := c.original (Finset.mem_inter.mp hy).2
    have right := a.original (Finset.mem_inter.mp hy).1
    have apart : x ≠ y := by
      intro same
      subst y
      have sameName : x = h := Finset.card_le_one_iff.mp (shape.2 b.row b.mem c.row c.mem (b.distinct c different))
        (Finset.mem_inter.mpr ⟨midL.1,midR.1⟩) (Finset.mem_inter.mpr ⟨hb,jc⟩)
      exact left.2 (sameName.symm ▸ hp)
    have cycle := triangle a.row a.mem b.row b.mem c.row c.mem
      (a.distinct b rs) (b.distinct c different) (a.distinct c rt).symm
      x (Finset.mem_inter.mpr ⟨left.1,midL.1⟩)
      h (Finset.mem_inter.mpr ⟨hb,jc⟩)
      y (Finset.mem_inter.mpr ⟨midR.1,right.1⟩)
    rcases cycle with same | same | same
    · exact left.2 (same.symm ▸ hp)
    · exact right.2 (same ▸ hp)
    · exact apart same.symm
  · exact False.elim (against_shared_protected shape triangle hd keys a b rs hx ga gp hb hp)

theorem core_layout {f : CNF Nat} (shape : LinearThree f) (triangle : NoTriangle f)
    {ps : Clause Nat} (unique : (ps.map Prod.fst).Nodup) (safe : Protected f ps) : Layout (core f ps) := by
  refine ⟨fun r hr => core_binary shape unique safe hr,?_,?_⟩
  · intro r hr s hs diff
    exact LinearTwoPinMinimum.cofactor_linear shape ps r (List.mem_toFinset.mpr (core_mem.mp hr).1)
      s (List.mem_toFinset.mpr (core_mem.mp hs).1) diff
  · intro r hr s hs t ht rs rt first second
    exact neighbours_unique shape triangle unique safe hr hs ht rs rt first second

theorem wide_reads_once {f : CNF Nat} (shape : LinearThree f) (triangle : NoTriangle f)
    {ps : Clause Nat} (unique : (ps.map Prod.fst).Nodup)
    {r : Clause Nat} (hr : r ∈ wideRows f ps) : ReadsOnce (core f ps) (support r) := by
  let a := source unique (wide_mem.mp hr).1
  constructor
  · intro s hs
    let b := source unique (core_mem.mp hs).1
    have diff : s ≠ r := fun eq => Nat.not_lt_of_ge (core_mem.mp hs).2 (eq.symm ▸ (wide_mem.mp hr).2)
    have within : support s ∩ support r ⊆ support b.row ∩ support a.row := by
      rw [a.visible,b.visible]
      exact Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset
    exact (Finset.card_le_card within).trans (shape.2 b.row b.mem a.row a.mem (b.distinct a diff))
  · intro s hs t ht diff together
    let b := source unique (core_mem.mp hs).1
    let c := source unique (core_mem.mp ht).1
    have br : s ≠ r := fun eq => Nat.not_lt_of_ge (core_mem.mp hs).2 (eq.symm ▸ (wide_mem.mp hr).2)
    have cr : t ≠ r := fun eq => Nat.not_lt_of_ge (core_mem.mp ht).2 (eq.symm ▸ (wide_mem.mp hr).2)
    obtain ⟨v,hv⟩ := together
    have left := (b.original (Finset.mem_inter.mp hv).1).1
    have right := (c.original (Finset.mem_inter.mp hv).2).1
    have small := union_thin shape (triangle b.row b.mem) b.mem c.mem a.mem (b.distinct c diff)
      (c.distinct a cr) (b.distinct a br).symm left right
    have within : (support s ∪ support t) ∩ support r ⊆ (support b.row ∪ support c.row) ∩ support a.row := by
      rw [a.visible,b.visible,c.visible]
      exact Finset.inter_subset_inter
        (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset) Finset.sdiff_subset
    exact (Finset.card_le_card within).trans (by rwa [Finset.inter_comm])

#print axioms restrict_source
#print axioms core_layout
#print axioms wide_reads_once

end CanonicalResidual.LocalBinary.TriangleFreeBarrier
