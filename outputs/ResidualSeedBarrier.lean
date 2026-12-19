import ResidualObligationReduction
import ResidualHubObstruction

/-! An unguarded anchor has a six-name repair. Opposite-sign links and
disjoint guard pairs force any repair to recruit one name per source tile. -/
namespace CanonicalResidual.Obligation

open Cslib.Logic.PL Finset GridBarrier

def anchorPlan : Row := {(0,true),(2,false),(3,false),(4,true),(7,false),(8,true)}

theorem anchorPlan_size : anchorPlan.card = 6 := by decide

theorem anchorPlan_consistent : ¬ Tautological anchorPlan := by decide

private theorem anchorPlan_local : ∀ r ∈ balancedRows, ∃ l ∈ r, l ∈ anchorPlan := by decide

private theorem anchorPlan_bound : ∀ v ∈ names anchorPlan, v < 9 := by decide

theorem anchorPlan_active (f : Key) : names anchorPlan ⊆ vars (Separator.anchored f) := by
  intro v hv
  rw [Separator.anchored_vars]
  exact Separator.range_in_base f (Finset.mem_range.mpr ((anchorPlan_bound v hv).trans (by decide)))

theorem anchorPlan_safe (f : Key) : Safe (Separator.anchored f) anchorPlan := by
  intro r present
  obtain ⟨includes,l,hl,cited⟩ := mem_touched.mp present
  have small := anchorPlan_bound l.1 cited
  rcases Finset.mem_union.mp includes with original | attached
  · rcases Finset.mem_union.mp original with fromSeed | fromGrid
    · obtain ⟨s, seedRow, rfl⟩ := mem_rename.mp fromSeed
      rcases Finset.mem_union.mp seedRow with renamed | marker
      · obtain ⟨q, _, rfl⟩ := mem_rename.mp renamed
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hl
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hj
        change 9*(w.1+2) < 9 at small
        omega
      · obtain rfl := Finset.mem_singleton.mp marker
        exact ⟨(0,true), (mem_mapped_lit scale 0 true).mpr (by simp [Separator.seedRow]), by decide⟩
    · obtain ⟨root, _, block⟩ := Finset.mem_biUnion.mp fromGrid
      have lower := ((grid_row_info block).2 l hl).1
      have zero : root = 0 := by omega
      subst root
      obtain ⟨q,hq,rfl⟩ := mem_rename.mp block
      obtain ⟨x,hx,hit⟩ := anchorPlan_local q hq
      have same : litMap (shift 0) x = x := by
        apply Prod.ext
        · change 9*0+x.1 = x.1
          simp
        · rfl
      exact ⟨x,Finset.mem_map.mpr ⟨x,hx,same⟩,hit⟩
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp attached
    exact ⟨(0,true), Finset.mem_insert_self _ _, by decide⟩

def sourceRoots (f : Key) : Finset Nat := insert 2 ((vars f).map Separator.offsetRoot)

theorem sourceRoots_ge {f : Key} {r : Nat} (used : r ∈ sourceRoots f) : 2 ≤ r := by
  rcases Finset.mem_insert.mp used with rfl | old
  · exact le_rfl
  · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp old
    change 2 ≤ w+2
    omega

theorem sourceRoots_seed (f : Key) : sourceRoots f ⊆ vars (Separator.seed f) := by
  intro r used
  rcases Finset.mem_insert.mp used with rfl | old
  · exact mem_vars.mpr ⟨Separator.seedRow,
      Finset.mem_union_right _ (Finset.mem_singleton_self _), true, by decide⟩
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp old
    obtain ⟨d,hd,b,hb⟩ := mem_vars.mp hw
    exact mem_vars.mpr ⟨d.map (litMap Separator.offsetRoot),
      Finset.mem_union_left _ (mem_rename.mpr ⟨d,hd,rfl⟩), b,
      (mem_mapped_lit Separator.offsetRoot w b).mpr hb⟩

theorem sourceRoots_count (f : Key) : (vars f).card ≤ (sourceRoots f).card :=
  (show (vars f).card = ((vars f).map Separator.offsetRoot).card by rw [Finset.card_map]).le.trans
    (Finset.card_le_card (Finset.subset_insert _ _))

def negativeLink (v : Nat) : Row := {(0,true),(9,true),(v,false)}

def guard (a r : Nat) : Row := {(a,false),(shift r 4,true),(shift r 5,true)}

def negativeLinks (f : Key) : Key :=
  ((vars (Separator.base f)).filter fun v => v ≠ 0 ∧ v ≠ 9).image negativeLink

def guards (f : Key) : Key := (sourceRoots f).biUnion fun r => {guard 0 r, guard 9 r}

def reinforced (f : Key) : Key := Separator.anchored f ∪ (negativeLinks f ∪ guards f)

private theorem reinforced_contains (f : Key) : Separator.anchored f ⊆ reinforced f :=
  Finset.subset_union_left

theorem cell_in_base (f : Key) {r : Nat} (root : r ∈ vars (Separator.seed f)) (i : Fin 9) :
    shift r i.val ∈ vars (Separator.base f) := by
  have occurs : ∀ i : Fin 9, i.val ∈ vars balancedRows := by decide
  obtain ⟨c,hc,s,lit⟩ := mem_vars.mp (occurs i)
  exact mem_vars.mpr ⟨c.map (litMap (shift r)),
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,root,mem_rename.mpr ⟨c,hc,rfl⟩⟩),
    s,(mem_mapped_lit (shift r) i.val s).mpr lit⟩

theorem reinforced_vars (f : Key) : vars (reinforced f) = vars (Separator.base f) := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨r,rr,s,lit⟩ := mem_vars.mp hv
    rcases Finset.mem_union.mp rr with anchored | more
    · rw [← Separator.anchored_vars]
      exact mem_vars.mpr ⟨r,anchored,s,lit⟩
    · have low (v : Nat) (h : v < 18) : v ∈ vars (Separator.base f) :=
        Separator.range_in_base f (Finset.mem_range.mpr h)
      rcases Finset.mem_union.mp more with neg | needed
      · obtain ⟨w,used,rfl⟩ := Finset.mem_image.mp neg
        simp only [negativeLink,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at lit
        rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact low 0 (by decide)
        · exact low 9 (by decide)
        · exact (Finset.mem_filter.mp used).1
      · obtain ⟨w,used,clause⟩ := Finset.mem_biUnion.mp needed
        have root := sourceRoots_seed f used
        have membership : ∃ a : Nat, (a = 0 ∨ a = 9) ∧ r = guard a w := by
          rcases Finset.mem_insert.mp clause with h | h
          · exact ⟨0,Or.inl rfl,h⟩
          · exact ⟨9,Or.inr rfl,Finset.mem_singleton.mp h⟩
        obtain ⟨a,phase,rfl⟩ := membership
        simp only [guard,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at lit
        rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
        · rcases phase with rfl | rfl
          · exact low 0 (by decide)
          · exact low 9 (by decide)
        · exact cell_in_base f root (4 : Fin 9)
        · exact cell_in_base f root (5 : Fin 9)
  · rw [← Separator.anchored_vars]
    exact Separator.vars_mono (reinforced_contains f)

private theorem digit_pair (a : Nat → Bool) (r : Nat) :
    extended a (shift r 4) = true ∨ extended a (shift r 5) = true := by
  have first : extended a (shift r 4) = gridAssignment (a r) 4 := by
    change gridAssignment (a ((9*r+4)/9)) ((9*r+4)%9) = _
    rw [show (9*r+4)/9 = r by omega, show (9*r+4)%9 = 4 by omega]
  have second : extended a (shift r 5) = gridAssignment (a r) 5 := by
    change gridAssignment (a ((9*r+5)/9)) ((9*r+5)%9) = _
    rw [show (9*r+5)/9 = r by omega, show (9*r+5)%9 = 5 by omega]
  rw [first,second]
  cases a r <;> decide

theorem reinforced_sat (f : Key) : Sat (reinforced f) ↔ Sat f := by
  constructor
  · rintro ⟨v,model⟩
    exact (Separator.anchored_sat f).mp ⟨v,fun r hr => model r (reinforced_contains f hr)⟩
  · rintro ⟨a,model⟩
    let seedValue (v : Nat) := if v < 2 then true else a (v-2)
    have same : seedValue ∘ Separator.offsetRoot = a := by
      funext v
      change (if v+2 < 2 then true else a (v+2-2)) = _
      simp
    have seedSat : Holds seedValue (Separator.seed f) := by
      intro row present
      rcases Finset.mem_union.mp present with old | marker
      · exact (holds_rename Separator.offsetRoot f seedValue).mpr (same.symm ▸ model) row old
      · obtain rfl := Finset.mem_singleton.mp marker
        exact ⟨(0,true),by decide,by rfl⟩
    have baseSat : Holds (extended seedValue) (Separator.base f) := paddedOf_lift balancedShape seedSat
    have anchorTrue : extended seedValue 0 = true := extended_scale seedValue 0
    refine ⟨extended seedValue, ?_⟩
    intro row present
    rcases Finset.mem_union.mp present with old | added
    · rcases Finset.mem_union.mp old with base | linked
      · exact baseSat row base
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp linked
        exact ⟨(0,true),Finset.mem_insert_self _ _,anchorTrue⟩
    · rcases Finset.mem_union.mp added with negative | pressure
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp negative
        exact ⟨(0,true),Finset.mem_insert_self _ _,anchorTrue⟩
      · obtain ⟨r,_,h⟩ := Finset.mem_biUnion.mp pressure
        have form : ∃ a, row = guard a r := by
          rcases Finset.mem_insert.mp h with first | second
          · exact ⟨0,first⟩
          · exact ⟨9,Finset.mem_singleton.mp second⟩
        obtain ⟨a,rfl⟩ := form
        rcases digit_pair seedValue r with left | right
        · exact ⟨(shift r 4,true),by simp [guard],left⟩
        · exact ⟨(shift r 5,true),by simp [guard],right⟩

private def signedLink (v : Nat) (phase : Bool) : Row := {(0,true),(9,true),(v,phase)}

private theorem signedLink_present (f : Key) {v : Nat} (used : v ∈ vars (reinforced f))
    (v0 : v ≠ 0) (v9 : v ≠ 9) (phase : Bool) : signedLink v phase ∈ reinforced f := by
  have baseUsed := reinforced_vars f ▸ used
  cases phase
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨v,Finset.mem_filter.mpr ⟨baseUsed,v0,v9⟩,rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,baseUsed,rfl⟩))

private theorem anchor_required (f : Key) {plan : Row}
    (nonempty : plan.Nonempty) (active : names plan ⊆ vars (reinforced f))
    (consistent : ¬ Tautological plan) (safe : Safe (reinforced f) plan) :
    (0,true) ∈ plan ∨ (9,true) ∈ plan := by
  obtain ⟨l,chosen⟩ := nonempty
  have requires {v : Nat} {s : Bool} (used : v ∈ vars (reinforced f)) (no : (v,s) ∉ plan)
      (v0 : v ≠ 0) (v9 : v ≠ 9) (enters : l.1 = 0 ∨ l.1 = 9 ∨ l.1 = v) :
      (0,true) ∈ plan ∨ (9,true) ∈ plan := by
    have attached : (l.1, if l.1 = v then s else true) ∈ signedLink v s := by
      rcases enters with h0 | h9 | same
      · simp [signedLink, h0, Ne.symm v0]
      · simp [signedLink, h9, Ne.symm v9]
      · simp [signedLink, same]
    obtain ⟨w,hw,hit⟩ := safe _ (mem_touched.mpr
      ⟨signedLink_present f used v0 v9 s,_,attached,mem_names.mpr ⟨l.2,chosen⟩⟩)
    simp only [signedLink, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hit
    · exact Or.inr hit
    · exact (no hit).elim
  by_cases anchor : l.1 = 0 ∨ l.1 = 9
  · have used : 1 ∈ vars (reinforced f) := by
      rw [reinforced_vars]
      exact Separator.range_in_base f (by decide)
    by_cases marks : ((1 : Nat),false) ∈ plan
    · exact requires used (fun hit => consistent ⟨(1,false),marks,hit⟩) (by decide) (by decide)
          (anchor.elim Or.inl (fun h => Or.inr (Or.inl h)))
    · exact requires used marks (by decide) (by decide)
          (anchor.elim Or.inl (fun h => Or.inr (Or.inl h)))
  · have v0 : l.1 ≠ 0 := fun h => anchor (Or.inl h)
    have v9 : l.1 ≠ 9 := fun h => anchor (Or.inr h)
    exact requires (active (mem_names.mpr ⟨l.2,chosen⟩))
      (fun hit => consistent ⟨l,chosen,hit⟩) v0 v9 (Or.inr (Or.inr rfl))

theorem reinforced_plan_lower (f : Key) {plan : Row}
    (nonempty : plan.Nonempty) (active : names plan ⊆ vars (reinforced f))
    (consistent : ¬ Tautological plan) (safe : Safe (reinforced f) plan) :
    (sourceRoots f).card + 1 ≤ (names plan).card := by
  classical
  obtain ⟨a, anchor, marked⟩ :
      ∃ a : Nat, (a = 0 ∨ a = 9) ∧ (a,true) ∈ plan := by
    rcases anchor_required f nonempty active consistent safe with first | second
    · exact ⟨0,Or.inl rfl,first⟩
    · exact ⟨9,Or.inr rfl,second⟩
  have switched : (a,false) ∉ plan := fun old => consistent ⟨(a,true),marked,old⟩
  have aName : a ∈ names plan := mem_names.mpr ⟨true,marked⟩
  have aSmall : a ≤ 9 := by rcases anchor with rfl | rfl <;> decide
  have assigned (r : ↥(sourceRoots f)) :
      ∃ v ∈ (names plan).erase a, 9*r.val ≤ v ∧ v < 9*r.val+9 := by
    have row : guard a r.val ∈ reinforced f := by
      apply Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r.val,r.property,?_⟩))
      rcases anchor with rfl | rfl <;> simp
    obtain ⟨l,hl,chosen⟩ := safe _ (mem_touched.mpr
      ⟨row,(a,false),Finset.mem_insert_self _ _,aName⟩)
    have name := mem_names.mpr ⟨l.2,chosen⟩
    have lower := sourceRoots_ge r.property
    simp only [guard, Finset.mem_insert, Finset.mem_singleton] at hl
    have outside : l = (shift r.val 4,true) ∨ l = (shift r.val 5,true) :=
      hl.resolve_left (fun h => switched (h ▸ chosen))
    rcases outside with rfl | rfl
    · change shift r.val 4 ∈ names plan at name
      refine ⟨shift r.val 4, Finset.mem_erase.mpr ⟨?_,name⟩, ?_⟩
      · change 9*r.val+4 ≠ a
        omega
      · change 9*r.val ≤ 9*r.val+4 ∧ 9*r.val+4 < 9*r.val+9
        omega
    · change shift r.val 5 ∈ names plan at name
      refine ⟨shift r.val 5, Finset.mem_erase.mpr ⟨?_,name⟩, ?_⟩
      · change 9*r.val+5 ≠ a
        omega
      · change 9*r.val ≤ 9*r.val+5 ∧ 9*r.val+5 < 9*r.val+9
        omega
  choose partner partner_mem below above using assigned
  let inject := fun r : ↥(sourceRoots f) => (⟨partner r,partner_mem r⟩ : ↥((names plan).erase a))
  have unique : Function.Injective inject := by
    intro r s equal
    have eq : partner r = partner s := congrArg Subtype.val equal
    apply Subtype.ext
    have a := below r
    have b := above r
    have c := below s
    have d := above s
    omega
  have count := Fintype.card_le_of_injective inject unique
  simp only [Fintype.card_coe, Finset.card_erase_of_mem aName] at count
  have positive := Finset.card_pos.mpr ⟨a,aName⟩
  omega

theorem reinforced_no_small_plan (f : Key) {plan : Row}
    (nonempty : plan.Nonempty) (active : names plan ⊆ vars (reinforced f))
    (consistent : ¬ Tautological plan) (cap : plan.card ≤ (sourceRoots f).card) :
    ¬ Safe (reinforced f) plan := by
  intro safe
  have above := reinforced_plan_lower f nonempty active consistent safe
  have size : (names plan).card ≤ plan.card := Finset.card_image_le
  omega

theorem reinforced_find_fixed (f : Key) (rows : CNF Nat) (shape : keyOf rows = reinforced f)
    {cap : Nat} (limit : cap ≤ (sourceRoots f).card) : findRepair rows cap = none := by
  cases found : findRepair rows cap with
  | none => rfl
  | some plan =>
    obtain ⟨nonempty,consistent,safe,active,cap⟩ := findRepair_sound found
    rw [shape] at active safe
    exact (reinforced_no_small_plan f nonempty active consistent (cap.trans limit) safe).elim

private theorem seed_names (f : Key) : vars (Separator.seed f) ⊆ insert 0 (insert 1 (sourceRoots f)) := by
  intro v used
  obtain ⟨c,hc,b,lit⟩ := mem_vars.mp used
  rcases Finset.mem_union.mp hc with old | marker
  · obtain ⟨d,hd,rfl⟩ := mem_rename.mp old
    obtain ⟨⟨w,s⟩,hw,same⟩ := Finset.mem_map.mp lit
    have var : Separator.offsetRoot w = v := congrArg Prod.fst same
    subst v
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_map.mpr ⟨w,mem_vars.mpr ⟨d,hd,s,hw⟩,rfl⟩)))
  · obtain rfl := Finset.mem_singleton.mp marker
    simp only [Separator.seedRow,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at lit
    rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [sourceRoots]

theorem reinforced_names_bound (f : Key) : (vars (reinforced f)).card ≤ 9 * ((sourceRoots f).card + 2) := by
  let bins := (vars (Separator.seed f)).biUnion fun r => (Finset.range 9).map (shift r)
  have fits : vars (Separator.base f) ⊆ bins := by
    intro v used
    obtain ⟨r,root,i,rfl⟩ := names_of_padded used
    exact Finset.mem_biUnion.mpr ⟨r,root,Finset.mem_map.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩⟩
  have each : bins.card ≤ (vars (Separator.seed f)).card * 9 :=
    Finset.card_biUnion_le_card_mul _ _ 9 (by intro r hr; simp)
  have seedCount := (Finset.card_le_card (seed_names f)).trans
    ((Finset.card_insert_le (a := 0) (s := insert 1 (sourceRoots f))).trans
      (Nat.add_le_add_right (Finset.card_insert_le (a := 1) (s := sourceRoots f)) 1))
  rw [reinforced_vars]
  have upper := (Finset.card_le_card fits).trans each
  omega

theorem width_vs_power (n : Nat) (large : 6 ≤ n) : 9*(n+2)+1 < 2^(n+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  induction k with
  | zero => decide
  | succ k ih =>
    have eq : 6+(k+1)+1 = (6+k+1)+1 := by omega
    rw [show 6+k.succ+1 = (6+k+1)+1 from eq, pow_succ]
    omega

theorem reinforced_log_fixed (f : Key) (rows : CNF Nat) (shape : keyOf rows = reinforced f)
    (large : 6 ≤ (sourceRoots f).card) : findRepair rows (logCap rows) = none := by
  apply reinforced_find_fixed f rows shape
  have pow := logCap_power_bound rows
  rw [shape] at pow
  have above := reinforced_names_bound f
  have expo := width_vs_power _ large
  by_contra contrary
  have larger : (sourceRoots f).card + 1 ≤ logCap rows := by omega
  have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) larger
  omega

private theorem link_cross {row : Row} {a b : Nat} {s t : Bool}
    (near : (a,s) ∈ row) (far : (b,t) ∈ row) (away : a + 9 ≤ b) (block : Nat) :
    ¬ ∀ l ∈ row, 9*block ≤ l.1 ∧ l.1 < 9*block+9 := by
  intro packed
  have lo : 9*block ≤ a := (packed _ near).1
  have hi : b < 9*block+9 := (packed _ far).2
  omega

theorem reinforced_eliminate_fixed (f : Key) (width : ∀ r ∈ f, r.card = 3) :
    pickEliminate (reinforced f) = none := by
  have merge : reinforced f = Separator.base f ∪ (Separator.links (Separator.base f) ∪
      (negativeLinks f ∪ guards f)) := by simp [reinforced,Separator.anchored,Finset.union_assoc]
  have cross : ∀ row ∈ Separator.links (Separator.base f) ∪ (negativeLinks f ∪ guards f),
      ∀ block : Nat, ¬ ∀ l ∈ row, 9*block ≤ l.1 ∧ l.1 < 9*block+9 := by
    intro row present block
    rcases Finset.mem_union.mp present with old | more
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp old
      exact link_cross (a := 0) (b := 9) (s := true) (t := true)
        (by simp [Separator.link]) (by simp [Separator.link]) (by decide) block
    · rcases Finset.mem_union.mp more with neg | tests
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp neg
        exact link_cross (a := 0) (b := 9) (s := true) (t := true)
          (by simp [negativeLink]) (by simp [negativeLink]) (by decide) block
      · obtain ⟨r,hr,listed⟩ := Finset.mem_biUnion.mp tests
        have root := sourceRoots_ge hr
        have dist0 : 0+9 ≤ shift r 4 := by change 9 ≤ 9*r+4; omega
        have dist9 : 9+9 ≤ shift r 4 := by change 18 ≤ 9*r+4; omega
        rcases Finset.mem_insert.mp listed with rfl | last
        · exact link_cross (s := false) (t := true) (by simp [guard]) (by simp [guard]) dist0 block
        · obtain rfl := Finset.mem_singleton.mp last
          exact link_cross (s := false) (t := true) (by simp [guard]) (by simp [guard]) dist9 block
  have scope : ∀ row ∈ Separator.seed f, ∀ v : Nat, ¬ row ⊆ ({(v,true),(v,false)} : Row) := by
    intro row inSeed v bad
    have lo : row.card = 3 := by
      rcases Finset.mem_union.mp inSeed with source | marker
      · obtain ⟨old,hr,rfl⟩ := mem_rename.mp source
        simpa using width old hr
      · obtain rfl := Finset.mem_singleton.mp marker
        decide
    have hi := Finset.card_le_card bad
    simp at hi
    omega
  apply pickEliminate_none
  intro v used admits
  have core : v ∈ vars (Separator.base f) := reinforced_vars f ▸ used
  obtain ⟨c,hc,count⟩ := paddedOf_blocked_with balancedShape (Separator.seed f) _ scope cross v core
  have small := admits.2 c (merge.symm ▸ hc)
  omega

theorem reinforced_no_matching (f : Key) (assigned : Finset Nat)
    (active : assigned ⊆ vars (reinforced f)) (nonempty : assigned.Nonempty) :
    ¬ ∃ select, Matches (reinforced f) assigned select := by
  rintro ⟨select,good⟩
  have act : assigned ⊆ vars (Separator.anchored f) := by simpa only [Separator.anchored_vars,reinforced_vars] using active
  exact Separator.anchored_no_matching f assigned act nonempty
    ⟨select,matches_of_subset (reinforced_contains f) good⟩

theorem reinforced_cut_fixed (f : Key) {cap : Nat} (small : cap < 17)
    {fence inside : Finset Nat} (one : fence.card ≤ 1) :
    Separator.cutCheck cap (reinforced f) fence inside = false := by
  by_contra wrong
  have yes : Separator.cutCheck cap (reinforced f) fence inside = true := by
    cases h : Separator.cutCheck cap (reinforced f) fence inside <;> simp_all
  obtain ⟨nonempty,sub,disjoint,bound,within,compatible⟩ := Separator.cutCheck_iff.mp yes
  have touches : touched (Separator.anchored f) inside ⊆ touched (reinforced f) inside := by
    intro row used
    obtain ⟨present,l,hl,act⟩ := mem_touched.mp used
    exact mem_touched.mpr ⟨reinforced_contains f present,l,hl,act⟩
  have act : inside ⊆ vars (Separator.anchored f) := by simpa only [Separator.anchored_vars,reinforced_vars] using sub
  have projected : Separator.cutCheck cap (Separator.anchored f) fence inside = true :=
    Separator.cutCheck_iff.mpr ⟨nonempty,act,disjoint,bound,(Separator.vars_mono touches).trans within,
      fun bits hb => by
        obtain ⟨values,hv,hold⟩ := compatible bits hb
        exact ⟨values,hv,fun row hr => hold row (touches hr)⟩⟩
  rw [Separator.anchored_cutCheck_false f cap small one] at projected
  contradiction

end CanonicalResidual.Obligation

#print axioms CanonicalResidual.Obligation.anchorPlan_safe
#print axioms CanonicalResidual.Obligation.reinforced_sat
#print axioms CanonicalResidual.Obligation.reinforced_plan_lower
#print axioms CanonicalResidual.Obligation.reinforced_find_fixed
#print axioms CanonicalResidual.Obligation.reinforced_log_fixed
#print axioms CanonicalResidual.Obligation.reinforced_eliminate_fixed
#print axioms CanonicalResidual.Obligation.reinforced_no_matching
#print axioms CanonicalResidual.Obligation.reinforced_cut_fixed
