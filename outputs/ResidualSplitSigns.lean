import ResidualSignedPlanner
import ResidualSparePairs
import ResidualPhaseGrids

/-! The two tail polarities are broadcast from disjoint sets of pairs. -/
namespace CanonicalResidual.SplitSigns

open Finset Cslib.Logic.PL GridBarrier Phase

def lo (s : Bool) (i : Fin 3) : Nat :=
  if s then (![0,2,3] : Fin 3 → Nat) i else (![4,7,8] : Fin 3 → Nat) i

def hi (s : Bool) (i : Fin 3) : Nat := lo s i + 9

def endpoints : Finset Nat := {0,2,3,4,7,8,9,11,12,13,16,17}

theorem lo_small : ∀ s i, lo s i < 9 := by decide
theorem hi_small : ∀ s i, hi s i < 18 := by decide
theorem end_small : ∀ a ∈ endpoints, a < 18 := by decide
theorem endpoint_left : ∀ s i, lo s i ∈ endpoints := by decide
theorem endpoint_right : ∀ s i, hi s i ∈ endpoints := by decide

def linksFor (f : Key) (s : Bool) (i : Fin 3) : Key :=
  ((vars (Separator.base f)).filter fun v => v ≠ lo s i ∧ v ≠ hi s i).image
    fun v => busRow (lo s i) (hi s i) v s

def links (f : Key) : Key :=
  (Finset.univ : Finset Bool).biUnion fun s => (Finset.univ : Finset (Fin 3)).biUnion (linksFor f s)

def guards (f : Key) : Key :=
  endpoints.biUnion fun a => (Obligation.sourceRoots f).image (Obligation.guard a)

def split (f : Key) : Key := Separator.base f ∪ (links f ∪ guards f)

theorem mem_links {f : Key} {row : Row} : row ∈ links f ↔
    ∃ (s : Bool) (i : Fin 3) (v : Nat), v ∈ vars (Separator.base f) ∧
      v ≠ lo s i ∧ v ≠ hi s i ∧ busRow (lo s i) (hi s i) v s = row := by
  simp [links,linksFor,and_assoc,or_comm]

theorem mem_guards {f : Key} {row : Row} : row ∈ guards f ↔
    ∃ a ∈ endpoints, ∃ r ∈ Obligation.sourceRoots f, Obligation.guard a r = row := by
  simp [guards]

theorem same_names (f : Key) : vars (split f) = vars (Separator.base f) := by
  apply Finset.Subset.antisymm _ (Separator.vars_mono Finset.subset_union_left)
  intro v active
  obtain ⟨row,hr,s,literal⟩ := mem_vars.mp active
  have near (a : Nat) (small : a < 18) : a ∈ vars (Separator.base f) :=
    Separator.range_in_base f (Finset.mem_range.mpr small)
  rcases Finset.mem_union.mp hr with base | extra
  · exact mem_vars.mpr ⟨row,base,s,literal⟩
  rcases Finset.mem_union.mp extra with link | guard
  · obtain ⟨b,i,w,used,_,_,rfl⟩ := mem_links.mp link
    simp only [busRow,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at literal
    rcases literal with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact near _ ((lo_small b i).trans (by decide))
    · exact near _ (hi_small b i)
    · exact used
  · obtain ⟨a,small,r,root,rfl⟩ := mem_guards.mp guard
    have seed := Obligation.sourceRoots_seed f root
    simp only [Obligation.guard,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at literal
    rcases literal with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact near _ (end_small _ small)
    · exact Obligation.cell_in_base f seed 4
    · exact Obligation.cell_in_base f seed 5

theorem has_broadcast (f : Key) (s : Bool) (i : Fin 3) :
    SignedBroadcast (split f) (lo s i) (hi s i) s := by
  have order : lo s i < hi s i := by simp [hi]
  refine ⟨order.ne,?_,?_,?_⟩
  · rw [same_names]
    exact Separator.range_in_base f (Finset.mem_range.mpr ((lo_small s i).trans (by decide)))
  · rw [same_names]
    exact Separator.range_in_base f (Finset.mem_range.mpr (hi_small s i))
  · intro v used va vb
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_links.mpr
      ⟨s,i,v,same_names f ▸ used,va,vb,rfl⟩))

theorem split_sat (f : Key) : Sat (split f) ↔ Sat f := by
  constructor
  · rintro ⟨a,model⟩
    have padded : Sat (Separator.base f) := ⟨a,fun row hr => model row (Finset.mem_union_left _ hr)⟩
    obtain ⟨b,modelSeed⟩ := (balanced_grid_sat (Separator.seed f)).mp padded
    have source : Holds b (rename Separator.offsetRoot f) :=
      fun r hr => modelSeed r (Finset.mem_union_left _ hr)
    exact ⟨b ∘ Separator.offsetRoot,(holds_rename Separator.offsetRoot f b).mp source⟩
  · intro sat
    obtain ⟨a,old⟩ := (Obligation.reinforced_sat f).mpr sat
    refine ⟨Spares.recode a,?_⟩
    intro row hr
    rcases Finset.mem_union.mp hr with base | extra
    · exact Spares.recode_base f (fun c hc => old c (Finset.mem_union_left _ (Finset.mem_union_left _ hc))) row base
    rcases Finset.mem_union.mp extra with link | guard
    · obtain ⟨s,i,v,_,_,_,rfl⟩ := mem_links.mp link
      have hit : ∀ b j, Spares.anchorModel (lo b j) = true := by decide
      exact ⟨(lo s i,true),by simp [busRow],by
        simp [Spares.recode,(lo_small s i).trans (by decide : 9 < 18),hit]⟩
    · obtain ⟨v,_,r,root,rfl⟩ := mem_guards.mp guard
      have lower := Obligation.sourceRoots_ge root
      have far4 : ¬ shift r 4 < 18 := by change ¬ 9*r+4 < 18; omega
      have far5 : ¬ shift r 5 < 18 := by change ¬ 9*r+5 < 18; omega
      rcases Spares.guard_partner f old root with left | right
      · exact ⟨(shift r 4,true),by simp [Obligation.guard],by simpa [Spares.recode,far4] using left⟩
      · exact ⟨(shift r 5,true),by simp [Obligation.guard],by simpa [Spares.recode,far5] using right⟩

theorem widths (f : Key) (width : ∀ row ∈ f, row.card = 3) :
    ∀ row ∈ split f, row.card = 3 := by
  intro row hr
  rcases Finset.mem_union.mp hr with base | extra
  · exact paddedOf_rows balancedShape (Separator.seed f) (Spares.seed_rows f width) row base
  rcases Finset.mem_union.mp extra with link | guard
  · obtain ⟨s,i,v,_,va,vb,rfl⟩ := mem_links.mp link
    have order : lo s i ≠ hi s i := by simp [hi]
    have first : (lo s i,true) ∉ ({(hi s i,true),(v,s)} : Row) := by simp [order,Ne.symm va]
    have second : (hi s i,true) ∉ ({(v,s)} : Row) := by simp [Ne.symm vb]
    simp only [busRow,Finset.card_insert_of_notMem first,Finset.card_insert_of_notMem second,
      Finset.card_singleton,Nat.reduceAdd]
  · obtain ⟨a,used,r,root,rfl⟩ := mem_guards.mp guard
    have distinct : shift r 4 ≠ shift r 5 := by change 9*r+4 ≠ 9*r+5; omega
    simp only [Obligation.guard,Finset.card_insert_of_notMem
      (show (a,false) ∉ ({(shift r 4,true),(shift r 5,true)} : Row) by simp),
      Finset.card_insert_of_notMem (show (shift r 4,true) ∉ ({(shift r 5,true)} : Row) by simp [distinct]),
      Finset.card_singleton,Nat.reduceAdd]

theorem spans {f : Key} {row : Row} (hr : row ∈ links f ∪ guards f)
    (r : Nat) : ¬ ∀ l ∈ row, 9*r ≤ l.1 ∧ l.1 < 9*r+9 := by
  intro localRow
  rcases Finset.mem_union.mp hr with link | guard
  · obtain ⟨s,i,v,_,_,_,rfl⟩ := mem_links.mp link
    have low := (localRow (lo s i,true) (by simp [busRow])).1
    have high := (localRow (hi s i,true) (by simp [busRow])).2
    unfold hi at high
    omega
  · obtain ⟨a,small,w,root,rfl⟩ := mem_guards.mp guard
    have low := (localRow (a,false) (by simp [Obligation.guard])).1
    have high := (localRow (shift w 4,true) (by simp [Obligation.guard])).2
    have big := Obligation.sourceRoots_ge root
    have near := end_small a small
    change 9*w+4 < 9*r+9 at high
    omega

theorem eliminate_fixed (f : Key) (width : ∀ row ∈ f, row.card = 3) :
    pickEliminate (split f) = none := by
  apply pickEliminate_none
  intro v used test
  have scope : ∀ row ∈ Separator.seed f, ∀ w, ¬ row ⊆ ({(w,true),(w,false)} : Row) := by
    intro row seen w sub
    have bound := Finset.card_le_card sub
    have three := Spares.seed_rows f width row seen
    simp at bound
    omega
  obtain ⟨row,hr,size⟩ := paddedOf_blocked_with balancedShape (Separator.seed f)
    (links f ∪ guards f) scope (fun _ h r => spans h r) v (same_names f ▸ used)
  have limit := test.2 row hr
  omega

theorem no_matching (f : Key) (assigned : Finset Nat) (active : assigned ⊆ vars (split f))
    (nonempty : assigned.Nonempty) : ¬ ∃ select, Matches (split f) assigned select := by
  rintro ⟨select,certificate⟩
  apply balanced_grid_no_matching (Separator.seed f) assigned (same_names f ▸ active) nonempty
  exact ⟨select,matches_of_subset (show Separator.base f ⊆ split f from Finset.subset_union_left) certificate⟩

theorem large (f : Key) : 18 ≤ (vars (split f)).card := by
  rw [same_names]
  simpa using Finset.card_le_card (Separator.range_in_base f)

theorem cut_fixed (f : Key) {cap : Nat} (small : cap < 17)
    {fence inside : Finset Nat} (one : fence.card ≤ 1) :
    Separator.cutCheck cap (split f) fence inside = false := by
  have size : max 2 (cap+1) < (vars (split f) \ Obligation.names (∅ : Row)).card := by
    have h := large f
    simp [Obligation.names]
    omega
  have fixed := intact_signed_blocks_cut (plan := ∅) (inside := inside) (has_broadcast f true 0)
    (by simp [Obligation.names]) (by simp [Obligation.names]) size one
  have now : restrictPlan (split f) ∅ = split f := by
    simp [restrictPlan,Obligation.names]
  simpa only [now] using fixed

theorem intact_pair (s : Bool) (names : Finset Nat) (small : names.card ≤ 2) :
    ∃ i : Fin 3, lo s i ∉ names ∧ hi s i ∉ names := by
  classical
  by_contra absent
  have touched (i : Fin 3) : ∃ v : ↥names, v.val = lo s i ∨ v.val = hi s i := by
    by_cases left : lo s i ∈ names
    · exact ⟨⟨_,left⟩,Or.inl rfl⟩
    · by_cases right : hi s i ∈ names
      · exact ⟨⟨_,right⟩,Or.inr rfl⟩
      · exact (absent ⟨i,left,right⟩).elim
  choose chooseEnd phase using touched
  have separate : ∀ b (i j : Fin 3), i ≠ j →
      lo b i ≠ lo b j ∧ lo b i ≠ hi b j ∧ hi b i ≠ lo b j ∧ hi b i ≠ hi b j := by decide
  have one : Function.Injective chooseEnd := by
    intro i j same
    by_contra ne
    have pair := separate s i j ne
    have vals := congrArg Subtype.val same
    rcases phase i with a | a <;> rcases phase j with b | b
    · exact pair.1 (a.symm.trans (vals.trans b))
    · exact pair.2.1 (a.symm.trans (vals.trans b))
    · exact pair.2.2.1 (a.symm.trans (vals.trans b))
    · exact pair.2.2.2 (a.symm.trans (vals.trans b))
  have many := Fintype.card_le_of_injective chooseEnd one
  simp only [Fintype.card_fin,Fintype.card_coe] at many
  omega

theorem phase_fixed (f : Key) (width : ∀ row ∈ f, row.card = 3)
    {cap : Nat} (small : cap < 15) : first cap (split f) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro plan listed
  obtain ⟨⟨⟨v,s⟩,marked⟩,active,limit⟩ := Spares.plan_info listed
  obtain ⟨i,left,right⟩ := intact_pair (!s) _ limit
  have names : vars (split f) ⊆ (vars (split f) \ Obligation.names plan) ∪ Obligation.names plan := by
    intro w live
    by_cases tested : w ∈ Obligation.names plan
    · exact Finset.mem_union_right _ tested
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨live,tested⟩)
  have sum := (Finset.card_le_card names).trans (Finset.card_union_le _ _)
  have bound := large f
  have enough : max 2 (cap+1) < (vars (split f) \ Obligation.names plan).card := by
    apply max_lt <;> omega
  apply intact_signed_blocks_phase (has_broadcast f (!s) i) left right enough marked
    (active (Obligation.mem_names.mpr ⟨s,marked⟩))
  intro row seen covers
  have card := widths f width row seen
  have atMost : ({(lo (!s) i,true),(hi (!s) i,true)} : Row).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have impossible := (Finset.card_le_card covers).trans atMost
  omega

private theorem endpoint_required (f : Key) {plan : Row} (nonempty : plan.Nonempty)
    (active : Obligation.names plan ⊆ vars (split f)) (consistent : ¬ Tautological plan)
    (safe : Obligation.Safe (split f) plan) : ∃ a ∈ endpoints, (a,true) ∈ plan := by
  obtain ⟨⟨v,s⟩,marked⟩ := nonempty
  have vn : v ∈ Obligation.names plan := Obligation.mem_names.mpr ⟨s,marked⟩
  obtain ⟨i,left,right⟩ := intact_pair (!s) {v} (by simp)
  have va : v ≠ lo (!s) i := fun e => left (Finset.mem_singleton.mpr e.symm)
  have vb : v ≠ hi (!s) i := fun e => right (Finset.mem_singleton.mpr e.symm)
  have row := (has_broadcast f (!s) i).2.2.2 v (active vn) va vb
  obtain ⟨l,inside,hit⟩ := safe _ (mem_touched.mpr ⟨row,(v,!s),by simp [busRow],vn⟩)
  simp only [busRow,Finset.mem_insert,Finset.mem_singleton] at inside
  rcases inside with rfl | rfl | rfl
  · exact ⟨_,endpoint_left _ _,hit⟩
  · exact ⟨_,endpoint_right _ _,hit⟩
  · exact (consistent ⟨(v,s),marked,hit⟩).elim

theorem repair_lower (f : Key) {plan : Row} (nonempty : plan.Nonempty)
    (active : Obligation.names plan ⊆ vars (split f)) (consistent : ¬ Tautological plan)
    (safe : Obligation.Safe (split f) plan) :
    (Obligation.sourceRoots f).card + 1 ≤ (Obligation.names plan).card := by
  classical
  obtain ⟨a,endpoint,selected⟩ := endpoint_required f nonempty active consistent safe
  have asmall := end_small a endpoint
  have named : a ∈ Obligation.names plan := Obligation.mem_names.mpr ⟨true,selected⟩
  have assigned (r : ↥(Obligation.sourceRoots f)) :
      ∃ v ∈ (Obligation.names plan).erase a, 9*r.val ≤ v ∧ v < 9*r.val+9 := by
    have base := Obligation.sourceRoots_ge r.property
    have guard : Obligation.guard a r.val ∈ split f :=
      Finset.mem_union_right _ (Finset.mem_union_right _ (mem_guards.mpr ⟨a,endpoint,r.val,r.property,rfl⟩))
    obtain ⟨l,row,mark⟩ := safe _ (mem_touched.mpr ⟨guard,(a,false),by simp [Obligation.guard],named⟩)
    have assign (d : Nat) (upper : d < 9)
        (md : (shift r.val d,true) ∈ plan) :
        ∃ v ∈ (Obligation.names plan).erase a, 9*r.val ≤ v ∧ v < 9*r.val+9 := by
      have far : shift r.val d ≠ a := by change 9*r.val+d ≠ a; omega
      exact ⟨_,Finset.mem_erase.mpr ⟨far,Obligation.mem_names.mpr ⟨true,md⟩⟩,
        by change 9*r.val ≤ 9*r.val+d ∧ 9*r.val+d < 9*r.val+9; omega⟩
    simp only [Obligation.guard,Finset.mem_insert,Finset.mem_singleton] at row
    rcases row with rfl | rfl | rfl
    · exact (consistent ⟨(a,true),selected,mark⟩).elim
    · exact assign 4 (by decide) mark
    · exact assign 5 (by decide) mark
  choose neighbor mem lower upper using assigned
  let inj := fun r : ↥(Obligation.sourceRoots f) => (⟨neighbor r,mem r⟩ : ↥((Obligation.names plan).erase a))
  have unique : Function.Injective inj := by
    intro r s same
    have eq : neighbor r = neighbor s := congrArg Subtype.val same
    apply Subtype.ext
    have r1 := lower r
    have r2 := upper r
    have s1 := lower s
    have s2 := upper s
    omega
  have count := Fintype.card_le_of_injective inj unique
  simp only [Fintype.card_coe, Finset.card_erase_of_mem named] at count
  have counted := Finset.card_pos.mpr ⟨a,named⟩
  omega

theorem log_fixed (f : Key) (rows : CNF Nat) (shape : Obligation.keyOf rows = split f)
    (many : 6 ≤ (Obligation.sourceRoots f).card) :
    Obligation.findRepair rows (Obligation.logCap rows) = none := by
  have maxCap : Obligation.logCap rows ≤ (Obligation.sourceRoots f).card := by
    have pow := Obligation.logCap_power_bound rows
    rw [shape,same_names,← Obligation.reinforced_vars] at pow
    have above := Obligation.reinforced_names_bound f
    have exp := Obligation.width_vs_power _ many
    by_contra tooLarge
    have larger : (Obligation.sourceRoots f).card + 1 ≤ Obligation.logCap rows := by omega
    have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) larger
    omega
  cases found : Obligation.findRepair rows (Obligation.logCap rows) with
  | none => rfl
  | some plan =>
    obtain ⟨nonempty,consistent,safe,active,small⟩ := Obligation.findRepair_sound found
    rw [shape] at active safe
    have force := repair_lower f nonempty active consistent safe
    have count : (Obligation.names plan).card ≤ plan.card := Finset.card_image_le
    omega

end CanonicalResidual.SplitSigns

#print axioms CanonicalResidual.SplitSigns.split_sat
#print axioms CanonicalResidual.SplitSigns.eliminate_fixed
#print axioms CanonicalResidual.SplitSigns.phase_fixed
#print axioms CanonicalResidual.SplitSigns.log_fixed
