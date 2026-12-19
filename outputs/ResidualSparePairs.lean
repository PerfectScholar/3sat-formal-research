import ResidualPhaseBarrier
import ResidualSeedBarrier

/-! Three disjoint broadcast pairs already present in the two anchor
grids obstruct the two-phase projection rule. -/
namespace CanonicalResidual.Phase.Spares

open Cslib.Logic.PL Finset GridBarrier

def lo (i : Fin 3) : Nat := i.val+2
def hi (i : Fin 3) : Nat := i.val+11

def extraFor (f : Key) (i : Fin 3) : Key :=
  ((vars (Obligation.reinforced f)).filter fun v => v ≠ lo i ∧ v ≠ hi i).biUnion fun v =>
    {busRow (lo i) (hi i) v true,busRow (lo i) (hi i) v false}

def sparePairs (f : Key) : Key :=
  Obligation.reinforced f ∪ (Finset.univ : Finset (Fin 3)).biUnion (extraFor f)

private theorem lift_name (f : Key) {v : Nat} (small : v < 18) :
    v ∈ vars (Obligation.reinforced f) := by
  rw [Obligation.reinforced_vars]
  exact Separator.range_in_base f (Finset.mem_range.mpr small)

private theorem source_included (f : Key) : Obligation.reinforced f ⊆ sparePairs f :=
  Finset.subset_union_left

theorem same_names (f : Key) : vars (sparePairs f) = vars (Obligation.reinforced f) := by
  apply Finset.Subset.antisymm _ (Separator.vars_mono (source_included f))
  intro v used
  obtain ⟨r,present,phase,lit⟩ := mem_vars.mp used
  rcases Finset.mem_union.mp present with old | spare
  · exact mem_vars.mpr ⟨r,old,phase,lit⟩
  obtain ⟨i,_,hr⟩ := Finset.mem_biUnion.mp spare
  obtain ⟨w,hw,row⟩ := Finset.mem_biUnion.mp hr
  have bounds := i.isLt
  have classify : ∃ s, r = busRow (lo i) (hi i) w s := by
    rcases Finset.mem_insert.mp row with same | last
    · exact ⟨true,same⟩
    · exact ⟨false,Finset.mem_singleton.mp last⟩
  obtain ⟨s,rfl⟩ := classify
  simp only [busRow,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at lit
  rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact lift_name f (by unfold lo; omega)
  · exact lift_name f (by unfold hi; omega)
  · exact (Finset.mem_filter.mp hw).1

theorem has_broadcast (f : Key) (i : Fin 3) : Broadcast (sparePairs f) (lo i) (hi i) := by
  have bounds := i.isLt
  refine ⟨by unfold lo hi; omega,?_,?_,?_⟩
  · rw [same_names]; exact lift_name f (by unfold lo; omega)
  · rw [same_names]; exact lift_name f (by unfold hi; omega)
  · intro v used low high s
    have present := same_names f ▸ used
    apply Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩)
    apply Finset.mem_biUnion.mpr
    exact ⟨v,Finset.mem_filter.mpr ⟨present,low,high⟩,by cases s <;> simp⟩

private theorem intact_pair (S : Finset Nat) (small : S.card ≤ 2) :
    ∃ i : Fin 3, lo i ∉ S ∧ hi i ∉ S := by
  classical
  by_contra none
  have touched (i : Fin 3) : ∃ v : ↥S, v.val = lo i ∨ v.val = hi i := by
    by_cases first : lo i ∈ S
    · exact ⟨⟨lo i,first⟩,Or.inl rfl⟩
    · by_cases second : hi i ∈ S
      · exact ⟨⟨hi i,second⟩,Or.inr rfl⟩
      · exact (none ⟨i,first,second⟩).elim
  choose pick shape using touched
  have unique : Function.Injective pick := by
    intro i j same
    have eq := congrArg Subtype.val same
    have bi := i.isLt
    have bj := j.isLt
    apply Fin.ext
    rcases shape i with x | x <;> rcases shape j with y | y
    all_goals simp only [lo,hi] at x y; omega
  have count := Fintype.card_le_of_injective pick unique
  simp only [Fintype.card_fin,Fintype.card_coe] at count
  omega

theorem seed_rows (f : Key) (width : ∀ r ∈ f, r.card = 3) :
    ∀ r ∈ Separator.seed f, r.card = 3 := by
  intro r used
  rcases Finset.mem_union.mp used with relabeled | marker
  · obtain ⟨c,hc,rfl⟩ := mem_rename.mp relabeled
    simpa using width c hc
  · obtain rfl := Finset.mem_singleton.mp marker
    decide

private theorem no_cover (f : Key) (width : ∀ c ∈ f, c.card = 3) (i : Fin 3) :
    ∀ r ∈ sparePairs f, ¬ r ⊆ ({(lo i,true),(hi i,true)} : Row) := by
  intro r present included
  have targetSmall : ({(lo i,true),(hi i,true)} : Row).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have upper := (Finset.card_le_card included).trans targetSmall
  have bounds := i.isLt
  have zeroGone : (0,true) ∉ ({(lo i,true),(hi i,true)} : Row) := by
    have a : lo i ≠ 0 := by unfold lo; omega
    have b : hi i ≠ 0 := by unfold hi; omega
    simp [Ne.symm a,Ne.symm b]
  rcases Finset.mem_union.mp present with inherited | spare
  · rcases Finset.mem_union.mp inherited with old | extra
    · rcases Finset.mem_union.mp old with core | positive
      · have three := paddedOf_rows balancedShape (Separator.seed f) (seed_rows f width) r core
        omega
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp positive
        exact zeroGone (included (by simp [Separator.link]))
    · rcases Finset.mem_union.mp extra with negative | guards
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp negative
        exact zeroGone (included (by simp [Obligation.negativeLink]))
      · obtain ⟨root,used,listed⟩ := Finset.mem_biUnion.mp guards
        have large := Obligation.sourceRoots_ge used
        have wide : hi i < shift root 4 := by unfold hi; change i.val+11 < 9*root+4; omega
        have earlier : lo i < hi i := by unfold lo hi; omega
        have absent : (shift root 4,true) ∉ ({(lo i,true),(hi i,true)} : Row) :=
          by simp [ne_of_gt wide,ne_of_gt (earlier.trans wide)]
        rcases Finset.mem_insert.mp listed with rfl | last
        · exact absent (included (by simp [Obligation.guard]))
        · obtain rfl := Finset.mem_singleton.mp last
          exact absent (included (by simp [Obligation.guard]))
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp spare
    obtain ⟨v,hv,row⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨_,va,vb⟩ := Finset.mem_filter.mp hv
    have ab : lo j ≠ hi j := by unfold lo hi; omega
    have every (s : Bool) : (busRow (lo j) (hi j) v s).card = 3 := by
      have first : (lo j,true) ∉ ({(hi j,true),(v,s)} : Row) := by
        simp [ab,Ne.symm va]
      have second : (hi j,true) ∉ ({(v,s)} : Row) := by simp [Ne.symm vb]
      simp only [busRow,Finset.card_insert_of_notMem first,Finset.card_insert_of_notMem second,
        Finset.card_singleton,Nat.reduceAdd]
    rcases Finset.mem_insert.mp row with rfl | last
    · have three := every true; omega
    · obtain rfl := Finset.mem_singleton.mp last
      have three := every false; omega

theorem plan_info {f : Key} {plan : Row} (listed : plan ∈ plans f) :
    plan.Nonempty ∧ Obligation.names plan ⊆ vars f ∧ (Obligation.names plan).card ≤ 2 := by
  unfold plans at listed
  rcases List.mem_append.mp listed with single | pair
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp single
    have used := literal_mem.mp hl
    simpa [Obligation.names] using used
  · obtain ⟨l,hl,listed⟩ := List.mem_flatMap.mp pair
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp listed
    have left := literal_mem.mp hl
    have right := literal_mem.mp hr
    have size : ({l.1,r.1} : Finset Nat).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    simpa [Obligation.names,Finset.insert_subset_iff,Finset.singleton_subset_iff,left,right] using size

theorem sparePairs_fixed (f : Key) (width : ∀ r ∈ f, r.card = 3) {cap : Nat} (small : cap < 15) :
    first cap (sparePairs f) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro plan listed
  obtain ⟨nonempty,active,limit⟩ := plan_info listed
  obtain ⟨i,low,high⟩ := intact_pair _ limit
  have names : 18 ≤ (vars (sparePairs f)).card := by
    rw [same_names,Obligation.reinforced_vars]
    simpa using Finset.card_le_card (Separator.range_in_base f)
  have included : vars (sparePairs f) ⊆ (vars (sparePairs f) \ Obligation.names plan) ∪
      Obligation.names plan := by
    intro v used
    by_cases set : v ∈ Obligation.names plan
    · exact Finset.mem_union_right _ set
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨used,set⟩)
  have both := (Finset.card_le_card included).trans (Finset.card_union_le _ _)
  have large : max 2 (cap+1) < (vars (sparePairs f) \ Obligation.names plan).card := by
    apply max_lt <;> omega
  exact intact_broadcast_blocks_phase (has_broadcast f i) low high large nonempty active (no_cover f width i)

def anchorModel (v : Nat) : Bool := !(gridAssignment false (v % 9))

def recode (a : Nat → Bool) (v : Nat) : Bool :=
  if v < 18 then anchorModel v else a v

private theorem lo_model (a : Nat → Bool) (i : Fin 3) : recode a (lo i) = true := by
  have fixed : ∀ i, anchorModel (lo i) = true := by decide
  have small : lo i < 18 := by unfold lo; omega
  simp only [recode,ite_eq_left small,fixed]

private theorem model_balanced : Holds (fun v => !(gridAssignment false v)) balancedRows := by
  unfold Holds
  decide

theorem recode_base (f : Key) {a : Nat → Bool}
    (old : Holds a (Separator.base f)) : Holds (recode a) (Separator.base f) := by
  intro row present
  rcases Finset.mem_union.mp present with seedRow | tiles
  · obtain ⟨s,hs,rfl⟩ := mem_rename.mp seedRow
    rcases Finset.mem_union.mp hs with original | anchor
    · obtain ⟨r,hr,rfl⟩ := mem_rename.mp original
      obtain ⟨l,lit,value⟩ := old _ present
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp lit
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hj
      have notAnchor : ¬ (litMap scale (litMap Separator.offsetRoot w)).1 < 18 := by
        change ¬ 9*(w.1+2) < 18
        omega
      exact ⟨_,lit,by simpa only [recode,ite_eq_right notAnchor] using value⟩
    · obtain rfl := Finset.mem_singleton.mp anchor
      exact ⟨(0,true),(mem_mapped_lit scale 0 true).mpr (by decide),by rfl⟩
  · obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp tiles
    by_cases nearby : r < 2
    · obtain ⟨s,hs,rfl⟩ := mem_rename.mp hr
      obtain ⟨l,hl,value⟩ := model_balanced s hs
      have size := (balancedShape.rowInfo s hs).2 l hl
      have close : (litMap (shift r) l).1 < 18 := by change 9*r+l.1 < 18; omega
      have idx : (litMap (shift r) l).1 % 9 = l.1 := by change (9*r+l.1)%9 = l.1; omega
      refine ⟨litMap (shift r) l,Finset.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
      change recode a (litMap (shift r) l).1 = l.2
      simpa only [recode,ite_eq_left close,anchorModel,idx] using value
    · obtain ⟨l,hl,value⟩ := old row present
      have lower := ((grid_row_info hr).2 l hl).1
      have outside : ¬ l.1 < 18 := by omega
      exact ⟨l,hl,by simpa only [recode,ite_eq_right outside] using value⟩

theorem guard_partner (f : Key) {a : Nat → Bool}
    (old : Holds a (Obligation.reinforced f)) {r : Nat} (root : r ∈ Obligation.sourceRoots f) :
    a (shift r 4) = true ∨ a (shift r 5) = true := by
  have name : 0 ∈ vars (Separator.base f) := Separator.range_in_base f (by decide)
  have row : Separator.link 0 ∈ Obligation.reinforced f :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0,name,rfl⟩))
  obtain ⟨k,hk,hit⟩ := old _ row
  have active : ∃ b : Nat, (b = 0 ∨ b = 9) ∧ a b = true := by
    simp only [Separator.link,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨0,Or.inl rfl,hit⟩
    · exact ⟨9,Or.inr rfl,hit⟩
    · exact ⟨0,Or.inl rfl,hit⟩
  obtain ⟨b,side,yes⟩ := active
  have guard : Obligation.guard b r ∈ Obligation.reinforced f := by
    apply Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,root,?_⟩))
    rcases side with rfl | rfl <;> simp
  obtain ⟨v,hv,value⟩ := old _ guard
  simp only [Obligation.guard,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · change a b = false at value
    simp [yes] at value
  · exact Or.inl value
  · exact Or.inr value

theorem sparePairs_sat (f : Key) : Sat (sparePairs f) ↔ Sat f := by
  constructor
  · rintro ⟨a,model⟩
    exact (Obligation.reinforced_sat f).mp ⟨a,fun r hr => model r (source_included f hr)⟩
  · intro yes
    obtain ⟨a,old⟩ := (Obligation.reinforced_sat f).mpr yes
    refine ⟨recode a,?_⟩
    intro row present
    rcases Finset.mem_union.mp present with original | buses
    · rcases Finset.mem_union.mp original with anchored | plus
      · rcases Finset.mem_union.mp anchored with base | links
        · exact recode_base f (fun r hr => old r (Finset.mem_union_left _ (Finset.mem_union_left _ hr))) row base
        · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp links
          exact ⟨(0,true),by simp [Separator.link],by rfl⟩
      · rcases Finset.mem_union.mp plus with neg | guards
        · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp neg
          exact ⟨(0,true),by simp [Obligation.negativeLink],by rfl⟩
        · obtain ⟨r,root,listed⟩ := Finset.mem_biUnion.mp guards
          have rep : ∃ b, row = Obligation.guard b r := by
            rcases Finset.mem_insert.mp listed with first | last
            · exact ⟨0,first⟩
            · exact ⟨9,Finset.mem_singleton.mp last⟩
          obtain ⟨b,rfl⟩ := rep
          have far4 : ¬ shift r 4 < 18 := by change ¬ 9*r+4 < 18; have := Obligation.sourceRoots_ge root; omega
          have far5 : ¬ shift r 5 < 18 := by change ¬ 9*r+5 < 18; have := Obligation.sourceRoots_ge root; omega
          rcases guard_partner f old root with left | right
          · exact ⟨(shift r 4,true),by simp [Obligation.guard],by simpa only [recode,ite_eq_right far4] using left⟩
          · exact ⟨(shift r 5,true),by simp [Obligation.guard],by simpa only [recode,ite_eq_right far5] using right⟩
    · obtain ⟨i,_,inBus⟩ := Finset.mem_biUnion.mp buses
      obtain ⟨v,_,selected⟩ := Finset.mem_biUnion.mp inBus
      rcases Finset.mem_insert.mp selected with rfl | last
      · exact ⟨(lo i,true),by simp [busRow],lo_model a i⟩
      · obtain rfl := Finset.mem_singleton.mp last
        exact ⟨(lo i,true),by simp [busRow],lo_model a i⟩

theorem sparePairs_no_matching (f : Key) (assigned : Finset Nat)
    (active : assigned ⊆ vars (sparePairs f)) (nonempty : assigned.Nonempty) :
    ¬ ∃ select, Matches (sparePairs f) assigned select := by
  rintro ⟨select,good⟩
  exact Obligation.reinforced_no_matching f assigned (same_names f ▸ active) nonempty
    ⟨select,matches_of_subset (source_included f) good⟩

theorem safe_reinforced {f : Key} {plan : Row} (safe : Obligation.Safe (sparePairs f) plan) :
    Obligation.Safe (Obligation.reinforced f) plan := by
  intro row present
  obtain ⟨original,l,hl,set⟩ := mem_touched.mp present
  exact safe row (mem_touched.mpr ⟨source_included f original,l,hl,set⟩)

theorem sparePairs_cut_fixed (f : Key) {cap : Nat} (small : cap < 17)
    {fence inside : Finset Nat} (one : fence.card ≤ 1) :
    Separator.cutCheck cap (sparePairs f) fence inside = false := by
  by_contra wrong
  have pass : Separator.cutCheck cap (sparePairs f) fence inside = true := by
    cases h : Separator.cutCheck cap (sparePairs f) fence inside <;> simp_all
  obtain ⟨more,active,apart,bound,boundary,witness⟩ := Separator.cutCheck_iff.mp pass
  have touches : touched (Obligation.reinforced f) inside ⊆ touched (sparePairs f) inside := by
    intro r seen
    obtain ⟨hr,l,hl,used⟩ := mem_touched.mp seen
    exact mem_touched.mpr ⟨source_included f hr,l,hl,used⟩
  have inherited : Separator.cutCheck cap (Obligation.reinforced f) fence inside = true :=
    Separator.cutCheck_iff.mpr ⟨more,same_names f ▸ active,apart,bound,(Separator.vars_mono touches).trans boundary,
      fun bits valid => by
        obtain ⟨b,hb,good⟩ := witness bits valid
        exact ⟨b,hb,fun r seen => good r (touches seen)⟩⟩
  rw [Obligation.reinforced_cut_fixed f small one] at inherited
  contradiction

private theorem crosses {row : Row} {x y : Literal Nat}
    (left : x ∈ row) (right : y ∈ row) (gap : x.1+9 ≤ y.1) (root : Nat) :
    ¬ ∀ l ∈ row, 9*root ≤ l.1 ∧ l.1 < 9*root+9 := by
  intro inRange
  have low := (inRange _ left).1
  have high := (inRange _ right).2
  omega

theorem sparePairs_eliminate_fixed (f : Key) (width : ∀ row ∈ f, row.card = 3) :
    pickEliminate (sparePairs f) = none := by
  let added := (Separator.links (Separator.base f) ∪
    (Obligation.negativeLinks f ∪ Obligation.guards f)) ∪
      (Finset.univ : Finset (Fin 3)).biUnion (extraFor f)
  have compose : sparePairs f = Separator.base f ∪ added := by
    simp [sparePairs,Obligation.reinforced,Separator.anchored,added,Finset.union_assoc]
  have scope : ∀ row ∈ Separator.seed f, ∀ v : Nat, ¬ row ⊆ ({(v,true),(v,false)} : Row) := by
    intro r hr v sub
    have three := seed_rows f width r hr
    have count := Finset.card_le_card sub
    simp at count
    omega
  have spans : ∀ row ∈ added, ∀ r : Nat, ¬ ∀ l ∈ row, 9*r ≤ l.1 ∧ l.1 < 9*r+9 := by
    intro row present r
    rcases Finset.mem_union.mp present with old | spare
    · rcases Finset.mem_union.mp old with positive | remainder
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp positive
        exact crosses (x := (0,true)) (y := (9,true)) (by simp [Separator.link])
          (by simp [Separator.link]) (by decide) r
      · rcases Finset.mem_union.mp remainder with negative | guards
        · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp negative
          exact crosses (x := (0,true)) (y := (9,true)) (by simp [Obligation.negativeLink])
            (by simp [Obligation.negativeLink]) (by decide) r
        · obtain ⟨s,hs,hc⟩ := Finset.mem_biUnion.mp guards
          have large := Obligation.sourceRoots_ge hs
          have gap (v : Nat) (small : v ≤ 9) : v+9 ≤ shift s 4 := by change v+9 ≤ 9*s+4; omega
          rcases Finset.mem_insert.mp hc with rfl | last
          · exact crosses (x := (0,false)) (y := (shift s 4,true)) (by simp [Obligation.guard])
              (by simp [Obligation.guard]) (gap 0 (by decide)) r
          · obtain rfl := Finset.mem_singleton.mp last
            exact crosses (x := (9,false)) (y := (shift s 4,true)) (by simp [Obligation.guard])
              (by simp [Obligation.guard]) (gap 9 (by decide)) r
    · obtain ⟨i,_,hh⟩ := Finset.mem_biUnion.mp spare
      obtain ⟨v,_,hrow⟩ := Finset.mem_biUnion.mp hh
      have gap : lo i + 9 ≤ hi i := by unfold lo hi; omega
      rcases Finset.mem_insert.mp hrow with rfl | last
      · exact crosses (x := (lo i,true)) (y := (hi i,true)) (by simp [busRow])
          (by simp [busRow]) gap r
      · obtain rfl := Finset.mem_singleton.mp last
        exact crosses (x := (lo i,true)) (y := (hi i,true)) (by simp [busRow])
          (by simp [busRow]) gap r
  apply pickEliminate_none
  intro v used test
  have active : v ∈ vars (Separator.base f) := by simpa only [same_names,Obligation.reinforced_vars] using used
  obtain ⟨row,present,size⟩ :=
    paddedOf_blocked_with balancedShape (Separator.seed f) added scope spans v active
  have bound := test.2 row (compose.symm ▸ present)
  omega

end CanonicalResidual.Phase.Spares

#print axioms CanonicalResidual.Phase.Spares.sparePairs_fixed
#print axioms CanonicalResidual.Phase.Spares.sparePairs_sat
#print axioms CanonicalResidual.Phase.Spares.sparePairs_eliminate_fixed
#print axioms CanonicalResidual.Phase.Spares.sparePairs_cut_fixed
