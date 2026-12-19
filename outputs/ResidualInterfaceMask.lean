import ResidualInterfaceSchedule
import ResidualTripleBridgeNative

/-! Redundant negative crossings block every split certified by positive plans. -/
namespace CanonicalResidual.InterfaceSplit

open Finset Cslib.Logic.PL Phase CoverageJoin

def negativeRow (a b v : Nat) : Row := {(a,false),(b,false),(v,false)}

def mask (f : Key) (a b : Nat) : Key := f ∪ (vars f).image (negativeRow a b)

theorem mask_vars (f : Key) {a b : Nat} (aLive : a ∈ vars f) (bLive : b ∈ vars f) : vars (mask f a b) = vars f := by
  rw [mask,vars_union,Finset.union_eq_left]
  intro v seen
  obtain ⟨r,hr,s,hl⟩ := mem_vars.mp seen
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hr
  simp only [negativeRow,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hl
  rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact aLive
  · exact bLive
  · exact hw

theorem mask_model {f : Key} {a b : Nat} {x : Nat → Bool} (model : Holds x f) (value : x a = false) :
    Holds x (mask f a b) := by
  intro row seen
  rcases Finset.mem_union.mp seen with old | added
  · exact model row old
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp added
    exact ⟨(a,false),by simp [negativeRow],value⟩

private theorem plan_positive {f : Key} {l : Literal Nat} (placed : l ∈ SignedPlan.plan f) : l.2 = true := by
  obtain ⟨s,p,_,first | last⟩ := SignedPlan.mem_plan.mp placed
  · exact congrArg Prod.snd first
  · exact congrArg Prod.snd last

theorem mask_no_trial (cap : Nat) (f : Key) {a b : Nat} (aLive : a ∈ vars f) (bLive : b ∈ vars f)
    (L : Finset Nat) : trial cap (mask f a b) L = none := by
  let full := mask f a b
  let R := vars full \ L
  let F := localKey full L
  let G := localKey full R
  cases checked : trial cap full L with
  | none => rfl
  | some pair =>
    obtain ⟨g,h⟩ := pair
    obtain ⟨cover,first,last⟩ := trial_certs checked
    have liveL := Finset.card_pos.mp (Nat.zero_lt_of_lt (Phase.check_sound first).2)
    have liveR := Finset.card_pos.mp (Nat.zero_lt_of_lt (Phase.check_sound last).2)
    have lSub : vars F ⊆ L := local_vars _ _
    have rSub : vars G ⊆ R := local_vars _ _
    have hNames : vars full = vars f := mask_vars f aLive bLive
    obtain ⟨v,vLive,separate⟩ : ∃ v ∈ vars f, (a ∈ L ∧ v ∉ L) ∨ (a ∉ L ∧ v ∈ L) := by
      by_cases here : a ∈ L
      · obtain ⟨v,active⟩ := liveR
        obtain ⟨vs,out⟩ := Finset.mem_sdiff.mp (rSub active)
        exact ⟨v,hNames ▸ vs,Or.inl ⟨here,out⟩⟩
      · obtain ⟨v,active⟩ := liveL
        exact ⟨v,hNames ▸ BatchSeparators.active_mono (Finset.filter_subset _ _) active,Or.inr ⟨here,lSub active⟩⟩
    let row := negativeRow a b v
    have namedA : a ∈ Obligation.names row := Obligation.mem_names.mpr ⟨false,by simp [row,negativeRow]⟩
    have namedV : v ∈ Obligation.names row := Obligation.mem_names.mpr ⟨false,by simp [row,negativeRow]⟩
    have left : row ∉ F := by
      intro included
      have sub := (Finset.mem_filter.mp included).2
      exact separate.elim (fun h => h.2 (sub namedV)) (fun h => h.1 (sub namedA))
    have right : row ∉ G := by
      intro included
      have sub := (Finset.mem_filter.mp included).2
      exact separate.elim (fun h => (Finset.mem_sdiff.mp (sub namedA)).2 h.1)
        (fun h => (Finset.mem_sdiff.mp (sub namedV)).2 h.2)
    have occurs : row ∈ full := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,vLive,rfl⟩)
    have across : row ∈ full \ (F ∪ G) := Finset.mem_sdiff.mpr
      ⟨occurs,fun both => (Finset.mem_union.mp both).elim left right⟩
    apply (cover row across (Finset.disjoint_left.mpr ?_)).elim
    intro l old marked
    have negative : l.2 = false := by
      simp only [row,negativeRow,Finset.mem_insert,Finset.mem_singleton] at old
      rcases old with rfl | rfl | rfl <;> rfl
    have positive := (Finset.mem_union.mp marked).elim plan_positive plan_positive
    rw [negative] at positive
    contradiction

theorem mask_no_choice (cap : Nat) (f : Key) {a b : Nat} (aLive : a ∈ vars f) (bLive : b ∈ vars f) :
    choose cap (mask f a b) = none := by
  apply List.findSome?_eq_none_iff.mpr
  rintro ⟨s,x,y⟩ _
  exact mask_no_trial cap f aLive bLive _

theorem bus_mask_iff (f : Key) (a b x y v : Nat) (s : Bool) :
    busRow x y v s ∈ mask f a b ↔ busRow x y v s ∈ f := by
  constructor
  · intro seen
    rcases Finset.mem_union.mp seen with original | added
    · exact original
    · obtain ⟨w,_,eq⟩ := Finset.mem_image.mp added
      have used : (x,true) ∈ negativeRow a b w := eq.symm ▸ (by simp [busRow])
      simp [negativeRow] at used
  · exact Finset.mem_union_left _

theorem mask_coverage (f : Key) {a b : Nat} (aLive : a ∈ vars f) (bLive : b ∈ vars f)
    (empty : (∀ p ∈ TailCoverage.pairs f, TailCoverage.query (TailCoverage.cap f) f p = none) ∧
      ∀ s, SignedPlan.edges f s = ∅) :
    let full := mask f a b
    (∀ p ∈ TailCoverage.pairs full, TailCoverage.query (TailCoverage.cap full) full p = none) ∧
      ∀ s, SignedPlan.edges full s = ∅ := by
  let full := mask f a b
  have names : vars full = vars f := mask_vars f aLive bLive
  have miss (p : Nat × Nat) : TailCoverage.missing full p = TailCoverage.missing f p := by
    unfold TailCoverage.missing
    simp only [names,bus_mask_iff,full]
  constructor
  · intro p used
    change p ∈ TailCoverage.pairs full at used
    have here : p ∈ TailCoverage.pairs f := by
      unfold TailCoverage.pairs at used ⊢
      rw [names] at used
      exact used
    have out := empty.1 p here
    change TailCoverage.query (TailCoverage.cap full) full p = none
    unfold TailCoverage.query at out ⊢
    rw [miss,show TailCoverage.cap full = TailCoverage.cap f by rw [TailCoverage.cap,TailCoverage.cap,names]]
    by_cases small : (TailCoverage.missing f p).card ≤ TailCoverage.cap f
    · simp [small] at out
    · simp [small]
  · intro s
    have eq : SignedPlan.edges full s = SignedPlan.edges f s := by
      ext p
      simp only [SignedPlan.edge_spec,SignedBroadcast,names,full,bus_mask_iff]
    exact eq.trans (empty.2 s)

theorem anchor_live (f : Key) {n : Nat} (small : n < 18) : even n ∈ vars (triple (SplitSigns.split f)) := by
  rw [vars_triple_sides,vars_rename]
  exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_,split_live f small,rfl⟩)

theorem triple_mask_sat (f : Key) : Sat (mask (triple (SplitSigns.split f)) 2 4) ↔ Sat f := by
  constructor
  · rintro ⟨x,model⟩
    exact (triple_sat f).mp ⟨x,fun r hr => model r (Finset.mem_union_left _ hr)⟩
  · intro input
    obtain ⟨x,model,phase⟩ := split_at_phase f input
    have row : ({(0,false),(1,false),(2,false)} : Row) ∈ SplitSigns.split f := by
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      have root : 0 ∈ vars (Separator.seed f) := mem_vars.mpr ⟨Separator.seedRow,
        Finset.mem_union_right _ (Finset.mem_singleton_self _),true,by decide⟩
      exact Finset.mem_biUnion.mpr ⟨0,root,by decide⟩
    obtain ⟨l,here,value⟩ := model _ row
    have anchor : x 1 = false := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at here
      rcases here with rfl | rfl | rfl
      · rw [phase (0,true) (by decide)] at value
        contradiction
      · exact value
      · rw [phase (2,true) (by decide)] at value
        contradiction
    let y := fun v : Nat => x (v/2)
    have tri : Holds y (triple (SplitSigns.split f)) := by
      intro r seen
      change r ∈ (joined (SplitSigns.split f) ∪ {bridgeTwo}) ∪ {bridgeThree} at seen
      rcases Finset.mem_union.mp seen with earlier | third
      · rcases Finset.mem_union.mp earlier with join | second
        · exact joined_holds model (phase (0,true) (by decide)) r join
        · obtain rfl := Finset.mem_singleton.mp second
          exact ⟨(4,true),by decide,phase (2,true) (by decide)⟩
      · obtain rfl := Finset.mem_singleton.mp third
        exact ⟨(6,true),by decide,phase (3,true) (by decide)⟩
    exact ⟨y,mask_model tri anchor⟩

end CanonicalResidual.InterfaceSplit

#print axioms CanonicalResidual.InterfaceSplit.mask_no_trial
#print axioms CanonicalResidual.InterfaceSplit.mask_coverage
#print axioms CanonicalResidual.InterfaceSplit.triple_mask_sat
