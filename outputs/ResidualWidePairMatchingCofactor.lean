import ResidualWidePairCapacityMatchingFrame
import ResidualWidePairBareSingleton
import ResidualLinearTwoPinCofactor

/-! Single assignment to a linear family of ternary supports produces
disjoint two-variable clauses. Complementary copies of a support may be
present, since opposite copies cannot both leave a binary clause. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit)
open LinearTwoPinMinimum (withoutNames without_support)

set_option maxHeartbeats 2250000

structure LinearlyPlaced (f : CNF Nat) : Prop where
  pure : Bare.Pure f
  overlap : ∀ r ∈ f,∀ s ∈ f,r ≠ s →
    (support r ∩ support s).card ≤ 1 ∨
      (support r = support s ∧ ∀ v b,(v,b) ∈ r → (v,!b) ∈ s)

theorem linearlyPlaced_of_linear {f : CNF Nat} (linear : HornPair.LinearThree f) : LinearlyPlaced f := by
  refine ⟨⟨fun r hr => (linear.1 r hr).1,?_⟩,fun r hr s hs diff => .inl (linear.2 r hr s hs diff)⟩
  intro r hr
  change (r.map Prod.fst).Nodup
  apply Twin.BinaryConsequences.nodup_of_full_card
  rw [List.length_map]
  exact (linear.1 r hr).2.trans (linear.1 r hr).1.symm

private structure View (f : CNF Nat) (v : Nat) (b : Bool) (q r : Clause Nat) : Prop where
  before : r ∈ f
  absent : (v,b) ∉ r
  exact_row : q = withoutNames r {v}
  names : support q = support r \ {v}
  no_repeat : (q.map Prod.fst).Nodup
  source_size : (support r).card = 3
  residual_size : (support q).card = q.length

private theorem view {f : CNF Nat} (pure : Bare.Pure f) {v : Nat} {b : Bool} {q : Clause Nat}
    (used : q ∈ f.restrict v b) : ∃ r,View f v b q r := by
  obtain ⟨r,hr,absent,rfl⟩ := CNF.mem_restrict.mp used
  have namesBefore : (r.map Prod.fst).Nodup := pure.separated r hr
  have equality : (r.filter (fun x => decide (x ≠ (v,!b)))) = withoutNames r {v} := by
    apply List.filter_congr
    rintro ⟨x,p⟩ occurs
    by_cases same : x = v
    · subst x
      have unlike : p ≠ b := fun eq => absent (eq ▸ occurs)
      cases p <;> cases b <;> simp_all
    · simp [same]
  have distinct : ((r.filter (fun x => decide (x ≠ (v,!b)))).map Prod.fst).Nodup :=
    (List.filter_sublist.map Prod.fst).nodup namesBefore
  refine ⟨r,hr,absent,equality,?_,distinct,?_,?_⟩
  · rw [equality]
    exact without_support r {v}
  · rw [support,List.toFinset_card_of_nodup namesBefore,List.length_map,pure.width r hr]
  · rw [support,List.toFinset_card_of_nodup distinct,List.length_map]

private theorem source_size_eq {f : CNF Nat} {v : Nat} {b : Bool} {q r : Clause Nat}
    (data : View f v b q r) :
    q.length + (support r ∩ {v}).card = 3 := by
  simpa only [← data.residual_size,data.names,data.source_size] using
    (Finset.card_sdiff_add_card_inter (support r) ({v} : Finset Nat))

private theorem pin_present_of_short {f : CNF Nat} {v : Nat} {b : Bool} {q r : Clause Nat}
    (data : View f v b q r) (short : q.length ≤ 2) : (v,!b) ∈ r := by
  have h := source_size_eq data
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (support r ∩ {v}).card by omega)
  obtain ⟨named,here⟩ := Finset.mem_inter.mp hx
  have hereV : v ∈ support r := (Finset.mem_singleton.mp here) ▸ named
  obtain ⟨⟨w,bit⟩,occurs,eq⟩ := support_mem.mp hereV
  change w = v at eq
  subst w
  have changes : bit ≠ b := fun eq => data.absent (eq ▸ occurs)
  cases bit <;> cases b <;> simp_all

private theorem pin_absent_of_wide {f : CNF Nat} {v : Nat} {b : Bool} {q r : Clause Nat}
    (data : View f v b q r) (wide : 2 < q.length) : v ∉ support r := by
  intro present
  have one : 0 < (support r ∩ {v}).card := Finset.card_pos.mpr ⟨v,by simp [present]⟩
  have eq := source_size_eq data
  omega

private theorem overlap_two_impossible {r s : Clause Nat} (one : (support r ∩ support s).card ≤ 1)
    {u v : Nat} (distinct : u ≠ v) (left : u ∈ support r ∩ support s) (right : v ∈ support r ∩ support s) :
    False := by
  have h := Finset.card_le_card (show ({u,v} : Finset Nat) ⊆ support r ∩ support s from
    fun x seen => (Finset.mem_insert.mp seen).elim (fun eq => eq.symm ▸ left)
      (fun mem => (Finset.mem_singleton.mp mem).symm ▸ right))
  rw [Finset.card_pair distinct] at h
  omega

theorem singleton_frame_shape {f : CNF Nat} (geometry : LinearlyPlaced f) (v : Nat) (b : Bool) :
    Shape (base (f.restrict v b)) := by
  constructor
  · intro q seen
    obtain ⟨kept,short⟩ := List.mem_filter.mp seen
    obtain ⟨r,data⟩ := view geometry.pure kept
    have eq := source_size_eq data
    have bound := (Finset.card_le_card (Finset.inter_subset_right : support r ∩ {v} ⊆ {v})).trans_eq
      (Finset.card_singleton v)
    have two : q.length = 2 := by
      have atMost : q.length ≤ 2 := of_decide_eq_true short
      omega
    obtain ⟨a,d,rfl⟩ := List.length_eq_two.mp two
    have unique := data.no_repeat
    exact ⟨a,d,rfl,by simpa using unique⟩
  · intro q hq p hp apart
    obtain ⟨keptQ,shortQ⟩ := List.mem_filter.mp hq
    obtain ⟨keptP,shortP⟩ := List.mem_filter.mp hp
    obtain ⟨r,dr⟩ := view geometry.pure keptQ
    obtain ⟨s,ds⟩ := view geometry.pure keptP
    have beforeApart : r ≠ s := fun eq => apart (dr.exact_row.trans (eq ▸ ds.exact_row.symm))
    have rPin := pin_present_of_short dr (of_decide_eq_true shortQ)
    have sPin := pin_present_of_short ds (of_decide_eq_true shortP)
    apply Finset.disjoint_left.mpr
    intro w inQ inP
    have rNames := Finset.mem_sdiff.mp (dr.names ▸ inQ)
    have sNames := Finset.mem_sdiff.mp (ds.names ▸ inP)
    have unequal : w ≠ v := fun eq => rNames.2 (Finset.mem_singleton.mpr eq)
    rcases geometry.overlap r dr.before s ds.before beforeApart with linear | ⟨_,opposite⟩
    · have pinIn : v ∈ support r ∩ support s := Finset.mem_inter.mpr
        ⟨support_mem.mpr ⟨(v,!b),rPin,rfl⟩,support_mem.mpr ⟨(v,!b),sPin,rfl⟩⟩
      exact overlap_two_impossible linear unequal (Finset.mem_inter.mpr ⟨rNames.1,sNames.1⟩) pinIn
    · exact ds.absent (by simpa using opposite v (!b) rPin)

theorem singleton_frame_menus {f : CNF Nat} (geometry : LinearlyPlaced f) (v : Nat) (b : Bool) :
    Menus (wideRows (f.restrict v b)) (classOf (base (f.restrict v b))) := by
  let t := base (f.restrict v b)
  let cls := classOf t
  have shape : Shape t := singleton_frame_shape geometry v b
  constructor
  · intro q seen
    obtain ⟨kept,wide⟩ := List.mem_filter.mp seen
    obtain ⟨r,data⟩ := view geometry.pure kept
    have count := source_size_eq data
    have more : 2 < q.length := of_decide_eq_true wide
    omega
  · intro q seen
    obtain ⟨kept,wide⟩ := List.mem_filter.mp seen
    obtain ⟨r,data⟩ := view geometry.pure kept
    have big : 2 < q.length := of_decide_eq_true wide
    have absent := pin_absent_of_wide data big
    have distinct (a d : Lit) (ha : a ∈ q) (hd : d ∈ q) (names : a.1 ≠ d.1) :
        cls a.1 ≠ cls d.1 := by
      intro same
      rcases (classOf_exact shape a.1 d.1).mp same with eq | ⟨p,hp,pa,pd⟩
      · exact names eq
      · obtain ⟨retained,short⟩ := List.mem_filter.mp hp
        obtain ⟨s,ds⟩ := view geometry.pure retained
        have pin := pin_present_of_short ds (of_decide_eq_true short)
        have pinS : v ∈ support s := support_mem.mpr ⟨(v,!b),pin,rfl⟩
        have different : r ≠ s := fun eq => absent (eq ▸ pinS)
        rcases geometry.overlap r data.before s ds.before different with linear | ⟨sameSupport,_⟩
        · have atR {l : Lit} (hl : l ∈ q) : l.1 ∈ support r :=
            (Finset.mem_sdiff.mp (data.names ▸ support_mem.mpr ⟨l,hl,rfl⟩)).1
          have atS {x : Nat} (hx : x ∈ support p) : x ∈ support s :=
            (Finset.mem_sdiff.mp (ds.names ▸ hx)).1
          exact overlap_two_impossible linear names (Finset.mem_inter.mpr ⟨atR ha,atS pa⟩)
            (Finset.mem_inter.mpr ⟨atR hd,atS pd⟩)
        · exact absent (sameSupport ▸ pinS)
    have eq := source_size_eq data
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (show q.length = 3 by omega)
    have keys : (x.1 ≠ y.1 ∧ x.1 ≠ z.1) ∧ y.1 ≠ z.1 := by
      simpa only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
        List.nodup_nil,or_false,not_false_eq_true,and_true,not_or] using data.no_repeat
    change [cls x.1,cls y.1,cls z.1].Nodup
    simp [distinct x y (by simp) (by simp) keys.1.1,
      distinct x z (by simp) (by simp) keys.1.2,distinct y z (by simp) (by simp) keys.2]

theorem singleton_declines_iff {f : CNF Nat} (geometry : LinearlyPlaced f) (v : Nat) (b : Bool) :
    inspect (f.restrict v b) = none ↔ Obstruction (base (f.restrict v b)) (wideRows (f.restrict v b)) :=
  inspect_declines_iff (singleton_frame_shape geometry v b) (singleton_frame_menus geometry v b)

theorem finish_unchanged_iff_obstructions {f : CNF Nat} (geometry : LinearlyPlaced f) :
    IndexedProbing.Closure.finish f = (true,none,f) ↔
      Bare.OppositeWedge f ∧ ∀ l : Lit,l.1 ∈ f.vars →
        let g := f.restrict l.1 (!l.2)
        Obstruction (base g) (wideRows g) := by
  rw [Bare.finish_unchanged_iff_cofactors geometry.pure]
  simp only [singleton_declines_iff geometry]

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame

