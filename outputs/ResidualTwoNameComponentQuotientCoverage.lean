import ResidualTwoNameComponentQuotient
import ResidualSemanticSupportPrivateWitnessFusionFamilyDoubledModel

namespace CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient

open Cslib.Logic.PL
open GuardComponents (Block Query outsideNames splitRows splitComponents)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell merge touches resources components components_perm)
open CanonicalResidual.ConflictTransversal.ClassRelaxation (Color)

set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

private def Within (allowed : Nat → Color → Prop) (xs : List (List Cell)) : Prop :=
  ∀ b ∈ xs, ∃ i, ∀ c ∈ resources b, allowed i c

private theorem merge_within {allowed : Nat → Color → Prop}
    (unique : ∀ {i j c}, allowed i c → allowed j c → i = j)
    {xs : List (List Cell)} {a : Cell}
    (old : Within allowed xs) (fresh : ∃ i, ∀ c ∈ a.2.flatten, allowed i c) :
    Within allowed (merge xs a) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | retained
  · obtain ⟨i,hi⟩ := fresh
    refine ⟨i,?_⟩
    intro c live
    obtain ⟨h,placed,hc⟩ := List.mem_flatMap.mp live
    rcases List.mem_cons.mp placed with rfl | oldCell
    · exact hi c hc
    · obtain ⟨group,selected,there⟩ := List.mem_flatten.mp oldCell
      obtain ⟨earlier,touched⟩ := List.mem_filter.mp selected
      obtain ⟨j,hj⟩ := old group earlier
      obtain ⟨v,left,right⟩ := List.any_eq_true.mp touched
      have same := unique (hi v left) (hj v (List.contains_iff_mem.mp right))
      subst j
      exact hj c (List.mem_flatMap.mpr ⟨h,there,hc⟩)
  · exact old b (List.mem_filter.mp retained).1

private theorem components_within {allowed : Nat → Color → Prop}
    (unique : ∀ {i j c}, allowed i c → allowed j c → i = j) {cells : List Cell}
    (start : ∀ a ∈ cells, ∃ i, ∀ c ∈ a.2.flatten, allowed i c) :
    Within allowed (components cells) := by
  have fold (cells : List Cell) (ready : ∀ a ∈ cells, ∃ i, ∀ c ∈ a.2.flatten, allowed i c)
      (bs : List (List Cell)) (placed : Within allowed bs) : Within allowed (cells.foldl merge bs) := by
    induction cells generalizing bs with
    | nil => exact placed
    | cons a rest ih =>
      exact ih (fun c hc => ready c (List.mem_cons_of_mem _ hc)) _
        (merge_within (allowed := allowed) (fun {i j c} => @unique i j c) placed
          (ready a List.mem_cons_self))
  exact fold cells start [] (by simp [Within])

theorem component_refines {b : Block} (domains : Nat → Names)
    (separate : ∀ {i j v}, v ∈ domains i → v ∈ domains j → i = j)
    (rows : ∀ r ∈ b, ∃ i, r.2.map Prod.fst ⊆ domains i) :
    ∀ s ∈ splitComponents b, ∃ i, outsideNames s ⊆ domains i := by
  let allowed (i : Nat) (c : Color) := match c with
    | .inl v => v ∈ domains i
    | .inr _ => False
  have unique {i j : Nat} {c : Color} (l : allowed i c) (r : allowed j c) : i = j := by
    cases c
    · exact separate l r
    · contradiction
  have raw (a : Cell) (ha : a ∈ GuardComponents.tags b) :
      ∃ i, ∀ c ∈ a.2.flatten, allowed i c := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have listed : p.1 ∈ b := by
      rw [← List.zipIdx_map_fst 0 b]
      exact List.mem_map_of_mem hp
    obtain ⟨i,domain⟩ := rows p.1 listed
    refine ⟨i,?_⟩
    intro c used
    simp only [GuardComponents.tag,List.flatten_cons,List.flatten_nil,List.append_nil] at used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    exact domain (List.mem_map_of_mem (f := Prod.fst) hl)
  intro s seen
  obtain ⟨cs,hcs,rfl⟩ := List.mem_map.mp seen
  obtain ⟨i,shared⟩ := components_within (allowed := allowed) (fun {i j c} => @unique i j c) raw cs hcs
  refine ⟨i,?_⟩
  intro v hv
  obtain ⟨r,hr,uses⟩ := List.mem_flatMap.mp hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  have tagged := (components_perm _).mem_iff.mp (List.mem_flatten.mpr ⟨cs,hcs,hc⟩)
  exact shared (.inl v)
    (List.mem_flatMap.mpr ⟨c,hc,GuardComponents.color_of_read tagged uses⟩)

theorem component_number (b : Block) : (splitComponents b).length ≤ b.length := by
  have bound (cells : List Cell) (bs : List (List Cell)) :
      (cells.foldl merge bs).length ≤ cells.length+bs.length := by
    induction cells generalizing bs with
    | nil => simp
    | cons a rest ih =>
      have step : (merge bs a).length ≤ bs.length+1 := by
        simp only [merge,List.length_cons]
        exact Nat.add_le_add_right (List.length_filter_le _ _) 1
      have later := ih (merge bs a)
      simp only [List.foldl_cons,List.length_cons]
      omega
  simpa [splitComponents,components,GuardComponents.tags] using bound (GuardComponents.tags b) []

theorem work_of_exterior_cover (q : Query) (domains : Nat → Names) (d : Nat)
    (separate : ∀ {i j v}, v ∈ domains i → v ∈ domains j → i = j)
    (rows : ∀ r ∈ splitRows q, ∃ i, r.2.map Prod.fst ⊆ domains i)
    (bounds : ∀ i, (domains i).length ≤ d) :
    work (blocks q) ≤ q.1.length*2^d := by
  have size (b : Block) (used : b ∈ blocks q) : (exterior b).length ≤ d := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨i,inside⟩ := component_refines domains separate rows s hs
    have sub : exterior s ⊆ domains i := fun _ h => inside (List.mem_dedup.mp h)
    have unique : (exterior s).Nodup := List.nodup_dedup _
    exact (normalize_exterior s).trans ((unique.length_le_of_subset sub).trans (bounds i))
  have count : (blocks q).length ≤ q.1.length := by
    calc
      _ ≤ ((splitComponents (splitRows q)).map normalize).length := (List.dedup_sublist _).length_le
      _ = (splitComponents (splitRows q)).length := List.length_map _
      _ ≤ (splitRows q).length := component_number _
      _ = _ := List.length_map _
  calc
    work (blocks q) ≤ ((blocks q).map fun _ => 2^d).sum :=
      List.sum_le_sum (fun b hb => Nat.pow_le_pow_right (by decide) (size b hb))
    _ = (blocks q).length * 2^d := by simp [List.map_const',List.sum_replicate]
    _ ≤ q.1.length * 2^d := Nat.mul_le_mul_right _ count

theorem solve_of_exterior_cover {q : Query} (small : q.2.length ≤ 2) (fromInput : q.2 ⊆ q.1.distinctVars)
    (domains : Nat → Names) (d : Nat) (cap : Nat) (afford : q.1.length*2^d ≤ cap)
    (distinct : ∀ {i j v}, v ∈ domains i → v ∈ domains j → i = j)
    (covered : ∀ r ∈ splitRows q, ∃ i, r.2.map Prod.fst ⊆ domains i)
    (bound : ∀ i, (domains i).length ≤ d) : (solveWith cap q.1).isSome = true :=
  solve_with_admits small fromInput ((work_of_exterior_cover q domains d distinct covered bound).trans afford)

theorem relabel_admits_by_cover {ρ : Nat → Nat} (injective : Function.Injective ρ)
    {q : Query} (small : q.2.length ≤ 2) (fromInput : q.2 ⊆ q.1.distinctVars)
    (domains : Nat → Names) (d cap : Nat) (afford : q.1.length*2^d ≤ cap)
    (distinct : ∀ {i j v}, v ∈ domains i → v ∈ domains j → i = j)
    (covered : ∀ r ∈ splitRows q, ∃ i, r.2.map Prod.fst ⊆ domains i)
    (bound : ∀ i, (domains i).length ≤ d) :
    (solveWith cap (q.1.relabel ρ)).isSome = true := by
  let query : Query := (q.1.relabel ρ,q.2.map ρ)
  let images := fun i => (domains i).map ρ
  have live : query.2 ⊆ query.1.distinctVars := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    apply CNF.mem_distinctVars.mpr
    rw [CNF.vars_relabel]
    exact List.mem_map_of_mem (CNF.mem_distinctVars.mp (fromInput hw))
  have distinct' {i j v : Nat} (l : v ∈ images i) (r : v ∈ images j) : i = j := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp l
    obtain ⟨b,hb,h⟩ := List.mem_map.mp r
    exact distinct ha (injective h ▸ hb)
  have rows' : ∀ r ∈ splitRows query, ∃ i, r.2.map Prod.fst ⊆ images i := by
    intro r used
    obtain ⟨rename,seen,rfl⟩ := List.mem_map.mp used
    obtain ⟨src,hr,rfl⟩ := List.mem_map.mp seen
    have before : (inner q.2 src,outer q.2 src) ∈ splitRows q := List.mem_map_of_mem hr
    obtain ⟨i,hi⟩ := covered _ before
    refine ⟨i,?_⟩
    intro v hv
    obtain ⟨lit,hl,rfl⟩ := List.mem_map.mp hv
    obtain ⟨named,away⟩ := List.mem_filter.mp hl
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp named
    have outsidePort : old.1 ∉ q.2 := by
      intro inside
      have image : ρ old.1 ∈ query.2 := List.mem_map_of_mem inside
      exact (show ρ old.1 ∉ query.2 from by simpa using away) image
    have literalOutside : old ∈ outer q.2 src := by
      apply List.mem_filter.mpr
      refine ⟨ho,?_⟩
      simp [outsidePort]
    exact List.mem_map_of_mem (hi (List.mem_map_of_mem (f := Prod.fst) literalOutside))
  have small' : query.2.length ≤ 2 := (List.length_map _).trans_le small
  have cost : query.1.length*2^d ≤ cap := by simpa [query,CNF.relabel] using afford
  exact solve_of_exterior_cover small' live images d cap cost distinct' rows'
    (fun i => (List.length_map _).trans_le (bound i))

namespace DoubledApplication

open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled

private def ports (n : Nat) : Names := [name n 0 0,name n 0 1]
private def domain (n i : Nat) : Names := (List.range' 2 25).map (name n i)

theorem ports_live {n : Nat} (positive : 0 < n) : ports n ⊆ (input n).distinctVars := by
  have one (v : Nat) (small : v < 2) : name n 0 v ∈ (input n).distinctVars := by
    obtain ⟨r,q,hr,_,_,lit,_⟩ := two_sign_rows (v := v) (by omega) true
    have listed : clause n r ∈ input n := List.mem_map_of_mem (List.mem_range.mpr (by omega))
    have placed : (name n 0 v,true) ∈ clause n r := by
      have eq : clause n r = (templateRow r).map (literal n 0) := by
        simpa only [Nat.mul_zero,Nat.zero_add] using clause_at n 0 r hr
      rw [eq]
      exact List.mem_map_of_mem (f := literal n 0) lit
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,listed,true,placed⟩)
  intro v hv
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact one 0 (by decide)
  · exact one 1 (by decide)

private theorem domains_separate {n i j v : Nat} (l : v ∈ domain n i) (r : v ∈ domain n j) : i = j := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp l
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp r
  have ax := List.mem_range'.mp ha
  have bx := List.mem_range'.mp hb
  obtain ⟨_,group⟩ := name_eq (by omega : b<27) (by omega : a<27) eq
  exact (group.resolve_left (by omega)).symm

private theorem rows_covered (n : Nat) :
    ∀ row ∈ splitRows (input n,ports n), ∃ i, row.2.map Prod.fst ⊆ domain n i := by
  intro row used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  refine ⟨s/40,?_⟩
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  obtain ⟨listed,away⟩ := List.mem_filter.mp hl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp listed
  have nameBound := row_name_bound (by omega : s%40<40) (List.mem_map_of_mem (f := Prod.fst) ha)
  have hi : 2 ≤ a.1 := by
    by_contra off
    have small : a.1 < 2 := by omega
    have joinHub : name n (s/40) a.1 = name n 0 a.1 := by simp [name,address,small]
    have hub : name n (s/40) a.1 ∈ ports n := by
      rw [joinHub]
      have parts : a.1 = 0 ∨ a.1 = 1 := by omega
      rcases parts with h | h <;> simp [ports,h]
    simp [literal,hub] at away
  exact List.mem_map_of_mem (f := name n (s/40)) (List.mem_range'_1.mpr ⟨hi,nameBound⟩)

private theorem budget_covers {f : CNF Nat} (size : 32 ≤ f.length+1) :
    f.length*2^25 ≤ budget f := by
  have power : 2^25 ≤ (f.length+1)^5 :=
    calc
      _ = 32^5 := by decide
      _ ≤ _ := Nat.pow_le_pow_left size 5
  calc
    _ ≤ (f.length+1)*(f.length+1)^5 := Nat.mul_le_mul (Nat.le_succ _) power
    _ = _ := (pow_succ' _ 5).symm

theorem doubled_ready {n : Nat} (positive : 0 < n) : (solve (input n)).isSome = true := by
  apply solve_of_exterior_cover (q := (input n,ports n)) (by simp [ports]) (ports_live positive) (domain n) 25
  · exact budget_covers (by simp only [input,List.length_map,List.length_range]; omega)
  · exact domains_separate
  · exact rows_covered n
  · intro i
    simp [domain]

theorem doubled_decision {n : Nat} (positive : 0 < n) : solve (input n) = some true := by
  have ready := doubled_ready positive
  obtain ⟨shift,small,good⟩ := pattern_on_input n
  cases result : solve (input n) with
  | none => simp [result] at ready
  | some b => rw [(solve_with_exact result).mpr ⟨_,good⟩]

theorem doubled_renamed_decision {n : Nat} (positive : 0 < n) {ρ : Nat → Nat}
    (injective : Function.Injective ρ) : solve ((input n).relabel ρ) = some true := by
  have admits : (solve ((input n).relabel ρ)).isSome = true := by
    apply relabel_admits_by_cover (q := (input n,ports n)) injective (by simp [ports]) (ports_live positive) (domain n) 25
    · have count : ((input n).relabel ρ).length = (input n).length := List.length_map _
      rw [← count]
      exact budget_covers (by rw [count]; simp only [input,List.length_map,List.length_range]; omega)
    · exact domains_separate
    · exact rows_covered n
    · intro i
      simp [domain]
  obtain ⟨shift,_,good⟩ := pattern_on_input n
  have model := (CNF.satisfiable_relabel injective _).mpr ⟨_,good⟩
  cases hit : solve ((input n).relabel ρ) with
  | none => simp [hit] at admits
  | some b => rw [(solve_with_exact hit).mpr model]

end DoubledApplication
end CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient
