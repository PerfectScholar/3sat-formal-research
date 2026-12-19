import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCover
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWiredHardness
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsMixedHardness

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options

open SignedSharing (Form Triple encForm)
open Merge (Edges)
open IncidentEquality.LinearImage
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def Touches (e : Link) (p : Clause) : Prop := e = p.1 ∨ e = p.2

def Matching (cs : Clauses) : Prop :=
  (∀ c ∈ cs,c.1 ≠ c.2) ∧
  ∀ c ∈ cs, ∀ d ∈ cs, ∀ e, Touches e c → Touches e d → c = d

private theorem residual_nonunit {cs : Clauses} {c : Clause}
    (occurs : c ∈ residual cs (mandatory cs)) : c.1 ≠ c.2 := by
  intro same
  obtain ⟨live,skip⟩ := List.mem_filter.mp occurs
  have unit : c ∈ cs.filter (fun d => d.1 == d.2) := List.mem_filter.mpr ⟨live,beq_iff_eq.mpr same⟩
  have selected : c.1 ∈ mandatory cs := List.mem_dedup.mpr (List.mem_map_of_mem unit)
  simp [selected] at skip

private theorem options_untouched (p : Ports.Ends) (r : Triple)
    (nonunit : (options p r).1 ≠ (options p r).2) :
    options p r = (edge r.1 r.2.1,edge r.1 r.2.2) := by
  by_cases onLeft : edge r.1 r.2.1 = edge p.1 p.2
  · simp [options,onLeft] at nonunit
  · by_cases onRight : edge r.1 r.2.2 = edge p.1 p.2
    · simp [options,onLeft,onRight] at nonunit
    · simp [options,onLeft,onRight]

private theorem row_pair {r : Triple} (unique : (Pivot.rowNames r).Nodup) {e : Link}
    (pair : Touches e (edge r.1 r.2.1,edge r.1 r.2.2)) :
    e.1 ∈ Pivot.rowNames r ∧ e.2 ∈ Pivot.rowNames r ∧ e.1 ≠ e.2 := by
  have pieces : r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2 := by
    simpa [Pivot.rowNames,List.nodup_cons,not_or,and_assoc] using unique
  have sorted (x y : Nat) (hx : x ∈ Pivot.rowNames r) (hy : y ∈ Pivot.rowNames r) (diff : x ≠ y) :
      (edge x y).1 ∈ Pivot.rowNames r ∧ (edge x y).2 ∈ Pivot.rowNames r ∧ (edge x y).1 ≠ (edge x y).2 := by
    rcases Nat.le_total x y with forwards | backwards
    · simpa [edge,min_eq_left forwards,max_eq_right forwards] using And.intro hx (And.intro hy diff)
    · simpa [edge,min_eq_right backwards,max_eq_left backwards] using And.intro hy (And.intro hx diff.symm)
  rcases pair with eq | eq
  · rw [eq]
    exact sorted _ _ (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames]) pieces.1
  · rw [eq]
    exact sorted _ _ (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames]) pieces.2.1

theorem linear_prepares_matching {q : Query} (linear : Linear q.1) : Matching (prepare q).2 := by
  refine ⟨fun _ h => residual_nonunit h,?_⟩
  intro c hc d hd e he hf
  have unpack {b : Clause} (inResidual : b ∈ (prepare q).2) :
      ∃ r ∈ q.1,b = options q.2 r := by
    have eligible := (List.mem_filter.mp inResidual).1
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp eligible
    exact ⟨r,(List.mem_filter.mp hr).1,rfl⟩
  obtain ⟨r,hr,rfl⟩ := unpack hc
  obtain ⟨s,hs,rfl⟩ := unpack hd
  rw [options_untouched _ _ (residual_nonunit hc)] at he
  rw [options_untouched _ _ (residual_nonunit hd)] at hf
  obtain ⟨ra,rb,apart⟩ := row_pair (linear.1 _ hr) he
  obtain ⟨sa,sb,_⟩ := row_pair (linear.1 _ hs) hf
  have eq := linear.2 r hr s hs e.1 ra e.2 rb apart sa sb
  rw [eq]

theorem matching_cover_lower {cs : Clauses} {cover : Edges} (matching : Matching cs) (given : Covers cs cover) :
    cs.dedup.length ≤ cover.length := by
  let choose (c : Clause) : Link := if c.1 ∈ cover then c.1 else c.2
  have side (c : Clause) : Touches (choose c) c := by
    by_cases yes : c.1 ∈ cover <;> simp [choose,Touches,yes]
  have inCover (c : Clause) (used : c ∈ cs) : choose c ∈ cover := by
    by_cases yes : c.1 ∈ cover
    · simp [choose,yes]
    · simpa [choose,yes] using (given c used).resolve_left yes
  have unique : (cs.dedup.map choose).Nodup := by
    apply (List.nodup_dedup cs).map_on
    intro c hc d hd same
    exact matching.2 c (List.mem_dedup.mp hc) d (List.mem_dedup.mp hd) _ (side c) (same.symm ▸ side d)
  have included : cs.dedup.map choose ⊆ cover := by
    intro e seen
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp seen
    exact inCover c (List.mem_dedup.mp hc)
  simpa only [List.length_map] using List.Nodup.length_le_of_subset unique included

theorem matching_cover_threshold {cs : Clauses} (matching : Matching cs) (cap : Nat) :
    (∃ cover,findCover cap cs = some cover) ↔ cs.dedup.length ≤ cap := by
  rw [findCover_exact]
  constructor
  · rintro ⟨cover,h,len⟩
    exact (matching_cover_lower matching h).trans len
  · intro room
    refine ⟨cs.dedup.map Prod.fst,fun c used => .inl (List.mem_map_of_mem (List.mem_dedup.mpr used)),?_⟩
    simpa only [List.length_map] using room

theorem prepare_discards_guards (q : Query) : prepare (Ports.Wide.guard q,q.2) = prepare q := by
  have drop : (Ports.Wide.guardRows q).filter (fun r => !alreadyTrue q.2 r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
    simp [alreadyTrue]
  have same : obligations (Ports.Wide.guard q,q.2) = obligations q := by
    simp [obligations,Ports.Wide.guard,List.filter_append,drop]
  simp [prepare,same]

def guardWire {depth : Nat} (g : OrientedWire depth) (q : Query) : Query :=
  let image := wireTransform g q
  (Ports.Wide.guard image,image.2)

theorem guardWire_poly {depth : Nat} (g : OrientedWire depth) :
    ComputableInPolyTime (guardWire g) encQuery encQuery :=
  ((Ports.Wide.guard_poly).prod (snd encForm (encPair encNat encNat))).comp (wireTransform_poly g)

theorem guardWire_exact {depth : Nat} (g : OrientedWire depth) (q : Query) :
    Pinned (guardWire g q) ↔ Pinned q :=
  (Ports.Wide.guard_pinned (wireTransform g q)).trans (wireTransform_exact g q)

def MatchingGuarded (q : Query) : Prop :=
  Ports.Wide.GuardedBy q.1 q.2 ∧ Matching (prepare q).2

theorem guardWire_matching {cap : Nat} (g : OrientedWire (cap+2)) (q : Query) :
    MatchingGuarded (guardWire g q) := by
  refine ⟨Ports.Wide.guard_offers_anchors _,?_⟩
  change Matching (prepare (Ports.Wide.guard (wireTransform g q),(wireTransform g q).2)).2
  rw [prepare_discards_guards]
  exact linear_prepares_matching (wiredForm_linear g q.1)

def matchingGuardedProblem : Set Query := {q | MatchingGuarded q ∧ Pinned q}

theorem matchingGuarded_reduction (g : OrientedWire 2) :
    PolyTimeReducible encQuery encQuery PinnedProblem matchingGuardedProblem :=
  ⟨guardWire g,guardWire_poly g,fun q => by
    change Pinned q ↔ MatchingGuarded (guardWire g q) ∧ Pinned (guardWire g q)
    rw [and_iff_right (guardWire_matching (cap := 0) g q)]
    exact (guardWire_exact g q).symm⟩

theorem matchingGuarded_npHard : NPHard encQuery matchingGuardedProblem := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional 2
  exact pinned_npHard.trans (matchingGuarded_reduction g)

theorem P_eq_NP_of_matchingGuarded_solver (answer : Query → Bool)
    (poly : ComputableInPolyTime answer encQuery encBool)
    (correct : ∀ q,MatchingGuarded q → (answer q = true ↔ Pinned q))
    {α : Type} (encoding : α ↪ List Bool) : P encoding = NP encoding := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional 2
  exact P_eq_NP_of_pinned_solver (answer ∘ guardWire g) (poly.comp (guardWire_poly g))
    (fun q => (correct _ (guardWire_matching (cap := 0) g q)).trans (guardWire_exact g q)) encoding

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options
