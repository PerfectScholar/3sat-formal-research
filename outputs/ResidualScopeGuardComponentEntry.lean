import ResidualScopeGuardComponentProjection
import ResidualChoiceBundleComponents
import ResidualScopeExteriorGuardGroupsSAT

/-! Reuse support components and combine their exterior witnesses. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardComponents

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell components components_perm components_separated resources)
open CanonicalResidual.ConflictTransversal.ClassRelaxation (Color)

abbrev Query := Polarity.Query

def splitRows (q : Query) : Block := q.1.map (fun r => (inner q.2 r,outer q.2 r))

def outsideRows (b : Block) : Block := b.filter (fun r => !r.2.isEmpty)

def insideRows (b : Block) : CNF Nat := (b.filter (fun r => r.2.isEmpty)).map Prod.fst

def outsideNames (b : Block) : List Nat := b.flatMap (fun r => r.2.map Prod.fst)

def tag (p : Row × Nat) : Cell := ((p.2,none),[p.1.2.map (fun l => Sum.inl l.1)])

def tags (b : Block) : List Cell := b.zipIdx.map tag

def read (b : Block) (p : Cell) : Row := b.getD p.1.1 ([],[])

def splitComponents (b : Block) : List Block := (components (tags b)).map (List.map (read b))

private theorem read_tag {b : Block} {p : Row × Nat} (used : p ∈ b.zipIdx) : read b (tag p) = p.1 := by
  have exact_ := List.mem_zipIdx_iff_getElem?.mp used
  simp [read,tag,List.getD_eq_getElem?_getD,exact_]

private theorem read_tags (b : Block) : (tags b).map (read b) = b := by
  calc
    (tags b).map (read b) = b.zipIdx.map Prod.fst := by
      rw [tags,List.map_map]
      apply List.map_congr_left
      intro p used
      exact read_tag used
    _ = b := List.zipIdx_map_fst 0 b

theorem components_cover (b : Block) : (splitComponents b).flatten.Perm b := by
  have distribute (cs : List (List Cell)) : (cs.map (List.map (read b))).flatten = cs.flatten.map (read b) := by
    induction cs with
    | nil => rfl
    | cons a tail ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  rw [splitComponents,distribute]
  exact ((components_perm (tags b)).map (read b)).trans (List.Perm.of_eq (read_tags b))

theorem color_of_read {b : Block} {p : Cell} (used : p ∈ tags b) {v : Nat}
    (live : v ∈ (read b p).2.map Prod.fst) : Sum.inl v ∈ p.2.flatten := by
  obtain ⟨u,known,rfl⟩ := List.mem_map.mp used
  rw [read_tag known] at live
  obtain ⟨l,occurs,rfl⟩ := List.mem_map.mp live
  have placed := List.mem_map_of_mem (f := fun l : Literal Nat => (Sum.inl l.1 : Color)) occurs
  simpa [tag] using placed

theorem components_separate (b : Block) :
    (splitComponents b).Pairwise (fun left right => List.Disjoint (outsideNames left) (outsideNames right)) := by
  apply List.pairwise_map.mpr
  apply (components_separated (tags b)).imp_of_mem
  intro a c a_ c_ disj
  have locate {g : List Cell} (group : g ∈ components (tags b)) {v : Nat}
      (used : v ∈ outsideNames (g.map (read b))) : Sum.inl v ∈ resources g := by
    obtain ⟨r,marked,here⟩ := List.mem_flatMap.mp used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp marked
    have pTag := (components_perm (tags b)).mem_iff.mp (List.mem_flatten.mpr ⟨g,group,hp⟩)
    exact List.mem_flatMap.mpr ⟨p,hp,color_of_read pTag here⟩
  exact List.disjoint_left.mpr (fun _ h k => (List.disjoint_left.mp disj) (locate a_ h) (locate c_ k))

private theorem accepts_exterior_congr (b : Block) (x a c : Nat → Bool)
    (same : ∀ v ∈ outsideNames b, a v = c v) : accepts b x a ↔ accepts b x c := by
  have guard (r : Row) (used : r ∈ b) : r.2.eval a = r.2.eval c := by
    apply Clause.eval_congr
    intro l listed
    exact same l.1 (List.mem_flatMap.mpr ⟨r,used,List.mem_map_of_mem listed⟩)
  constructor <;> intro model r used
  · rw [← guard r used]
    exact model r used
  · rw [guard r used]
    exact model r used

theorem glue_exteriors (blocks : List Block) (x : Nat → Bool)
    (apart : blocks.Pairwise (fun l r => List.Disjoint (outsideNames l) (outsideNames r))) :
    (∃ a, ∀ b ∈ blocks, accepts b x a) ↔ ∀ b ∈ blocks, ∃ a, accepts b x a := by
  constructor
  · rintro ⟨a,all⟩ b used
    exact ⟨a,all b used⟩
  · induction blocks with
    | nil => exact fun _ => ⟨fun _ => false,by simp⟩
    | cons first rest ih =>
      intro localModels
      obtain ⟨separate,restApart⟩ := List.pairwise_cons.mp apart
      obtain ⟨a,headModel⟩ := localModels first List.mem_cons_self
      obtain ⟨c,tailModels⟩ := ih restApart (fun b used => localModels b (List.mem_cons_of_mem _ used))
      let u (v : Nat) : Bool := if v ∈ outsideNames first then a v else c v
      refine ⟨u,fun b used => ?_⟩
      rcases List.mem_cons.mp used with rfl | keep
      · exact (accepts_exterior_congr b x a u (fun v hv => by simp [u,hv])).mp headModel
      · have disj := List.disjoint_left.mp (separate b keep)
        have same (v : Nat) (hv : v ∈ outsideNames b) : c v = u v := by
          have absent : v ∉ outsideNames first := fun hc => disj hc hv
          simp [u,absent]
        exact (accepts_exterior_congr b x c u same).mp (tailModels b keep)

private theorem all_blocks (b : Block) (x a : Nat → Bool) :
    accepts b x a ↔ ∀ c ∈ splitComponents b, accepts c x a := by
  constructor
  · intro model c used r seen
    have inB := (components_cover b).mem_iff.mp (List.mem_flatten.mpr ⟨c,used,seen⟩)
    exact model r inB
  · intro model r used
    obtain ⟨c,seen,hr⟩ := List.mem_flatten.mp ((components_cover b).mem_iff.mpr used)
    exact model c seen r hr

private theorem split_eval (q : Query) (x a : Nat → Bool) :
    q.1.eval (blend q.2 x a) = true ↔ accepts (splitRows q) x a := by
  constructor
  · intro yes r used
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp used
    have known := (CNF.eval_eq_true_iff ..).mp yes c seen
    rwa [eval_blend,Bool.or_eq_true] at known
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rw [eval_blend,Bool.or_eq_true]
    exact yes _ (List.mem_map_of_mem used)

private theorem separate_inside (b : Block) (x a : Nat → Bool) :
    accepts b x a ↔ (insideRows b).eval x = true ∧ accepts (outsideRows b) x a := by
  constructor
  · intro yes
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,fun r used => yes r (List.mem_filter.mp used).1⟩
    intro c seen
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp seen
    have empty := List.isEmpty_iff.mp (List.mem_filter.mp used).2
    exact (yes r (List.mem_filter.mp used).1).resolve_right (by simp [empty])
  · intro ⟨ins,outs⟩ r used
    by_cases empty : r.2.isEmpty = true
    · exact Or.inl ((CNF.eval_eq_true_iff ..).mp ins _ (List.mem_map.mpr
        ⟨r,List.mem_filter.mpr ⟨used,empty⟩,rfl⟩))
    · exact outs r (List.mem_filter.mpr ⟨used,by simpa using empty⟩)

def localBlocks (q : Query) : List Block := splitComponents (outsideRows (splitRows q))

def compiled (q : Query) : CNF Nat := insideRows (splitRows q) ++ (localBlocks q).flatMap projection

def eligibleCheck (b : Block) : Bool := decide ((keys b).length ≤ 2) && GuardGroups.guardNarrow (b.map Prod.snd)

theorem eligibleCheck_exact (b : Block) : eligibleCheck b = true ↔ Eligible b := by
  rw [eligibleCheck,Bool.and_eq_true,decide_eq_true_eq,GuardGroups.guardNarrow_exact]
  constructor
  · rintro ⟨size,short⟩
    exact ⟨size,fun r used => short r.2 (List.mem_map_of_mem used)⟩
  · rintro ⟨size,short⟩
    refine ⟨size,?_⟩
    intro c used
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp used
    exact short r seen

def ready (q : Query) : Bool := (localBlocks q).all eligibleCheck

theorem compiled_exact {q : Query} (checked : ready q = true) (x : Nat → Bool) :
    (compiled q).eval x = true ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  have localExact (b : Block) (used : b ∈ localBlocks q) :=
    projection_exact ((eligibleCheck_exact b).mp (List.all_eq_true.mp checked b used)) x
  have compiledTruth : (compiled q).eval x = true ↔
      (insideRows (splitRows q)).eval x = true ∧ ∀ b ∈ localBlocks q, (projection b).eval x = true := by
    simp only [compiled,CNF.eval_append,Bool.and_eq_true]
    apply and_congr_right
    intro _
    constructor
    · intro cover b used
      exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
        (CNF.eval_eq_true_iff ..).mp cover c (List.mem_flatMap.mpr ⟨b,used,hc⟩)
    · intro cover
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c used
      obtain ⟨b,hb,hc⟩ := List.mem_flatMap.mp used
      exact (CNF.eval_eq_true_iff ..).mp (cover b hb) c hc
  rw [compiledTruth]
  constructor
  · rintro ⟨inside,localModels⟩
    obtain ⟨a,model⟩ := (glue_exteriors (localBlocks q) x (components_separate _)).mpr
      (fun b used => (localExact b used).mp (localModels b used))
    have outside := (all_blocks _ x a).mpr model
    exact ⟨a,(split_eval q x a).mpr ((separate_inside _ x a).mpr ⟨inside,outside⟩)⟩
  · rintro ⟨a,model⟩
    obtain ⟨inside,outside⟩ := (separate_inside _ x a).mp ((split_eval q x a).mp model)
    exact ⟨inside,fun b used => (localExact b used).mpr ⟨a,(all_blocks _ x a).mp outside b used⟩⟩

theorem compiled_sat {q : Query} (checked : ready q = true) : (compiled q).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨x,sat⟩
    obtain ⟨a,yes⟩ := (compiled_exact checked x).mp sat
    exact ⟨blend q.2 x a,yes⟩
  · rintro ⟨x,sat⟩
    have same : blend q.2 x x = x := by funext v; simp [blend]
    exact ⟨x,(compiled_exact checked x).mpr ⟨x,by rwa [same]⟩⟩

theorem compiled_binary {q : Query}
    (inside : ∀ r ∈ insideRows (splitRows q), (r : Clause Nat).length ≤ 2)
    (one : ∀ b ∈ localBlocks q, ∀ k ∈ keys b, (k : Clause Nat).length ≤ 1) :
    ∀ r ∈ compiled q, (r : Clause Nat).length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with pure | generated
  · exact inside r pure
  · obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp generated
    exact projection_binary (one b hb) r hr

def run (q : Query) : Option Bool :=
  if ready q then GuardGroups.finishBinary (compiled q) else none

theorem run_exact {q : Query} {answer : Bool} (reported : run q = some answer) :
    answer = true ↔ q.1.Satisfiable := by
  unfold run at reported
  split at reported
  · rename_i checked
    exact (GuardGroups.finishBinary_exact reported).trans (compiled_sat checked)
  · contradiction

end CanonicalResidual.PinSummary.ExteriorScope.GuardComponents
