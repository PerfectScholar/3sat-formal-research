import ResidualImplicationSyndromeSharedFrame
import ResidualChoiceBundleComponentsNative

/-! Partition a mixed board before affine compaction or candidate search. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.Partition

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open CanonicalResidual.ConflictTransversal.ClassRelaxation (Color)

namespace Cover
export CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family encFamily)
export CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell components resources components_perm components_separated components_poly)
end Cover

set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

def atoms (q : Query) : List Query :=
  (q.1.map fun e => ([e],[])) ++ (q.2.map fun c => ([],[c]))

def tag (p : Query × Nat) : Cover.Cell :=
  ((p.2,none),[(names p.1).map Sum.inl])

def groups (xs : List Query) : List Cover.Family :=
  Cover.components (xs.zipIdx.map tag)

def read (xs : List Query) (c : Cover.Cell) : Query :=
  xs.getD c.1.1 ([],[])

def rows (xs : List Query) (g : Cover.Family) : List Query :=
  g.map (read xs)

def pack (xs : List Query) : Query :=
  (xs.flatMap Prod.fst,xs.flatMap Prod.snd)

def layout (q : Query) : List Query :=
  (groups (atoms q)).map fun g => pack (rows (atoms q) g)

def Holds (q : Query) (a : Nat → Bool) : Prop :=
  q.1.Holds a ∧ q.2.eval a = true

private theorem read_tag {xs : List Query} {p : Query × Nat} (seen : p ∈ xs.zipIdx) :
    read xs (tag p) = p.1 := by
  have atSlot := List.mk_mem_zipIdx_iff_getElem?.mp seen
  simp [read,tag,List.getD,atSlot]

private theorem rows_perm (xs : List Query) :
    ((groups xs).flatMap (rows xs)).Perm xs := by
  have same := (Cover.components_perm (xs.zipIdx.map tag)).map (read xs)
  have ordered : (xs.zipIdx.map tag).map (read xs) = xs := by
    rw [List.map_map]
    change (xs.zipIdx.map fun p => read xs (tag p)) = xs
    rw [List.map_congr_left (g := Prod.fst) (fun _ h => read_tag h),List.zipIdx_map_fst]
  rw [ordered] at same
  rw [List.flatMap_def]
  change (((groups xs).map (List.map (read xs))).flatten).Perm xs
  rw [← List.map_flatten]
  exact same

private theorem member_resource {xs : List Query} {g : Cover.Family} (here : g ∈ groups xs)
    {p : Query} (atRow : p ∈ rows xs g) {v : Nat} (reads : v ∈ names p) :
    Sum.inl v ∈ Cover.resources g := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp atRow
  have seen : c ∈ xs.zipIdx.map tag := (Cover.components_perm _).mem_iff.mp
    (List.mem_flatten.mpr ⟨g,here,hc⟩)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp seen
  rw [read_tag ht] at reads
  exact List.mem_flatMap.mpr ⟨tag t,hc,by
    change (Sum.inl v : Color) ∈ ([(names t.1).map Sum.inl] : List (List Color)).flatten
    simpa using (List.mem_map_of_mem reads : (Sum.inl v : Color) ∈ (names t.1).map Sum.inl)⟩

private theorem mem_names (q : Query) (v : Nat) :
    v ∈ names q ↔ (∃ e ∈ q.1, v ∈ e.vars) ∨ v ∈ q.2.vars := by
  simp only [names,List.mem_append,XORSAT.mem_labels,CNF.mem_distinctVars]

private theorem mem_pack_names {xs : List Query} {v : Nat} (used : v ∈ names (pack xs)) :
    ∃ q ∈ xs, v ∈ names q := by
  rcases (mem_names _ _).mp used with ⟨e,he,hv⟩ | ordinary
  · obtain ⟨q,hq,atQ⟩ := List.mem_flatMap.mp he
    exact ⟨q,hq,(mem_names _ _).mpr (Or.inl ⟨e,atQ,hv⟩)⟩
  · obtain ⟨c,hc,b,atC⟩ := CNF.mem_vars.mp ordinary
    obtain ⟨q,hq,atQ⟩ := List.mem_flatMap.mp hc
    exact ⟨q,hq,(mem_names _ _).mpr (Or.inr (CNF.mem_vars.mpr ⟨c,atQ,b,atC⟩))⟩

theorem layout_separated (q : Query) :
    (layout q).Pairwise (fun a b => List.Disjoint (names a) (names b)) := by
  unfold layout
  apply List.pairwise_map.mpr
  have apart := Cover.components_separated ((atoms q).zipIdx.map tag)
  change (groups (atoms q)).Pairwise _ at apart
  have transfer (gs : List Cover.Family) (inGroups : gs ⊆ groups (atoms q))
      (separate : gs.Pairwise (fun a b => List.Disjoint (Cover.resources a) (Cover.resources b))) :
      gs.Pairwise (fun a b =>
        List.Disjoint (names (pack (rows (atoms q) a))) (names (pack (rows (atoms q) b)))) := by
    induction gs with
    | nil => exact .nil
    | cons g tail ih =>
      obtain ⟨head,rest⟩ := List.pairwise_cons.mp separate
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih (fun _ h => inGroups (List.mem_cons_of_mem _ h)) rest⟩
      intro d hd
      apply List.disjoint_left.mpr
      intro v hv hv'
      obtain ⟨u,hu,seen⟩ := mem_pack_names hv
      obtain ⟨w,hw,seen'⟩ := mem_pack_names hv'
      exact (List.disjoint_left.mp (head d hd))
        (member_resource (inGroups List.mem_cons_self) hu seen)
        (member_resource (inGroups (List.mem_cons_of_mem _ hd)) hw seen')
  exact transfer _ (fun _ h => h) apart

theorem pack_exact (xs : List Query) (a : Nat → Bool) :
    Holds (pack xs) a ↔ ∀ q ∈ xs, Holds q a := by
  constructor
  · rintro ⟨affine,ordinary⟩ q hq
    refine ⟨fun e he => affine e (List.mem_flatMap.mpr ⟨q,hq,he⟩),
      (CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    exact (CNF.eval_eq_true_iff ..).mp ordinary c (List.mem_flatMap.mpr ⟨q,hq,hc⟩)
  · intro h
    refine ⟨?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro e he
      obtain ⟨q,hq,atQ⟩ := List.mem_flatMap.mp he
      exact (h q hq).1 e atQ
    · intro c hc
      obtain ⟨q,hq,atQ⟩ := List.mem_flatMap.mp hc
      exact (CNF.eval_eq_true_iff ..).mp (h q hq).2 c atQ

private theorem pack_atoms (q : Query) : pack (atoms q) = q := by
  rcases q with ⟨es,cs⟩
  have first (es : XORSAT.System) :
      ((es.map fun e => ([e],([] : CNF Nat))).flatMap Prod.fst) = es := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih]
  have noneFirst (es : XORSAT.System) :
      ((es.map fun e => ([e],([] : CNF Nat))).flatMap Prod.snd) = [] := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih]
  have second (cs : CNF Nat) :
      ((cs.map fun c => (([] : XORSAT.System),[c])).flatMap Prod.snd) = cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [ih]
  have noneSecond (cs : CNF Nat) :
      ((cs.map fun c => (([] : XORSAT.System),[c])).flatMap Prod.fst) = [] := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [ih]
  change ((pack (atoms (es,cs))).1,(pack (atoms (es,cs))).2) = (es,cs)
  simp only [pack,atoms,List.flatMap_append,first,noneFirst,second,noneSecond,List.append_nil,List.nil_append]

theorem layout_binary_subset {q p : Query} (listed : p ∈ layout q) : p.2 ⊆ q.2 := by
  intro c used
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp listed
  obtain ⟨t,ht,localRow⟩ := List.mem_flatMap.mp used
  have atom : t ∈ atoms q := (rows_perm (atoms q)).mem_iff.mp
    (List.mem_flatMap.mpr ⟨g,hg,ht⟩)
  have pasted : c ∈ (pack (atoms q)).2 := List.mem_flatMap.mpr ⟨t,atom,localRow⟩
  rwa [pack_atoms] at pasted

theorem layout_exact (q : Query) (a : Nat → Bool) :
    (∀ p ∈ layout q, Holds p a) ↔ Holds q a := by
  have equivalent :
      (∀ p ∈ layout q, Holds p a) ↔ ∀ t ∈ (groups (atoms q)).flatMap (rows (atoms q)), Holds t a := by
    simp only [layout,List.forall_mem_map,pack_exact,List.forall_mem_flatMap]
  rw [equivalent,← pack_exact]
  have perm := rows_perm (atoms q)
  have same :
      (∀ t ∈ (groups (atoms q)).flatMap (rows (atoms q)), Holds t a) ↔
        ∀ t ∈ atoms q, Holds t a := by simp only [perm.mem_iff]
  rw [pack_exact,same,← pack_exact,pack_atoms]

private theorem holds_congr {q : Query} {a b : Nat → Bool}
    (agree : ∀ v ∈ names q, a v = b v) (model : Holds q a) : Holds q b := by
  refine ⟨?_,?_⟩
  · intro e he
    have same : e.vars.map a = e.vars.map b := List.map_congr_left fun v hv =>
      agree v ((mem_names _ _).mpr (Or.inl ⟨e,he,hv⟩))
    simpa only [AffineEquation.Holds,← same] using model.1 e he
  · rw [← CNF.eval_congr (fun v hv => agree v ((mem_names _ _).mpr (Or.inr hv)))]
    exact model.2

theorem glue_agrees (xs : List Query)
    (apart : xs.Pairwise (fun p q => List.Disjoint (names p) (names q)))
    (ns : Names) (a : Nat → Bool)
    (sat : ∀ p ∈ xs, ∃ b, Holds p b ∧ ∀ v ∈ names p, v ∈ ns → b v = a v) :
    ∃ b, (∀ p ∈ xs, Holds p b) ∧ ∀ v ∈ ns, b v = a v := by
  classical
  induction xs with
  | nil => exact ⟨a,by simp,fun _ _ => rfl⟩
  | cons current rest ih =>
    obtain ⟨separate,tail⟩ := List.pairwise_cons.mp apart
    obtain ⟨b,old,agreeOld⟩ := ih tail (fun p hp => sat p (List.mem_cons_of_mem _ hp))
    obtain ⟨w,localModel,agreeNew⟩ := sat current List.mem_cons_self
    let merged v := if v ∈ names current then w v else b v
    refine ⟨merged,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | previous
      · exact holds_congr (fun v hv => (ite_eq_left hv).symm) localModel
      · exact holds_congr (fun v hv =>
          (ite_eq_right (fun seen => List.disjoint_left.mp (separate p previous) seen hv)).symm)
          (old p previous)
    · intro v hv
      by_cases inside : v ∈ names current
      · exact (ite_eq_left inside).trans (agreeNew v inside hv)
      · exact (ite_eq_right inside).trans (agreeOld v hv)

private theorem glue (xs : List Query) (apart : xs.Pairwise (fun a b => List.Disjoint (names a) (names b)))
    (sat : ∀ p ∈ xs, Satisfiable p) : ∃ a, ∀ p ∈ xs, Holds p a := by
  obtain ⟨a,model,_⟩ := glue_agrees xs apart [] (fun _ => false) fun p hp => by
    obtain ⟨b,live⟩ := sat p hp
    exact ⟨b,live,by simp⟩
  exact ⟨a,model⟩

theorem layout_sat (q : Query) : (∀ p ∈ layout q, Satisfiable p) ↔ Satisfiable q := by
  constructor
  · intro sat
    obtain ⟨a,model⟩ := glue _ (layout_separated q) sat
    exact ⟨a,(layout_exact q a).mp model⟩
  · rintro ⟨a,model⟩ p hp
    exact ⟨a,(layout_exact q a).mpr model p hp⟩

end CanonicalResidual.ImplicationSyndrome.SharedFrame.Partition
