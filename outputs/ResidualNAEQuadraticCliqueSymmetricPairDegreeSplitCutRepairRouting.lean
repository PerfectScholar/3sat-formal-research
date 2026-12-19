import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairOnePort
import ResidualCNFParityEliminationContractionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Linked)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep rep_eq_of_linked)

set_option maxHeartbeats 1900000

abbrev PortRoute := Nat × (List Nat × List Key)

def awayNames (q : Network) (root : Nat) : List Nat := (names q).filter (· != root)

def awayWires (q : Network) (root : Nat) : List Key :=
  (q.2.filter fun w => (w.1.1 != root) && (w.1.2 != root)).map Prod.fst

def portRoute (q : Network) (root : Nat) : PortRoute := (root,awayNames q root,awayWires q root)

def vertexPart (t : PortRoute) (v : Nat) : Nat :=
  if v == t.1 then t.1 else rep t.2.1 t.2.2 v

def wirePart (t : PortRoute) (w : Key × Nat) : Nat :=
  vertexPart t (if w.1.1 == t.1 then w.1.2 else w.1.1)

def partAt (t : PortRoute) (q : Network) (p : Nat) : Network :=
  (q.1.filter (fun d => vertexPart t d.1 == p),q.2.filter (fun w => wirePart t w == p))

def partLabels (t : PortRoute) (q : Network) : List Nat := ((names q).map (vertexPart t)).eraseDups

def partsAt (q : Network) (root : Nat) : List Network :=
  let t := portRoute q root
  (partLabels t q).map (partAt t q)

private theorem demand_name {q : Network} {d : Nat × Nat} (used : d ∈ q.1) : d.1 ∈ names q :=
  List.mem_append_left _ (List.mem_map_of_mem used)

private theorem wire_names {q : Network} {w : Key × Nat} (used : w ∈ q.2) :
    w.1.1 ∈ names q ∧ w.1.2 ∈ names q :=
  ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,used,by simp⟩),
   List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,used,by simp⟩)⟩

private theorem label_of_name {q : Network} {root v : Nat} (used : v ∈ names q) :
    vertexPart (portRoute q root) v ∈ partLabels (portRoute q root) q :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem used)

private theorem wire_part_agrees {q : Network} {root : Nat} {w : Key × Nat} (used : w ∈ q.2) :
    (w.1.1 ≠ root → vertexPart (portRoute q root) w.1.1 = wirePart (portRoute q root) w) ∧
      (w.1.2 ≠ root → vertexPart (portRoute q root) w.1.2 = wirePart (portRoute q root) w) := by
  constructor
  · intro away
    simp [wirePart,portRoute,away]
  · intro away
    by_cases front : w.1.1 = root
    · simp [wirePart,portRoute,front]
    · have live : w.1.1 ∈ awayNames q root := List.mem_filter.mpr
        ⟨(wire_names used).1,bne_iff_ne.mpr front⟩
      have link : w.1 ∈ awayWires q root := List.mem_map.mpr
        ⟨w,List.mem_filter.mpr ⟨used,Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr front,bne_iff_ne.mpr away⟩⟩,rfl⟩
      have eq := rep_eq_of_linked live (show Linked (awayWires q root) w.1.1 w.1.2 from .rel _ _ link)
      simpa [wirePart,vertexPart,portRoute,front,away] using eq.symm

private theorem inside_part_label {q : Network} {root k v : Nat} (off : v ≠ root)
    (seen : v ∈ names (partAt (portRoute q root) q k)) : vertexPart (portRoute q root) v = k := by
  rcases List.mem_append.mp seen with load | wire
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp load
    exact beq_iff_eq.mp (List.mem_filter.mp hd).2
  · obtain ⟨w,hw,endp⟩ := List.mem_flatMap.mp wire
    obtain ⟨used,owner⟩ := List.mem_filter.mp hw
    have fit := wire_part_agrees (root := root) used
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at endp
    rcases endp with rfl | rfl
    · exact (fit.1 off).trans (beq_iff_eq.mp owner)
    · exact (fit.2 off).trans (beq_iff_eq.mp owner)

theorem parts_at_meet_only (q : Network) (root : Nat) : (partsAt q root).Pairwise (meetOnlyAt root) := by
  let t := portRoute q root
  change ((partLabels t q).map (partAt t q)).Pairwise _
  apply List.pairwise_map.mpr
  apply (List.nodup_eraseDups _).imp
  intro a b apart v ha hb
  by_contra off
  exact apart ((inside_part_label off ha).symm.trans (inside_part_label off hb))

private theorem bucket_perm {α : Type} [DecidableEq α] (rows : List α) (color : α → Nat)
    (keys : List Nat) (nd : keys.Nodup) (covers : ∀ a ∈ rows, color a ∈ keys) :
    (keys.flatMap fun k => rows.filter (fun a => color a == k)).Perm rows := by
  apply List.perm_iff_count.mpr
  intro x
  rw [List.count_flatMap]
  have entry (k : Nat) :
      (rows.filter fun a => color a == k).count x = if color x = k then rows.count x else 0 := by
    by_cases h : color x = k
    · rw [ite_eq_left h]
      exact List.count_filter (p := fun a : α => color a == k) (beq_iff_eq.mpr h)
    · rw [ite_eq_right h]
      exact List.count_eq_zero_of_not_mem (fun hit => h (beq_iff_eq.mp (List.mem_filter.mp hit).2))
  have all (ks : List Nat) (unique : ks.Nodup) :
      (ks.map fun k => if color x = k then rows.count x else 0).sum =
        if color x ∈ ks then rows.count x else 0 := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      obtain ⟨off,tail⟩ := List.nodup_cons.mp unique
      simp only [List.map_cons,List.sum_cons,ih tail,List.mem_cons]
      by_cases h : color x = k
      · simp [h,off]
      · simp [h]
  simp only [Function.comp_def,entry,all keys nd]
  by_cases h : x ∈ rows
  · rw [ite_eq_left (covers x h)]
  · simp [List.count_eq_zero_of_not_mem h]

theorem parts_at_partition (q : Network) (root : Nat) :
    (joinParts (partsAt q root)).1.Perm q.1 ∧ (joinParts (partsAt q root)).2.Perm q.2 := by
  let t := portRoute q root
  let labels := partLabels t q
  have unique : labels.Nodup := List.nodup_eraseDups _
  constructor
  · simp only [joinParts,partsAt,List.flatMap_map,partAt]
    exact bucket_perm q.1 (fun d => vertexPart t d.1) labels unique (fun _ used => label_of_name (demand_name used))
  · simp only [joinParts,partsAt,List.flatMap_map,partAt]
    apply bucket_perm q.2 (wirePart t) labels unique
    intro w hw
    by_cases atRoot : w.1.1 = root
    · have own : wirePart t w = vertexPart t w.1.2 := by simp [wirePart,t,portRoute,atRoot]
      rw [own]
      exact label_of_name (wire_names hw).2
    · rw [← (wire_part_agrees (root := root) hw).1 atRoot]
      exact label_of_name (wire_names hw).1

theorem cut_pays_perm {a b : Network} (d : a.1.Perm b.1) (w : a.2.Perm b.2) :
    CutPays a.1 a.2 ↔ CutPays b.1 b.2 := by
  have keep (s : Nat → Bool) : mass a.1 s = mass b.1 s := (d.map _).sum_eq
  have cost (s : Nat → Bool) : capacity a.2 s = capacity b.2 s := (w.map _).sum_eq
  unfold CutPays
  simp only [keep,cost]

def preparedAt (q : Network) (root : Nat) : List Network := prepareParts root (partsAt q root)

theorem prepared_at_exact (q : Network) (root : Nat) :
    CutPays q.1 q.2 ↔ ∀ b ∈ preparedAt q root, CutPays b.1 b.2 :=
  (cut_pays_perm (parts_at_partition q root).1 (parts_at_partition q root).2).symm.trans
    (one_port_parts_exact (parts_at_meet_only q root))

#print axioms parts_at_meet_only
#print axioms parts_at_partition
#print axioms prepared_at_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
