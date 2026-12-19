import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCutStructure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 1900000

def totalDemand (q : Network) : Nat := mass q.1 (fun _ => true)

def joinNetwork (a b : Network) : Network := (a.1++b.1,a.2++b.2)

def joinParts (parts : List Network) : Network := (parts.flatMap Prod.fst,parts.flatMap Prod.snd)

def meetOnlyAt (root : Nat) (a b : Network) : Prop :=
  ∀ v, v ∈ names a → v ∈ names b → v = root

def reserveDemand (root total : Nat) (q : Network) : Network :=
  ((root,total-totalDemand q)::q.1,q.2)

def PaysAt (root total : Nat) (q : Network) : Prop :=
  ∀ s : Nat → Bool, s root = false →
    min (mass q.1 s) (total-mass q.1 s) ≤ capacity q.2 s

theorem mass_append (a b : Demands) (s : Nat → Bool) : mass (a++b) s = mass a s+mass b s := by
  simp only [mass,List.map_append,List.sum_append]

theorem capacity_append (a b : Wires) (s : Nat → Bool) : capacity (a++b) s = capacity a s+capacity b s := by
  simp only [capacity,List.map_append,List.sum_append]

theorem names_join (a b : Network) (v : Nat) :
    v ∈ names (joinNetwork a b) ↔ v ∈ names a ∨ v ∈ names b := by
  simp only [names,joinNetwork,List.map_append,List.flatMap_append,List.mem_append]
  tauto

theorem names_joinParts (parts : List Network) (v : Nat) :
    v ∈ names (joinParts parts) ↔ ∃ q ∈ parts, v ∈ names q := by
  induction parts with
  | nil => simp [joinParts,names]
  | cons a parts ih =>
    change v ∈ names (joinNetwork a (joinParts parts)) ↔ _
    rw [names_join,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hit | ⟨q,hq,hv⟩)
      · exact ⟨a,.inl rfl,hit⟩
      · exact ⟨q,.inr hq,hv⟩
    · rintro ⟨q,(rfl | hq),hv⟩
      · exact .inl hv
      · exact .inr ⟨q,hq,hv⟩

theorem total_join (a b : Network) :
    totalDemand (joinNetwork a b) = totalDemand a+totalDemand b :=
  mass_append a.1 b.1 _

theorem total_le_of_mem_joinParts {parts : List Network} {q : Network} (used : q ∈ parts) :
    totalDemand q ≤ totalDemand (joinParts parts) := by
  induction parts with
  | nil => simp at used
  | cons a parts ih =>
    change totalDemand q ≤ totalDemand (joinNetwork a (joinParts parts))
    rw [total_join]
    rcases List.mem_cons.mp used with rfl | tail
    · omega
    · exact (ih tail).trans (by omega)

theorem demand_le_total (q : Network) (s : Nat → Bool) : mass q.1 s ≤ totalDemand q := by
  have := mass_complement q.1 s
  unfold totalDemand
  omega

theorem cutPays_iff_paysAt (q : Network) (root : Nat) :
    CutPays q.1 q.2 ↔ PaysAt root (totalDemand q) q := by
  have other (s : Nat → Bool) : totalDemand q-mass q.1 s = mass q.1 (fun v => !s v) := by
    have := mass_complement q.1 s
    unfold totalDemand
    omega
  constructor
  · intro h s _
    rw [other]
    exact h s
  · intro h s
    cases sr : s root
    · have bound := h s sr
      rwa [other] at bound
    · have bound := h (fun v => !s v) (by simp [sr])
      rw [other] at bound
      simpa only [Bool.not_not,capacity_complement,min_comm] using bound

theorem reserve_paysAt (q : Network) (root total : Nat) (room : totalDemand q ≤ total) :
    CutPays (reserveDemand root total q).1 q.2 ↔ PaysAt root total q := by
  change CutPays (reserveDemand root total q).1 (reserveDemand root total q).2 ↔ _
  rw [cutPays_iff_paysAt (reserveDemand root total q) root]
  have size : totalDemand (reserveDemand root total q) = total := by
    change (total-totalDemand q)+totalDemand q = total
    omega
  have unchanged (s : Nat → Bool) (off : s root = false) :
      mass (reserveDemand root total q).1 s = mass q.1 s := by
    simp [reserveDemand,mass,off]
  have wires : (reserveDemand root total q).2 = q.2 := rfl
  rw [size]
  constructor <;> intro h s off
  · simpa only [unchanged s off,wires] using h s off
  · simpa only [unchanged s off,wires] using h s off

private theorem min_balance_add {total x y : Nat} (room : x+y ≤ total) :
    min (x+y) (total-(x+y)) ≤ min x (total-x)+min y (total-y) := by
  omega

private theorem face_agreement (q : Network) {a b : Nat → Bool} (agree : ∀ v ∈ names q, a v = b v) :
    mass q.1 a = mass q.1 b ∧ capacity q.2 a = capacity q.2 b := by
  constructor
  · unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    rw [agree d.1 (List.mem_append_left _ (List.mem_map_of_mem hd))]
  · unfold capacity
    apply congrArg List.sum
    apply List.map_congr_left
    intro w hw
    have end₁ : w.1.1 ∈ names q := List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,by simp⟩)
    have end₂ : w.1.2 ∈ names q := List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,by simp⟩)
    rw [agree _ end₁,agree _ end₂]

private theorem paysAt_restrict_left {a b : Network} {root total : Nat} (meets : meetOnlyAt root a b) :
    PaysAt root total (joinNetwork a b) → PaysAt root total a := by
  classical
  intro h side off
  let extend (v : Nat) := if v ∈ names a then side v else false
  have same : ∀ v ∈ names a, extend v = side v := by intro v hv; simp [extend,hv]
  have outside : ∀ v ∈ names b, extend v = (fun _ => false) v := by
    intro v hb
    by_cases ha : v ∈ names a
    · exact (same v ha).trans ((congrArg side (meets v ha hb)).trans off)
    · simp [extend,ha]
  have rootOff : extend root = false := by simp [extend,off]
  have fromA := face_agreement a same
  have fromB := face_agreement b outside
  have bounds := h extend rootOff
  change min (mass (a.1++b.1) extend) (total-mass (a.1++b.1) extend) ≤
    capacity (a.2++b.2) extend at bounds
  rw [mass_append,capacity_append,fromA.1,fromA.2,fromB.1,fromB.2] at bounds
  simpa [mass,capacity] using bounds

theorem paysAt_join {a b : Network} {root total : Nat}
    (overlap : meetOnlyAt root a b) (room : totalDemand (joinNetwork a b) ≤ total) :
    PaysAt root total (joinNetwork a b) ↔ PaysAt root total a ∧ PaysAt root total b := by
  constructor
  · intro h
    refine ⟨paysAt_restrict_left overlap h,?_⟩
    have swapped : PaysAt root total (joinNetwork b a) := by
      intro s off
      have ready := h s off
      change min (mass (a.1++b.1) s) (total-mass (a.1++b.1) s) ≤ capacity (a.2++b.2) s at ready
      change min (mass (b.1++a.1) s) (total-mass (b.1++a.1) s) ≤ capacity (b.2++a.2) s
      simpa only [mass_append,capacity_append,Nat.add_comm] using ready
    exact paysAt_restrict_left (fun v hb ha => overlap v ha hb) swapped
  · rintro ⟨left,right⟩ s off
    have part := (demand_le_total (joinNetwork a b) s).trans room
    change mass (a.1++b.1) s ≤ total at part
    rw [mass_append] at part
    change min (mass (a.1++b.1) s) (total-mass (a.1++b.1) s) ≤ capacity (a.2++b.2) s
    rw [mass_append,capacity_append]
    exact (min_balance_add part).trans (Nat.add_le_add (left s off) (right s off))

theorem paysAt_joinParts (root total : Nat) (parts : List Network)
    (overlap : parts.Pairwise (meetOnlyAt root)) (room : totalDemand (joinParts parts) ≤ total) :
    PaysAt root total (joinParts parts) ↔ ∀ q ∈ parts, PaysAt root total q := by
  induction parts with
  | nil =>
    constructor
    · simp
    · intro _ s _
      simp [joinParts,mass,capacity]
  | cons a rest ih =>
    have pairwise := List.pairwise_cons.mp overlap
    have glue : meetOnlyAt root a (joinParts rest) := by
      intro v inA inRest
      obtain ⟨q,hq,hv⟩ := names_joinParts rest v |>.mp inRest
      exact pairwise.1 q hq v inA hv
    change PaysAt root total (joinNetwork a (joinParts rest)) ↔ _
    have sum := room
    change totalDemand (joinNetwork a (joinParts rest)) ≤ total at sum
    have small : totalDemand (joinParts rest) ≤ total := by rw [total_join] at sum; omega
    rw [paysAt_join glue sum,ih pairwise.2 small]
    simp only [List.mem_cons,forall_eq_or_imp]

def prepareParts (root : Nat) (parts : List Network) : List Network :=
  let total := totalDemand (joinParts parts)
  parts.map (reserveDemand root total)

theorem one_port_parts_exact {root : Nat} {parts : List Network}
    (overlap : parts.Pairwise (meetOnlyAt root)) :
    CutPays (joinParts parts).1 (joinParts parts).2 ↔
      ∀ q ∈ prepareParts root parts, CutPays q.1 q.2 := by
  rw [cutPays_iff_paysAt _ root,paysAt_joinParts root _ parts overlap (Nat.le_refl _)]
  constructor
  · intro all q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact (reserve_paysAt p root _ (total_le_of_mem_joinParts hp)).mpr (all p hp)
  · intro all q hq
    exact (reserve_paysAt q root _ (total_le_of_mem_joinParts hq)).mp
      (all _ (List.mem_map_of_mem hq))

theorem cut_fields_congr_names (q : Network) {a b : Nat → Bool} (agree : ∀ v ∈ names q, a v = b v) :
    mass q.1 a = mass q.1 b ∧ capacity q.2 a = capacity q.2 b :=
  face_agreement q agree

#print axioms paysAt_joinParts
#print axioms one_port_parts_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
