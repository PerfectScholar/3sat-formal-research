import ResidualFanoOverlapEqualPairNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open Feedback (Base)
open OppositePair (Split splits)
open Projection (packet triangles equations)

set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

def siteAt (i : Nat) : Site := ((0,8*i+1,8*i+2),8*i+3,8*i+4,8*i+5,8*i+6)
def sites (n : Nat) : List Site := (List.range n).map siteAt
def linkAt (i : Nat) : CNF Nat := Overlap.link (8*i+1) (8*i+2)
def outside (n : Nat) (extra : CNF Nat) : CNF Nat := extra ++ (List.range n).flatMap linkAt
def source (n : Nat) (extra : CNF Nat) : CNF Nat := outside n extra ++ Overlap.packetBank (sites n)
def input (n : Nat) (extra : CNF Nat) : Base := (outside n extra,locate (sites n))

private theorem link_width {u v : Nat} {r : Clause Nat} (used : r ∈ Overlap.link u v) : r.length ≤ 2 := by
  let p : Located := (((0,0,0),0,v,v,v),u)
  have inside : r ∈ tie p := List.mem_append_left _ used
  exact tie_width inside

private theorem exterior_width {n : Nat} {extra : CNF Nat} (width : LocalBinary.Binary extra) :
    LocalBinary.Binary (outside n extra) := by
  intro r hr
  rcases List.mem_append.mp hr with fromUser | fromFamily
  · exact width _ fromUser
  · obtain ⟨_,_,used⟩ := List.mem_flatMap.mp fromFamily
    exact link_width used

private theorem family_link_in_frame {n : Nat} {i : Nat} (h : i < n) (extra : CNF Nat) :
    linkAt i ⊆ HornHull.binaryPart (frame (input n extra)) := by
  intro r used
  have fromBank : r ∈ (List.range n).flatMap linkAt :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr h,used⟩
  exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ fromBank),
    decide_eq_true (link_width used)⟩

private theorem each_offers_zero (n : Nat) (extra : CNF Nat) :
    ∀ p ∈ (input n extra).2,(choose (((context (input n extra)).1,some 0),p)).isSome = true := by
  intro p used
  have inSites : p.1 ∈ sites n := (located_iff.mp used).1
  obtain ⟨i,hi,same⟩ := List.mem_map.mp inSites
  let s : Split := (8*i+1,8*i+2,0,8*i+3)
  have shape : s ∈ splits p.1 := by rw [← same]; simp [splits,siteAt,s]
  have frameProof : equal ((context (input n extra)).1,s.1,s.2.1) = true := by
    apply (equal_exact (Obstruction.binary_width (frame (input n extra))) _ _).mpr
    intro a base
    exact (Overlap.link_exact a (8*i+1) (8*i+2)).mp
      (Feedback.Cofactor.Saturation.model_of_subset (family_link_in_frame (List.mem_range.mp hi) extra) base)
  have fits : (some 0 : Option Nat).elim true (fun k => touches (k,p.2,s)) = true :=
    (touches_exact 0 p.2 s).mpr (Or.inr (Or.inl rfl))
  exact choose_covered (q := (((context (input n extra)).1,some 0),p)) shape frameProof fits

private theorem has_packet {n : Nat} (pos : 0 < n) (extra : CNF Nat) : (input n extra).2 ≠ [] := by
  intro erased
  have size := congrArg List.length erased
  simp [input,locate,sites] at size
  omega

theorem family_preferred {n : Nat} (pos : 0 < n) (extra : CNF Nat) :
    (preferred (context (input n extra))).isSome = true :=
  preferred_if_shared (q := context (input n extra)) (v := 0) (has_packet pos extra) (each_offers_zero n extra)

theorem family_source_exact (n : Nat) (extra : CNF Nat) (a : Nat → Bool) :
    (compile (input n extra)).eval a = true ↔ (source n extra).eval a = true :=
  (compile_exact (outside n extra) (sites n) a).trans
    (by simp only [source,Overlap.packetBank,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff])

theorem family_decided {n : Nat} (pos : 0 < n) {extra : CNF Nat} (width : LocalBinary.Binary extra) :
    ∃ b, decidePrepared (compile (input n extra)) = some b ∧ (b = true ↔ (source n extra).Satisfiable) := by
  have chosen := family_preferred pos extra
  have success : (decidePrepared (compile (input n extra))).isSome = true := by
    cases status : preferred (context (input n extra)) with
    | none => simp [status] at chosen
    | some v => exact covered_decision (exterior_width width) (has_packet pos extra) status
  cases answer : decidePrepared (compile (input n extra)) with
  | none => simp [answer] at success
  | some b =>
    exact ⟨b,rfl,(decidePrepared_exact answer).trans (exists_congr (family_source_exact n extra))⟩

private theorem initial_packet {n : Nat} (n0 : 0 < n) : siteAt 0 ∈ sites n :=
  List.mem_map_of_mem (List.mem_range.mpr n0)

private theorem firstPacket_three : ∀ r ∈ packet (siteAt 0),r.length = 3 := by decide +kernel

private theorem firstPacket_no_pivot (v : Nat) : CommonPivot.common (packet (siteAt 0)) v ≠ true := by
  have noneFound : CommonPivot.find (packet (siteAt 0)) = none := by decide +kernel
  intro all
  cases hp : packet (siteAt 0) with
  | nil =>
    have notEmpty : packet (siteAt 0) ≠ [] := by decide +kernel
    exact notEmpty hp
  | cons r rs =>
    rw [hp] at all noneFound
    have h := CommonPivot.find_exists all
    rw [noneFound] at h
    contradiction

theorem unfactored_has_no_common_pivot {n : Nat} (pos : 0 < n) (extra : CNF Nat) :
    CommonPivot.tryCommon (source n extra) = none := by
  let batch := LocalBinary.start (source n extra)
  have included : packet (siteAt 0) ⊆ batch.2 := by
    intro row read
    have present : row ∈ source n extra := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨siteAt 0,initial_packet pos,read⟩)
    exact List.mem_filter.mpr ⟨present,by simp [LocalBinary.isBinary,firstPacket_three _ read]⟩
  change CommonPivot.tryPivot batch = none
  cases chosen : CommonPivot.find batch.2 with
  | none => simp [CommonPivot.tryPivot,chosen]
  | some l =>
    have works := (CommonPivot.common_iff _ _).mp (CommonPivot.find_sound chosen)
    exact (firstPacket_no_pivot l.1 ((CommonPivot.common_iff _ _).mpr
      (fun _ read => works _ (included read)))).elim

private def assignment (v : Nat) : Bool := v % 8 == 4 || v % 8 == 5 || v % 8 == 6

private theorem lit_true (i : Nat) :
    assignment (8*i+4) = true ∧ assignment (8*i+5) = true ∧ assignment (8*i+6) = true := by
  simp [assignment]

private theorem lit_false (i : Nat) :
    assignment (8*i+1) = false ∧ assignment (8*i+2) = false ∧ assignment (8*i+3) = false := by
  simp [assignment]

private theorem family_packet_model (i : Nat) : (packet (siteAt i)).eval assignment = true := by
  obtain ⟨guard,other,third⟩ := lit_true i
  obtain ⟨x,y,z⟩ := lit_false i
  apply (packet_pairs _ _).mpr
  constructor
  · apply (Projection.equations_exact (siteAt i) assignment).mpr
    simp [siteAt,guard,other,third]
  · intro t ht
    simp only [triangles,siteAt,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [anchor,siteAt,guard,x,y,z,show assignment 0 = false by rfl]

theorem family_satisfiable (n : Nat) : (source n []).Satisfiable := by
  refine ⟨assignment,?_⟩
  unfold source
  rw [CNF.eval_append,Bool.and_eq_true]
  constructor
  · change CNF.eval assignment ((List.range n).flatMap linkAt) = true
    apply (CNF.eval_flatMap_eq_true_iff ..).mpr
    intro i _
    obtain ⟨a,b,_⟩ := lit_false i
    exact (Overlap.link_exact assignment _ _).mpr (a.trans b.symm)
  · apply (CNF.eval_flatMap_eq_true_iff ..).mpr
    intro s hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact family_packet_model i

def conflicts : CNF Nat := [[(0,true)],[(3,true)],[(4,true)]]

theorem family_conflict {n : Nat} (n0 : 0 < n) : ¬ (source n conflicts).Satisfiable := by
  rintro ⟨a,model⟩
  unfold source outside at model
  simp only [CNF.eval_append,Bool.and_eq_true] at model
  have pins := model.1.1
  have x : a 0 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil] using (CNF.eval_eq_true_iff ..).mp pins [(0,true)] (by decide +kernel)
  have y : a 3 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil] using (CNF.eval_eq_true_iff ..).mp pins [(3,true)] (by decide +kernel)
  have guard : a 4 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil] using (CNF.eval_eq_true_iff ..).mp pins [(4,true)] (by decide +kernel)
  have packetModel := (CNF.eval_flatMap_eq_true_iff ..).mp model.2 (siteAt 0) (initial_packet n0)
  have conflict := ((packet_pairs (siteAt 0) a).mp packetModel).2 (6,0,3) (by decide +kernel)
  change a 0 ≠ a 4 ∨ a 3 ≠ a 4 at conflict
  simp [x,y,guard] at conflict

theorem opposite_decisions {n : Nat} (pos : 0 < n) :
    decidePrepared (compile (input n [])) = some true ∧
      decidePrepared (compile (input n conflicts)) = some false := by
  have sparse : LocalBinary.Binary [] := fun _ h => (List.not_mem_nil h).elim
  have narrow : LocalBinary.Binary conflicts := by
    change ∀ r ∈ conflicts,r.length ≤ 2
    decide +kernel
  obtain ⟨good,one,exactOne⟩ := family_decided (extra := []) pos sparse
  obtain ⟨bad,two,exactTwo⟩ := family_decided (extra := conflicts) pos narrow
  have yes := exactOne.mpr (family_satisfiable n)
  have no : bad = false := Bool.eq_false_iff.mpr (fun h => family_conflict pos (exactTwo.mp h))
  exact ⟨one.trans (congrArg some yes),two.trans (congrArg some no)⟩

theorem raw_single_packet_decisions :
    solve (source 1 []) = some true ∧ solve (source 1 conflicts) = some false := by
  have plainCatalog : catalog (source 1 []) = sites 1 := by decide +kernel
  have conflictCatalog : catalog (source 1 conflicts) = sites 1 := by decide +kernel
  have plainOutside : exterior (source 1 [],sites 1) = outside 1 [] := by decide +kernel
  have conflictOutside : exterior (source 1 conflicts,sites 1) = outside 1 conflicts := by decide +kernel
  simpa only [solve,prepare,plainCatalog,conflictCatalog,plainOutside,conflictOutside,input] using
    (opposite_decisions (n := 1) (by decide))

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair.Controls
