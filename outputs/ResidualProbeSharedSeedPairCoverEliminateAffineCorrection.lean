import ResidualProbeSharedSeedPairCoverEliminateAffineFrame
import ResidualProbeSharedSeedPairCoverEliminateClauses

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineFrame

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open scoped List

set_option maxRecDepth 24000
set_option maxHeartbeats 5200000

abbrev Words := List (Names × Bool)

def live (tape : Tape) (t : Table) : Words :=
  ((Pendant.alternatives 3 t.1).filter
    (fun key => AffineSharedElimination.Update.accepts tape (conditions t.1 key))).map
    (fun key => (key,read key t == 0))

def separates (ws : Words) (s : Names) : Bool :=
  ws.all fun a => ws.all fun b => project s a.1 != project s b.1 || a.2 == b.2

def candidates (s : Names) : List Names :=
  let ss := Pendant.alternatives 3 s
  (List.range 4).flatMap fun n => ss.filter fun p => p.length == n

def support (s : Names) (ws : Words) : Names :=
  ((candidates s).find? (separates ws)).getD s

def price (ws : Words) (s k : Names) : Nat :=
  if ws.all (fun row => project s row.1 != k || row.2) then 0 else 1

def correction (tape : Tape) (t : Table) : Table :=
  let words := live tape t
  let keep := support t.1 words
  tableOf 3 keep (price words keep)

def withTape (tape : Tape) (ts : Network) : Network := ts.map (correction tape)

def corrections (ts : Network) : Network := withTape (prepare ts) ts

private theorem separates_exact {ws : Words} {s : Names} :
    separates ws s = true ↔ ∀ a ∈ ws,∀ b ∈ ws,project s a.1 = project s b.1 → a.2 = b.2 := by
  simp only [separates,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨fun h a ha b hb eq => (h a ha b hb).resolve_left (not_not_intro eq),
    fun h a ha b hb => Classical.em (project s a.1 = project s b.1) |>.elim
      (fun eq => Or.inr (h a ha b hb eq)) Or.inl⟩

/-- A support retains exactly the information needed to distinguish accepted live words. -/
theorem separates_iff_function (ws : Words) (s : Names) :
    separates ws s = true ↔ ∃ decide : Names → Bool,∀ row ∈ ws,decide (project s row.1) = row.2 := by
  rw [separates_exact]
  constructor
  · intro sep
    let choose (k : Names) := ws.all fun row => project s row.1 != k || row.2
    refine ⟨choose,fun row seen => Bool.eq_iff_iff.mpr ?_⟩
    constructor
    · intro pass
      have h := List.all_eq_true.mp pass row seen
      simpa using h
    · intro yes
      apply List.all_eq_true.mpr
      intro other used
      by_cases same : project s other.1 = project s row.1
      · have bit := (sep other used row seen same).trans yes
        simp [bit]
      · simp [same]
  · rintro ⟨choose,correct⟩ a ha b hb same
    rw [← correct a ha,← correct b hb,same]

private theorem live_read {tape : Tape} {t : Table} {a : Names × Bool} (ha : a ∈ live tape t) :
    a.2 = (read a.1 t == 0) := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  rfl

theorem support_sublist {tape : Tape} {t : Table} (width : t.1.length ≤ 3) :
    support t.1 (live tape t) <+ t.1 := by
  unfold support
  cases selected : (candidates t.1).find? (separates (live tape t)) with
  | none => exact List.Sublist.refl _
  | some s =>
    have member := List.mem_of_find?_eq_some selected
    obtain ⟨n,_,hs⟩ := List.mem_flatMap.mp member
    have alt := (List.mem_filter.mp hs).1
    rw [Pendant.alternatives_complete width] at alt
    exact List.mem_sublists'.mp alt

theorem support_separates (tape : Tape) (t : Table) :
    separates (live tape t) (support t.1 (live tape t)) = true := by
  unfold support
  cases selected : (candidates t.1).find? (separates (live tape t)) with
  | none =>
    apply separates_exact.mpr
    intro a ha b hb same
    change project t.1 a.1 = project t.1 b.1 at same
    rw [live_read ha,live_read hb]
    simp only [CoverEliminate.read,same]
  | some s => exact List.find?_some selected

theorem withTape_bounded {tape : Tape} {ts : Network} (width : Polarity.Bounded ts) :
    Polarity.Bounded (withTape tape ts) := by
  intro t ht
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp ht
  exact (support_sublist (width old used)).length_le.trans (width old used)

theorem corrections_bounded {ts : Network} (width : Polarity.Bounded ts) :
    Polarity.Bounded (corrections ts) := withTape_bounded width

private theorem local_live {ts : Network} {es : XORSAT.System} (extendsFrame : frame ts ⊆ es)
    {t : Table} (ht : t ∈ ts) (small : t.1.length ≤ 3) {a : Nat → Bool} (model : es.Holds a) :
    let key := t.1.filter a
    (key,read key t == 0) ∈ live (prepareFrame es) t := by
  intro k
  have covered : AffineSharedElimination.Update.Covered es (conditions t.1 k) := by
    intro eq used v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
    have known := frame_covers ht ((List.mem_singleton.mp hv).symm ▸ hx)
    obtain ⟨r,hr,rIn⟩ := XORSAT.mem_labels.mp known
    exact XORSAT.mem_labels.mpr ⟨r,extendsFrame hr,rIn⟩
  have hits : AffineSharedElimination.Update.accepts (prepareFrame es) (conditions t.1 k) = true := by
    apply (AffineSharedElimination.Update.accepts_exact (by simp [AffineSharedElimination.Update.Covered]) covered).mpr
    exact ⟨a,model,fun _ h => (List.not_mem_nil h).elim,(conditions_exact ..).mpr (fun x hx => by simp [k,hx])⟩
  apply List.mem_map_of_mem
  apply List.mem_filter.mpr
  refine ⟨?_,hits⟩
  rw [Pendant.alternatives_complete small]
  exact List.mem_sublists'.mpr List.filter_sublist

theorem correction_read_with {ts : Network} {es : XORSAT.System} (extendsFrame : frame ts ⊆ es)
    {t : Table} (ht : t ∈ ts) (small : t.1.length ≤ 3) {a : Nat → Bool} (model : es.Holds a) :
    read ((names ts).filter a) (correction (prepareFrame es) t) = 0 ↔
      read (t.1.filter a) t = 0 := by
  let ws := live (prepareFrame es) t
  let p := support t.1 ws
  let actual := t.1.filter a
  let row : Names × Bool := (actual,read actual t == 0)
  have included : p <+ t.1 := support_sublist small
  have matchKey : project p ((names ts).filter a) = project p actual := by
    apply project_congr
    intro x hx
    have ht' := included.subset hx
    simp [actual,ht',mem_names.mpr ⟨t,ht,ht'⟩]
  have good : row ∈ ws := local_live extendsFrame ht small model
  have sep := separates_exact.mp (support_separates (prepareFrame es) t)
  change read ((names ts).filter a) (tableOf 3 p (price ws p)) = 0 ↔ read actual t = 0
  rw [tableOf_read (included.length_le.trans small),matchKey]
  have core : (ws.all fun other => project p other.1 != project p actual || other.2) = true ↔
      read actual t = 0 := by
    constructor
    · intro all
      have h := List.all_eq_true.mp all row good
      simpa [row] using h
    · intro valid
      apply List.all_eq_true.mpr
      intro other listed
      by_cases eq : project p other.1 = project p actual
      · have same := sep other listed row good eq
        simp only [row,valid,beq_self_eq_true] at same
        simp [same]
      · simp [eq]
  unfold price
  by_cases passed : (ws.all fun other => project p other.1 != project p actual || other.2) = true
  · rw [ite_eq_left passed]
    exact iff_of_true rfl (core.mp passed)
  · simp only [ite_eq_right passed,Nat.one_ne_zero,false_iff]
    exact fun yes => passed (core.mpr yes)

theorem correction_read {ts : Network} {t : Table} (ht : t ∈ ts)
    (small : t.1.length ≤ 3) {a : Nat → Bool} (model : (frame ts).Holds a) :
    read ((names ts).filter a) (correction (prepare ts) t) = 0 ↔ read (t.1.filter a) t = 0 :=
  correction_read_with (fun _ h => h) ht small model

theorem withFrame_read {ts : Network} {es : XORSAT.System} (extendsFrame : frame ts ⊆ es)
    (width : Polarity.Bounded ts) {a : Nat → Bool} (model : es.Holds a) :
    (CoverEliminate.Clauses.decode (withTape (prepareFrame es) ts)).eval a = true ↔
      ∀ t ∈ ts,read (t.1.filter a) t = 0 := by
  have value (t : Table) (ht : t ∈ ts) :
      (CoverEliminate.Clauses.emit (correction (prepareFrame es) t)).eval a = true ↔
        read (t.1.filter a) t = 0 := by
    let new := correction (prepareFrame es) t
    have stays : new ∈ withTape (prepareFrame es) ts := List.mem_map_of_mem ht
    have readSame : read (new.1.filter a) new = read ((names ts).filter a) new := by
      unfold read
      rw [project_congr]
      intro x hx
      have old : x ∈ t.1 := (support_sublist (width t ht)).subset hx
      simp [hx,mem_names.mpr ⟨t,ht,old⟩]
    rw [CoverEliminate.Clauses.emit_exact (withTape_bounded width new stays) a,readSame]
    exact correction_read_with extendsFrame ht (width t ht) model
  simp only [CoverEliminate.Clauses.decode,withTape,CNF.eval_eq_true_iff,List.forall_mem_flatMap,
    List.forall_mem_map]
  exact forall_congr' (fun t => forall_congr' (fun ht => (CNF.eval_eq_true_iff ..).symm.trans (value t ht)))

private theorem realized {ts : Network} (width : Polarity.Bounded ts) {a : Nat → Bool}
    (model : (frame ts).Holds a) :
    (CoverEliminate.Clauses.decode (corrections ts)).eval a = true ↔
      ∀ t ∈ ts,read (t.1.filter a) t = 0 :=
  withFrame_read (fun _ h => h) width model

theorem model_exact {ts : Network} (width : Polarity.Bounded ts) (a : Nat → Bool) :
    ((frame ts).Holds a ∧ (CoverEliminate.Clauses.decode (corrections ts)).eval a = true) ↔
      energy ts ((names ts).filter a) ≤ 0 := by
  have same : (∀ t ∈ ts,read (t.1.filter a) t = 0) ↔ energy ts ((names ts).filter a) ≤ 0 := by
    simp only [Nat.le_zero,energy,List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map]
    exact forall_congr' (fun t => forall_congr' (fun ht => by rw [projections_agree ht a]))
  constructor
  · rintro ⟨model,checks⟩
    exact same.mp ((realized width model).mp checks)
  · intro ok
    have all := same.mpr ok
    have model := frame_sound width all
    exact ⟨model,(realized width model).mpr all⟩

#print axioms separates_iff_function
#print axioms support_sublist
#print axioms support_separates
#print axioms corrections_bounded
#print axioms correction_read
#print axioms model_exact
#print axioms withTape_bounded
#print axioms correction_read_with
#print axioms withFrame_read

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineFrame
