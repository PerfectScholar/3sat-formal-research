import ResidualProbeSharedSeedPairCoverEliminateHeldOrderNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Polarity

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 20000
set_option maxHeartbeats 4400000

abbrev Names := List Nat
abbrev Pins := Names × Names
abbrev Bounded (ts : Network) := ∀ t ∈ ts,t.1.length ≤ 3

def force (picked : Names) (v : Nat) (bit : Bool) : Names :=
  if bit then v :: picked else picked.filter (· != v)

def preserves (t : Table) (v : Nat) (bit : Bool) : Bool :=
  (Pendant.alternatives 3 t.1).all fun key =>
    read key t != 0 || read (force key v bit) t == 0

def safe (ts : Network) (v : Nat) (bit : Bool) : Bool :=
  (bucket ts v).all fun t => preserves t v bit

def fixes (ts : Network) : Pins :=
  let vs := names ts
  (vs.filter (fun v => safe ts v false),vs.filter (fun v => safe ts v true))

def patch (pins : Pins) (picked : Names) : Names :=
  pins.2 ++ picked.filter (fun v => !pins.1.contains v)

def trim (pins : Pins) (scope : Names) : Names :=
  scope.filter (fun v => !(pins.1.contains v || pins.2.contains v))

def foldTable (pins : Pins) (t : Table) : Table :=
  tableOf 3 (trim pins t.1) (fun picked => read (patch pins picked) t)

def compress (ts : Network) : Network :=
  let pins := fixes ts
  ts.map (foldTable pins)

private def Zero (ts : Network) (picked : Names) : Prop :=
  ∀ t ∈ ts,read picked t = 0

private theorem zero_iff (ts : Network) (picked : Names) :
    Zero ts picked ↔ energy ts picked ≤ 0 := by
  rw [Nat.le_zero]
  simp only [Zero,energy,List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map]

private theorem zero_congr {ts : Network} {a b : Names}
    (agree : ∀ x : Nat,x ∈ a ↔ x ∈ b) : Zero ts a ↔ Zero ts b := by
  rw [zero_iff,zero_iff,energy_congr (fun x _ => agree x)]

private theorem force_agrees {a b : Names} {s : Names}
    (agree : ∀ x ∈ s,x ∈ a ↔ x ∈ b) (v : Nat) (bit : Bool) :
    ∀ x ∈ s,x ∈ force a v bit ↔ x ∈ force b v bit := by
  intro x hx
  cases bit <;> simp [force,agree x hx]

private theorem preserves_sound {t : Table} {v : Nat} {bit : Bool} {picked : Names}
    (small : t.1.length ≤ 3) (rule : preserves t v bit = true)
    (good : read picked t = 0) : read (force picked v bit) t = 0 := by
  let key := project t.1 picked
  have member : key ∈ Pendant.alternatives 3 t.1 := by
    rw [Pendant.alternatives_complete small]
    exact List.mem_sublists'.mpr List.filter_sublist
  have agree : ∀ x ∈ t.1,x ∈ key ↔ x ∈ picked := by
    intro x hx
    simp [key,project,hx]
  have before : read key t = read picked t := by
    unfold read
    rw [project_congr agree]
  have after : read (force key v bit) t = read (force picked v bit) t := by
    unfold read
    rw [project_congr (force_agrees agree v bit)]
  have result := List.all_eq_true.mp rule key member
  rw [before,after,good] at result
  simpa using result

private theorem safe_sound {ts : Network} {v : Nat} {bit : Bool} {picked : Names}
    (width : Bounded ts) (checked : safe ts v bit = true) (good : Zero ts picked) :
    Zero ts (force picked v bit) := by
  intro t ht
  by_cases seen : v ∈ t.1
  · exact preserves_sound (width t ht)
      (List.all_eq_true.mp checked t (mem_bucket.mpr ⟨ht,seen⟩)) (good t ht)
  · have unchanged : project t.1 (force picked v bit) = project t.1 picked := by
      apply project_congr
      intro x hx
      have different : x ≠ v := fun eq => seen (eq ▸ hx)
      cases bit <;> simp [force,different]
    simpa only [read,unchanged] using good t ht

private theorem patch_mem (pins : Pins) (picked : Names) (x : Nat) :
    x ∈ patch pins picked ↔ x ∈ pins.2 ∨ x ∈ picked ∧ x ∉ pins.1 := by
  simp [patch]

private theorem patch_off {ts : Network} {off picked : Names} (width : Bounded ts)
    (accepted : ∀ v ∈ off,safe ts v false = true) (good : Zero ts picked) :
    Zero ts (patch (off,[]) picked) := by
  induction off with
  | nil => simpa [patch] using good
  | cons v tail ih =>
    have step := safe_sound width (accepted v (by simp)) (ih (fun x hx => accepted x (by simp [hx])))
    refine (zero_congr (fun x => ?_)).mp step
    simp only [force,patch_mem,List.mem_filter,List.not_mem_nil,false_or,List.mem_cons,
      Bool.false_eq_true,ite_false,bne_iff_ne,not_or]
    tauto

private theorem patch_on {ts : Network} {off on picked : Names} (width : Bounded ts)
    (accepted : ∀ v ∈ on,safe ts v true = true)
    (good : Zero ts (patch (off,[]) picked)) :
    Zero ts (patch (off,on) picked) := by
  induction on with
  | nil => exact good
  | cons v tail ih =>
    have step := safe_sound width (accepted v (by simp)) (ih (fun x hx => accepted x (by simp [hx])))
    refine (zero_congr (fun x => ?_)).mp step
    simp [force,patch_mem,or_assoc]

private theorem fold_read (pins : Pins) (t : Table) (picked : Names) (small : t.1.length ≤ 3) :
    read picked (foldTable pins t) = read (patch pins picked) t := by
  have shorter : (trim pins t.1).length ≤ t.1.length := List.length_filter_le ..
  rw [foldTable,tableOf_read (shorter.trans small)]
  unfold read
  congr 1
  apply project_congr
  intro x hx
  rw [patch_mem,patch_mem]
  by_cases on : x ∈ pins.2 <;> by_cases off : x ∈ pins.1 <;>
    simp [project,trim,hx,on,off]

theorem compress_exact {ts : Network} (width : Bounded ts) :
    Within 0 (compress ts) ↔ Within 0 ts := by
  let pins := fixes ts
  have law (picked : Names) : Zero (compress ts) picked ↔ Zero ts (patch pins picked) := by
    constructor
    · intro valid t ht
      rw [← fold_read pins t picked (width t ht)]
      exact valid _ (List.mem_map_of_mem ht)
    · intro valid t ht
      obtain ⟨orig,member,rfl⟩ := List.mem_map.mp ht
      rw [fold_read pins orig picked (width orig member)]
      exact valid orig member
  constructor
  · rintro ⟨picked,good⟩
    exact ⟨patch pins picked,(zero_iff ..).mp ((law picked).mp ((zero_iff ..).mpr good))⟩
  · rintro ⟨picked,good⟩
    have off (v : Nat) (hv : v ∈ pins.1) : safe ts v false = true := (List.mem_filter.mp hv).2
    have on (v : Nat) (hv : v ∈ pins.2) : safe ts v true = true := (List.mem_filter.mp hv).2
    have fixed := patch_on width on (patch_off width off ((zero_iff ..).mpr good))
    exact ⟨picked,(zero_iff ..).mp ((law picked).mpr fixed)⟩

theorem compress_bounded {ts : Network} (width : Bounded ts) : Bounded (compress ts) := by
  intro t ht
  obtain ⟨orig,member,rfl⟩ := List.mem_map.mp ht
  exact (List.length_filter_le ..).trans (width orig member)

#print axioms compress_exact
#print axioms compress_bounded

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Polarity
