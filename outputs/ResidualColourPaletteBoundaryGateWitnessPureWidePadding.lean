import ResidualColourPaletteBoundaryGateWitnessBinaryCascade
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPureWide

open Cslib.Logic.PL Cslib.Complexity
open WitnessDefault (ChoiceRow)

set_option maxRecDepth 6500
set_option maxHeartbeats 1450000

def original (p : Literal Nat) : Literal Nat := (p.1+4,p.2)
def renamed (f : CNF Nat) : CNF Nat := f.map (List.map original)

def fillers : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def rowAt (p : Literal Nat) (ij : Nat × Nat) : ChoiceRow :=
  [p,(ij.1,true),(ij.2,true)]

def attach (p : Literal Nat) : CNF Nat :=
  (fillers.filter fun ij => ij.1 != p.1 && ij.2 != p.1).map (rowAt p)

def attachments (v : Nat) : CNF Nat := attach (v,false) ++ attach (v,true)

def padding (f : CNF Nat) : CNF Nat := (f.distinctVars ++ [0,1,2,3]).flatMap attachments
def padded (f : CNF Nat) : CNF Nat := renamed f ++ padding (renamed f)

theorem attachment_mem {p : Literal Nat} {ij : Nat × Nat}
    (inPool : ij ∈ fillers) (left : ij.1 ≠ p.1) (right : ij.2 ≠ p.1) :
    rowAt p ij ∈ attach p :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨inPool,Bool.and_eq_true_iff.mpr
    ⟨bne_iff_ne.mpr left,bne_iff_ne.mpr right⟩⟩)

private theorem filler_shape {ij : Nat × Nat} (h : ij ∈ fillers) : ij.1 < ij.2 ∧ ij.2 < 4 := by
  obtain ⟨i,j⟩ := ij
  simp only [fillers,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem attach_shape {p : Literal Nat} {r : ChoiceRow} (used : r ∈ attach p) :
    r.IsExactThreeDistinct := by
  obtain ⟨ij,hi,rfl⟩ := List.mem_map.mp used
  obtain ⟨inPool,excluded⟩ := List.mem_filter.mp hi
  have ⟨left,right⟩ := Bool.and_eq_true_iff.mp excluded
  have apart := (filler_shape inPool).1.ne
  simp [Clause.IsExactThreeDistinct,rowAt,(bne_iff_ne.mp left).symm,(bne_iff_ne.mp right).symm,apart]

private theorem renamed_shape {f : CNF Nat} (proper : f.IsExactThreeDistinct) :
    (renamed f).IsExactThreeDistinct := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨width,distinct⟩ := proper q hq
  refine ⟨by simpa using width,?_⟩
  simpa only [List.map_map,Function.comp_def,original] using
    distinct.map (f := fun v : Nat => v+4) (fun a b h => by
      change a+4 = b+4 at h
      omega)

theorem padded_shape {f : CNF Nat} (proper : f.IsExactThreeDistinct) :
    (padded f).IsExactThreeDistinct := by
  intro r hr
  rcases List.mem_append.mp hr with core | extra
  · exact renamed_shape proper _ core
  · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp extra
    exact (List.mem_append.mp inside).elim attach_shape attach_shape

private theorem pad_value {a : Nat → Bool} (fixed : ∀ n < 4,a n = true)
    {f : CNF Nat} {r : ChoiceRow} (hr : r ∈ padding f) : r.eval a = true := by
  obtain ⟨v,_,present⟩ := List.mem_flatMap.mp hr
  have used : ∃ p : Literal Nat,r ∈ attach p :=
    (List.mem_append.mp present).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨p,hp⟩ := used
  obtain ⟨ij,hi,rfl⟩ := List.mem_map.mp hp
  have small := (filler_shape (List.mem_filter.mp hi).1).2
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(ij.2,true),by simp [rowAt],fixed _ small⟩

private theorem renamed_eval (f : CNF Nat) (a : Nat → Bool) :
    (renamed f).eval a = true ↔ f.eval (fun v => a (v+4)) = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  have row_eq (r : ChoiceRow) :
      Clause.eval a (r.map original) = true ↔ r.eval (fun v => a (v+4)) = true := by
    simp only [Clause.eval_eq_true_iff,List.mem_map]
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,yes⟩
      exact ⟨p,hp,yes⟩
    · rintro ⟨p,hp,yes⟩
      exact ⟨original p,⟨p,hp,rfl⟩,yes⟩
  exact ⟨fun h r hr => (row_eq r).mp (h _ (List.mem_map_of_mem hr)),fun h r hr => by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact (row_eq _).mpr (h _ hu)⟩

theorem padded_exact (f : CNF Nat) : (padded f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun v => a (v+4),(renamed_eval f a).mp ((CNF.eval_eq_true_iff ..).mpr ?_)⟩
    exact fun r hr => (CNF.eval_eq_true_iff ..).mp ha _ (List.mem_append_left _ hr)
  · rintro ⟨a,ha⟩
    let shifted (v : Nat) := if v < 4 then true else a (v-4)
    have fixed : ∀ v < 4,shifted v = true := by intro v hv; simp [shifted,hv]
    have cast : (fun v => shifted (v+4)) = a := by
      funext v
      simp [shifted,show ¬ v+4 < 4 by omega]
    have main := (renamed_eval f shifted).mpr (cast.symm ▸ ha)
    refine ⟨shifted,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    exact (List.mem_append.mp hr).elim (fun h => (CNF.eval_eq_true_iff ..).mp main _ h)
      (pad_value fixed)

def ThreeHosts (f : CNF Nat) (p : Literal Nat) : Prop :=
  ∃ a ∈ f,∃ b ∈ f,∃ c ∈ f,p ∈ a ∧ p ∈ b ∧ p ∈ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem lift_attached {f : CNF Nat} {p : Literal Nat}
    (name : p.1 ∈ f.distinctVars ++ [0,1,2,3]) {r : ChoiceRow} (hr : r ∈ attach p) :
    r ∈ padding f := by
  refine List.mem_flatMap.mpr ⟨p.1,name,?_⟩
  rcases p with ⟨v,s⟩
  cases s
  · exact List.mem_append_left _ hr
  · exact List.mem_append_right _ hr

private theorem rowAt_inj {p : Literal Nat} : Function.Injective (rowAt p) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  simpa [rowAt] using h

private theorem three_of_fillers {f g : CNF Nat} {p : Literal Nat}
    (key : p.1 ∈ f.distinctVars ++ [0,1,2,3])
    {a b c : Nat × Nat}
    (ha : rowAt p a ∈ attach p) (hb : rowAt p b ∈ attach p) (hc : rowAt p c ∈ attach p)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ThreeHosts (g ++ padding f) p := by
  refine ⟨_,List.mem_append_right _ (lift_attached key ha),_,List.mem_append_right _ (lift_attached key hb),
    _,List.mem_append_right _ (lift_attached key hc),by simp [rowAt],by simp [rowAt],by simp [rowAt],?_⟩
  exact ⟨fun h => ab (rowAt_inj h),fun h => ac (rowAt_inj h),fun h => bc (rowAt_inj h)⟩

private theorem padding_hosts {f g : CNF Nat} {p : Literal Nat}
    (key : p.1 ∈ f.distinctVars ++ [0,1,2,3]) : ThreeHosts (g ++ padding f) p := by
  by_cases h0 : p.1 = 0
  · apply three_of_fillers key (a := (1,2)) (b := (1,3)) (c := (2,3))
    all_goals first | apply attachment_mem <;> (try rw [h0]) <;> decide | decide
  · by_cases h1 : p.1 = 1
    · apply three_of_fillers key (a := (0,2)) (b := (0,3)) (c := (2,3))
      all_goals first | apply attachment_mem <;> (try rw [h1]) <;> decide | decide
    · by_cases h2 : p.1 = 2
      · apply three_of_fillers key (a := (0,1)) (b := (0,3)) (c := (1,3))
        all_goals first | apply attachment_mem <;> (try rw [h2]) <;> decide | decide
      · apply three_of_fillers key (a := (0,1)) (b := (0,2)) (c := (1,2))
        all_goals first
          | (apply attachment_mem <;> first | decide | exact Ne.symm h0 | exact Ne.symm h1 | exact Ne.symm h2)
          | decide

theorem hosts_of_padded {f : CNF Nat} {p : Literal Nat} (used : p ∈ (padded f).flatten) :
    ThreeHosts (padded f) (p.1,!p.2) := by
  apply padding_hosts
  obtain ⟨r,hr,hp⟩ := List.mem_flatten.mp used
  rcases List.mem_append.mp hr with core | extra
  · exact List.mem_append_left _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,core,p.2,hp⟩))
  · obtain ⟨v,hv,inGroup⟩ := List.mem_flatMap.mp extra
    have seen : ∃ t : Literal Nat,t.1 = v ∧ r ∈ attach t :=
      (List.mem_append.mp inGroup).elim (fun h => ⟨_,rfl,h⟩) (fun h => ⟨_,rfl,h⟩)
    obtain ⟨t,rfl,ht⟩ := seen
    obtain ⟨ij,hi,rfl⟩ := List.mem_map.mp ht
    have bounds := filler_shape (List.mem_filter.mp hi).1
    simp only [rowAt,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hv
    all_goals
      apply List.mem_append_right
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega

theorem padded_nonempty (f : CNF Nat) : padded f ≠ [] := by
  have key : (0 : Nat) ∈ (renamed f).distinctVars ++ [0,1,2,3] := by simp
  obtain ⟨r,hr,_⟩ := padding_hosts (g := renamed f) (p := (0,true)) key
  change r ∈ padded f at hr
  exact fun empty => List.not_mem_nil (empty ▸ hr)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPureWide
