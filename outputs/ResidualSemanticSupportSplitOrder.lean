import ResidualSemanticSupportSplitDecodeTseitin

/-! Restore the order of standard split paths using only the names of their shared literals. -/
namespace CanonicalResidual.SemanticSupport.SplitOrder

open Cslib.Logic.PL Cslib.Complexity
open SplitDecode (original)

def auxiliary (r : Clause Nat) (sign : Bool) : Option Nat :=
  (r.find? fun l => !original l.1 && (l.2 == sign)).map Prod.fst

def key (r : Clause Nat) : Option (Nat × Nat) :=
  match auxiliary r false with
  | some v => let p := Nat.unpair (v / 2); some (p.1,p.2 + 1)
  | none => (auxiliary r true).map fun v => ((Nat.unpair (v / 2)).1,0)

def group (r : Clause Nat) : Option Nat := (key r).map Prod.fst

def position (r : Clause Nat) : Nat := ((key r).map Prod.snd).getD 0

def tagged (f : CNF Nat) (i : Nat) : CNF Nat := f.filter fun r => group r == some i

def ordered (f : CNF Nat) (i : Nat) : CNF Nat :=
  (tagged f i).insertionSort fun r s => position r ≤ position s

def placeholder : Clause Nat := [(0,true),(0,false)]

def slot (f : CNF Nat) (i : Nat) : CNF Nat :=
  let rows := ordered f i
  if rows.isEmpty then [placeholder] else rows

def short (f : CNF Nat) : CNF Nat := f.filter fun r => (group r).isNone

def layout (f : CNF Nat) : CNF Nat := (List.range f.length).flatMap (slot f) ++ short f

def bounded (f : CNF Nat) : Bool := f.all fun r => ((group r).map fun i => decide (i < f.length)).getD true

def cleaned (f : CNF Nat) : CNF Nat := f.filter (· != placeholder)

def recover (f : CNF Nat) : Option (CNF Nat) :=
  if bounded f then (SplitDecode.checkedRecover (layout f)).map cleaned else none

private theorem placeholder_eval (a : Nat → Bool) : placeholder.eval a = true := by
  cases h : a 0 <;> simp [placeholder,Clause.eval_cons,Literal.eval,h]

private theorem mem_ordered (f : CNF Nat) (i : Nat) (r : Clause Nat) :
    r ∈ ordered f i ↔ r ∈ f ∧ group r = some i := by
  rw [ordered,(List.perm_insertionSort _ _).mem_iff]
  simp [tagged]

theorem layout_eval {f : CNF Nat} (bound : bounded f = true) (a : Nat → Bool) :
    (layout f).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff a _,CNF.eval_eq_true_iff a f]
  constructor
  · intro sat r hr
    apply sat r
    cases hg : group r with
    | none => exact List.mem_append_right _ (List.mem_filter.mpr ⟨hr,by simp [hg]⟩)
    | some i =>
      have inside : i < f.length := by
        have h := List.all_eq_true.mp bound r hr
        change ((group r).map (fun j => decide (j < f.length))).getD true = true at h
        simpa [hg] using h
      have used := (mem_ordered f i r).mpr ⟨hr,hg⟩
      have nonempty : (ordered f i).isEmpty = false := by
        cases ho : ordered f i <;> simp_all
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr inside,by simpa [slot,nonempty]⟩)
  · intro sat r hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp h
      unfold slot at used
      dsimp only at used
      split at used
      · obtain rfl := List.mem_singleton.mp used
        exact placeholder_eval a
      · exact sat _ ((mem_ordered f i r).mp used).1
    · exact sat _ (List.mem_filter.mp h).1

theorem cleaned_eval (f : CNF Nat) (a : Nat → Bool) : (cleaned f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff a _,CNF.eval_eq_true_iff a f]
  refine ⟨fun sat r hr => ?_,fun sat r hr => sat r (List.mem_filter.mp hr).1⟩
  by_cases h : r = placeholder
  · exact h ▸ placeholder_eval a
  · exact sat r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)

theorem recover_sat {f g : CNF Nat} (h : recover f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  unfold recover at h
  split at h
  · rename_i bound
    cases r : SplitDecode.checkedRecover (layout f) with
    | none => simp [r] at h
    | some wide =>
      have same := SplitDecode.checkedRecover_image r
      have eq : cleaned wide = g := by simpa [r] using h
      have cleared : (cleaned wide).Satisfiable ↔ wide.Satisfiable := by
        simp only [CNF.Satisfiable,cleaned_eval]
      have splitSat : (toThreeSAT wide).Satisfiable ↔ wide.Satisfiable := by
        rw [toThreeSAT,CNF.satisfiable_relabel splitVarToNat_injective,CNF.satisfiable_to3CNF]
      have sat : (layout f).Satisfiable ↔ f.Satisfiable := exists_congr (layout_eval bound)
      exact eq ▸ cleared.trans (splitSat.symm.trans (same ▸ sat))
  · contradiction

def attempt (f : CNF Nat) : Option Bool := (recover f).bind ParityCatalog.attempt

theorem attempt_sound {f : CNF Nat} {b : Bool} (h : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases r : recover f with
  | none => simp [attempt,r] at h
  | some g =>
    have ans : ParityCatalog.attempt g = some b := by simpa [attempt,r] using h
    exact (ParityCatalog.attempt_sound ans).trans (recover_sat r)

end CanonicalResidual.SemanticSupport.SplitOrder
