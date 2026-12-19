import ResidualGuardedParityDelayedSyndromeQuotient
import ResidualAffineClauseVolume

/-! Build each period coset as an affine system and substitute the quotient rows. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Periods (linear homogeneous)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity

def decode (s : Bits) : Assignment := fun i => s[i]?.getD false

def code (n : Nat) (a : Assignment) : Bits := (List.range n).map a

theorem code_length (n : Nat) (a : Assignment) : (code n a).length = n := by simp [code]

private theorem code_at (n : Nat) (a : Assignment) (i : Nat) (hi : i < (code n a).length) :
    (code n a)[i] = a i := by simp [code]

theorem code_decode (s : Bits) : code s.length (decode s) = s := by
  apply List.ext_getElem (code_length ..)
  intro i hi hj
  rw [code_at _ _ i hi]
  simp only [decode,List.getElem?_eq_getElem hj,Option.getD_some]

theorem code_shift (n : Nat) (a d : Assignment) : code n (shift a d) = add (code n a) (code n d) := by
  apply List.ext_getElem
  · simp [add,List.length_zipWith,code_length]
  · intro i hi hj
    rw [code_at _ _ i hi]
    simp only [add,List.getElem_zipWith,code_at,shift]

theorem decode_add {s t : Bits} (same : s.length = t.length) :
    decode (add s t) = shift (decode s) (decode t) := by
  funext i
  by_cases inside : i < s.length
  · have insideT : i < t.length := same ▸ inside
    simp only [decode,shift,add,List.getElem?_zipWith,List.getElem?_eq_getElem inside,
      List.getElem?_eq_getElem insideT,Option.getD_some]
  · have outsideT : ¬ i < t.length := same ▸ inside
    have es : s[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)
    have et : t[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt outsideT)
    simp [decode,shift,add,List.getElem?_zipWith,es,et]
    rfl

def fiber (s : Bits) : Equations := (List.range s.length).map (fun i => pin (i,decode s i))

theorem fiber_exact (s : Bits) (a : Assignment) : (fiber s).Holds a ↔ code s.length a = s := by
  simp only [fiber,AffineSystem.Holds,List.forall_mem_map,AffineClauseVolume.pin_holds]
  constructor
  · intro hits
    calc
      code s.length a = code s.length (decode s) := List.map_congr_left hits
      _ = s := code_decode s
  · intro same i hi
    have width : i < s.length := List.mem_range.mp hi
    have seen := congrArg (fun p : Bits => p[i]?) same
    have codeWidth : i < (code s.length a).length := (code_length ..).symm ▸ width
    simpa only [decode,List.getElem?_eq_getElem codeWidth,List.getElem?_eq_getElem width,
      code_at,Option.some.injEq,Option.getD_some] using seen

def translatedRows (F : Equations) (d : Assignment) : Equations :=
  F.map (fun e => ⟨e.vars,e.rhs+linear e.vars d⟩)

theorem translatedRows_exact (F : Equations) (d a : Assignment) :
    (translatedRows F d).Holds a ↔ F.Holds (shift a d) := by
  simp only [translatedRows,AffineSystem.Holds,List.forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  change linear e.vars a = e.rhs+linear e.vars d ↔ linear e.vars (shift a d) = e.rhs
  rw [linear_shift]
  have cancel (x y z : Bool) : x=y+z ↔ x+z=y := by cases x <;> cases y <;> cases z <;> decide
  exact cancel _ _ _

def grow (F : Equations) (t : Bits) : Equations := Parallels.join F (translatedRows F (decode t))

theorem grow_exact (F : Equations) (t : Bits) (live : ∃ a, F.Holds a) (a : Assignment) :
    (grow F t).Holds a ↔ F.Holds a ∨ F.Holds (shift a (decode t)) := by
  have same : Parallels.directions (translatedRows F (decode t)) = Parallels.directions F := by
    simp only [translatedRows,Parallels.directions,List.map_map]
    rfl
  have parallel : Parallels.parallel F (translatedRows F (decode t)) = true :=
    (Parallels.parallel_exact ..).mpr (fun _ => by rw [same])
  have live' : XORSAT.solve (translatedRows F (decode t)) = true := by
    obtain ⟨b,hb⟩ := live
    apply (XORSAT.solve_eq_true_iff ..).mpr
    refine ⟨shift b (decode t),(translatedRows_exact ..).mpr ?_⟩
    simpa only [shift_twice] using hb
  rw [grow,Parallels.join_exact _ _ parallel live',translatedRows_exact]

def close (F : Equations) (ts : List Bits) : Equations := ts.foldl grow F

theorem close_extends (F : Equations) (ts : List Bits) (a : Assignment) (sat : F.Holds a) :
    (close F ts).Holds a := by
  induction ts generalizing F with
  | nil => exact sat
  | cons t ts ih => exact ih _ ((grow_exact F t ⟨a,sat⟩ a).mpr (.inl sat))

theorem close_count (F : Equations) (ts : List Bits) : (close F ts).length ≤ F.length := by
  induction ts generalizing F with
  | nil => rfl
  | cons t ts ih => exact (ih (grow F t)).trans (Parallels.join_count ..)

private theorem shift_exchange (a d e : Assignment) : shift (shift a d) e = shift (shift a e) d := by
  funext i
  change (a i + d i) + e i = (a i + e i) + d i
  rw [add_right_comm]

private def Invariant (F : Equations) (d : Assignment) : Prop := ∀ a, F.Holds a ↔ F.Holds (shift a d)

private theorem grow_preserves (F : Equations) (t : Bits) (d : Assignment) (live : ∃ a, F.Holds a)
    (prior : Invariant F d) : Invariant (grow F t) d := by
  intro a
  rw [grow_exact F t live a,grow_exact F t live (shift a d),shift_exchange a d (decode t)]
  exact or_congr (prior a) (prior (shift a (decode t)))

private theorem grow_invariant (F : Equations) (t : Bits) (live : ∃ a, F.Holds a) :
    Invariant (grow F t) (decode t) := by
  intro a
  rw [grow_exact F t live a,grow_exact F t live (shift a (decode t)),shift_twice,or_comm]

theorem close_invariant (F : Equations) (ts : List Bits) (live : ∃ a, F.Holds a) (t : Bits)
    (prior : Invariant F (decode t) ∨ t ∈ ts) : Invariant (close F ts) (decode t) := by
  induction ts generalizing F with
  | nil => exact prior.resolve_right List.not_mem_nil
  | cons u ts ih =>
    have nextLive : ∃ a, (grow F u).Holds a := by
      obtain ⟨a,ha⟩ := live
      exact ⟨a,(grow_exact F u ⟨a,ha⟩ a).mpr (.inl ha)⟩
    apply ih (grow F u) nextLive
    rcases prior with inv | seen
    · exact .inl (grow_preserves F u (decode t) live inv)
    · rcases List.mem_cons.mp seen with rfl | tail
      · exact .inl (grow_invariant F t live)
      · exact .inr tail

theorem close_on_points (f : Factor) (ts : List Bits) (allowed : ts ⊆ periods f) (F : Equations)
    (live : ∃ a, F.Holds a) (prior : ∀ a, F.Holds a → code (basis f).length a ∈ points f)
    (a : Assignment) (sat : (close F ts).Holds a) : code (basis f).length a ∈ points f := by
  induction ts generalizing F with
  | nil => exact prior a sat
  | cons t ts ih =>
    have nextLive : ∃ a, (grow F t).Holds a := by
      obtain ⟨b,hb⟩ := live
      exact ⟨b,(grow_exact F t ⟨b,hb⟩ b).mpr (.inl hb)⟩
    refine ih (fun _ h => allowed (List.mem_cons_of_mem _ h)) (grow F t) nextLive ?_ sat
    intro b hb
    rcases (grow_exact F t live b).mp hb with here | moved
    · exact prior b here
    · have ht := allowed (List.mem_cons_self : t ∈ t::ts)
      have size := period_width ht
      have seen := prior (shift b (decode t)) moved
      rw [code_shift,show code (basis f).length (decode t) = t by rw [← size,code_decode]] at seen
      exact (period_moves ht ((code_length ..).trans size.symm)).mpr seen

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient
