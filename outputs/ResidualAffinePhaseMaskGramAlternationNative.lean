import ResidualAffinePhaseMaskGramAlternationBound
import ResidualAffinePhaseMaskGramDifferenceNative

/-! A bounded accumulator certifies the native time of the complete recognizer.
Only the original table and one compact envelope enter each hull call. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encNames)

set_option maxHeartbeats 1600000

abbrev Levels := List Equations
abbrev Active := Bool × (Bool × Levels)
abbrev State := Option Active

def ambient (rev : Levels) : Equations := rev.headD []

def update (ts : Table) (st : Active) : State :=
  let current := ambient st.2.2
  if st.1 then some st
  else
    match Support.hull (region ts current st.2.1) with
    | none => some (true,st.2)
    | some H =>
      if !st.2.2.isEmpty && same H current then none
      else some (false,(!st.2.1,H::st.2.2))

def tick (ts : Table) (state : State) : State := state.bind (update ts)

def finish (state : State) : Option Levels :=
  state.bind fun st => if st.1 then some st.2.2.reverse else none

def rounds (ts : Table) : List Bool :=
  true :: true :: true :: (Support.names ts).map (fun _ => true)

def execute (ts : Table) : Option Levels :=
  finish ((rounds ts).foldl (fun state _ => tick ts state) (some (false,(false,[]))))

private theorem fold_none (ts : Table) (todo : List Bool) :
    todo.foldl (fun state _ => tick ts state) none = none := by
  induction todo with
  | nil => rfl
  | cons _ tail ih => exact ih

private theorem fold_done (ts : Table) (todo : List Bool) (st : Bool × Levels) :
    todo.foldl (fun state _ => tick ts state) (some (true,st)) = some (true,st) := by
  induction todo with
  | nil => rfl
  | cons _ tail ih => exact ih

private theorem run_count (ts : Table) (todo : List Bool) (n : Nat)
    (len : todo.length = n + 1) (rev : Levels) (flip : Bool) :
    finish (todo.foldl (fun state _ => tick ts state) (some (false,(flip,rev)))) =
      (collect ts n (ambient rev) flip rev.isEmpty).map (rev.reverse ++ ·) := by
  induction n generalizing todo rev flip with
  | zero =>
    obtain ⟨_,tail,rfl⟩ := List.exists_cons_of_ne_nil (l := todo) (by
      intro h
      simp [h] at len)
    have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst tail
    cases h : Support.hull (region ts (ambient rev) flip) with
    | none => simp [tick,update,finish,collect,h]
    | some H =>
      cases w : (!rev.isEmpty && same H (ambient rev)) <;>
        simp [tick,update,finish,collect,h,w]
  | succ n ih =>
    obtain ⟨_,tail,rfl⟩ := List.exists_cons_of_ne_nil (l := todo) (by
      intro h
      simp [h] at len)
    have length : tail.length = n + 1 := by simpa using len
    cases h : Support.hull (region ts (ambient rev) flip) with
    | none =>
      have tickEq : tick ts (some (false,(flip,rev))) = some (true,(flip,rev)) := by
        simp [tick,update,h]
      rw [List.foldl_cons,tickEq,fold_done,collect,h]
      simp [finish]
    | some H =>
      cases w : (!rev.isEmpty && same H (ambient rev)) with
      | true =>
        have tickEq : tick ts (some (false,(flip,rev))) = none := by
          simp [tick,update,h,w]
        rw [List.foldl_cons,tickEq,fold_none,collect,h]
        simp [finish,w]
      | false =>
        have tickEq : tick ts (some (false,(flip,rev))) = some (false,(!flip,H::rev)) := by
          simp [tick,update,h,w]
        rw [List.foldl_cons,tickEq,collect,h]
        simp only [w,Bool.false_eq_true,ite_false]
        rw [ih tail length (H::rev) (!flip)]
        change (collect ts n H (!flip) false).map ((H::rev).reverse ++ ·) =
          ((collect ts n H (!flip) false).map (H :: ·)).map (rev.reverse ++ ·)
        cases collect ts n H (!flip) false <;> simp [List.append_assoc]

theorem execute_eq_recover (ts : Table) : execute ts = recover ts := by
  unfold execute
  rw [run_count ts (rounds ts) ((Support.names ts).length+2) (by simp [rounds])]
  simp [recover,recognize,ambient]

private abbrev T := encTable
private abbrev G := encSystem
private abbrev B := encBool
private abbrev N := encNat
private abbrev NS := encNames
private abbrev L := encList G
private abbrev F := encPair B (encPair B L)
private abbrev S := encOption F

attribute [local irreducible] Support.masked defect in
private theorem region_poly : ComputableInPolyTime (fun p : Table × (Equations × Bool) =>
    region p.1 p.2.1 p.2.2) (encPair T (encPair G B)) T := by
  let frame := snd T (encPair G B)
  let inside := Support.masked_poly.comp ((fst T (encPair G B)).prod frame.fst')
  let extra := frame.fst'.prod (const (1 : Int) (encOut := encIntBin))
  exact frame.snd'.ite (defect_poly.comp (inside.prod extra)) inside

private theorem ambient_poly : ComputableInPolyTime ambient L G := by
  have prog := optionElimWithInput (body := fun (_ : Levels) (h : Equations) => h)
    (head? G) (const ([] : Equations)) (snd L G)
  exact prog.of_enc_eq (fun rev => by cases rev <;> rfl)

attribute [local irreducible] Support.hull region ambient in
private theorem update_poly : ComputableInPolyTime (fun p : Table × Active => update p.1 p.2)
    (encPair T F) S := by
  let arg := encPair T F
  let st := snd T F
  let live := st.snd'
  let rev := live.snd'
  let now := ambient_poly.comp rev
  have hull := Support.hull_poly.comp (region_poly.comp ((fst T F).prod (now.prod live.fst')))
  let incoming := snd arg G
  let prev := (fst arg G).snd'.snd'
  have empty : ComputableInPolyTime (List.isEmpty (α := Equations)) L B := by fun_prop
  have eq := same_poly.comp (incoming.prod (now.comp (fst arg G)))
  have stall := bool_and.comp ((bool_not.comp (empty.comp prev.snd')).prod eq)
  have add := (optionSome F).comp ((const false).prod
    ((bool_not.comp prev.fst').prod (cons' incoming prev.snd')))
  have notDone := optionElimWithInput (body := fun p : Table × Active => fun H : Equations =>
    if !p.2.2.2.isEmpty && same H (ambient p.2.2.2) then none
    else some (false,(!p.2.2.1,H::p.2.2.2))) hull
    ((optionSome F).comp ((const true).prod live)) (stall.ite (const none) add)
  have prog := st.fst'.ite ((optionSome F).comp st) notDone
  exact prog.of_enc_eq (fun p => by
    unfold update
    cases h : Support.hull (region p.1 (ambient p.2.2.2) p.2.2.1) <;>
      simp [Function.comp_apply,Option.elim,h])

private theorem tick_poly : ComputableInPolyTime (fun p : Table × State => tick p.1 p.2)
    (encPair T S) S := by
  have prog := optionElimWithInput (body := fun p : Table × State => fun st => update p.1 st)
    (snd T S) (const none) (update_poly.comp ((fst (encPair T S) F).fst'.prod (snd (encPair T S) F)))
  exact prog.of_enc_eq (fun p => by cases p.2 <;> rfl)

private theorem finish_poly : ComputableInPolyTime finish S (encOption L) := by
  let st := snd S F
  have yes := (optionSome L).comp ((listReverse G).comp st.snd'.snd')
  have prog := optionElimWithInput (body := fun (_ : State) st =>
    if st.1 then some st.2.2.reverse else none) id' (const none) (st.fst'.ite yes (const none))
  exact prog.of_enc_eq (fun p => by cases p <;> rfl)

private theorem rounds_poly : ComputableInPolyTime rounds T (encList B) := by
  have bits := (map (const true (encIn := N) (encOut := B))).comp Support.names_poly
  exact cons' (const true) (cons' (const true) (cons' (const true) bits))

def envelopeBits (ns : List Nat) : Nat :=
  ns.length * (4 * (ns.length * (2 * (NS ns).length + 1)) + 5)

private abbrev hullBits (ts : Table) : Nat := envelopeBits (Support.names ts)

private theorem label_size {ns : List Nat} {v : Nat} (used : v ∈ ns) :
    (N v).length ≤ (NS ns).length :=
  (by simp [encList_cons,length_frame]; omega : (N v).length ≤ (NS [v]).length).trans
    (length_encList_sublist N (List.singleton_sublist.mpr used))

theorem envelope_size {ts : Table} {P H : Equations} {flip : Bool} {ns : List Nat}
    (original : Support.names ts ⊆ ns) (scope : Support.Local ns P)
    (hit : Support.hull (region ts P flip) = some H) : (G H).length ≤ envelopeBits ns := by
  let used := Support.names (region ts P flip)
  have inside : used ⊆ ns := region_names ts flip original scope
  have count : used.length ≤ ns.length := (XORSAT.nodup_labels _).length_le_of_subset inside
  have encSize : (NS used).length ≤ ns.length * (2 * (NS ns).length + 1) :=
    (length_encList_le N _ (fun _ h => label_size (inside h))).trans (Nat.mul_le_mul_right _ count)
  have shape := hull_shape hit
  calc
    (G H).length ≤ H.length * (4 * (NS used).length + 5) := AffineRows.board_size shape.1
    _ ≤ envelopeBits ns := Nat.mul_le_mul (shape.2.trans count)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 encSize) 5)

private theorem hullBits_poly : PolyBounded (fun ts : Table => (T ts).length) hullBits := by
  have labels := Support.names_poly.polyBounded_length
  have count : PolyBounded (fun ts : Table => (T ts).length) (fun ts => (Support.names ts).length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using
      ((length_list N).comp Support.names_poly).polyBounded_length
  exact count.mul (((PolyBounded.const 4).mul (count.mul
    (((PolyBounded.const 2).mul labels).add (.const 1)))).add (.const 5))

private def Invariant (ts : Table) (consumed : List Bool) (state : State) : Prop :=
  match state with
  | none => True
  | some st => st.2.2.length ≤ consumed.length ∧
    ∀ H ∈ st.2.2, Support.Local (Support.names ts) H ∧ (G H).length ≤ hullBits ts

private theorem tick_invariant (ts : Table) (consumed : List Bool) (state : State) (b : Bool)
    (inv : Invariant ts consumed state) :
    Invariant ts (consumed ++ [b]) (tick ts state) := by
  cases state with
  | none => trivial
  | some st =>
    change st.2.2.length ≤ consumed.length ∧ _ at inv
    have old : st.2.2.length ≤ (consumed ++ [b]).length := by
      simpa using inv.1.trans (Nat.le_succ _)
    have loc : Support.Local (Support.names ts) (ambient st.2.2) := by
      cases hr : st.2.2 with
      | nil => simp [ambient,Support.Local]
      | cons H tail =>
        exact (inv.2 H (by simp [hr])).1
    cases done : st.1 with
    | true => simpa [tick,update,done,Invariant] using And.intro old inv.2
    | false =>
      simp only [tick,Option.bind_some,update,done,Bool.false_eq_true,ite_false]
      split
      · exact ⟨old,inv.2⟩
      · rename_i H hit
        split
        · trivial
        · refine ⟨by simpa using inv.1,?_⟩
          intro J hJ
          rcases List.mem_cons.mp hJ with rfl | hJ
          · exact ⟨next_local (fun _ h => h) loc hit,envelope_size (fun _ h => h) loc hit⟩
          · exact inv.2 J hJ

private def stateBits (ts : Table) : Nat :=
  4 * ((rounds ts).length * (2 * hullBits ts + 1)) + 8

private theorem invariant_bound (ts : Table) (consumed : List Bool) (state : State)
    (pre : consumed <+: rounds ts) (inv : Invariant ts consumed state) : (S state).length ≤ stateBits ts := by
  cases state with
  | none => simp [S]
  | some st =>
    have lists : (L st.2.2).length ≤ (rounds ts).length * (2 * hullBits ts + 1) :=
      (length_encList_le G _ (fun H h => (inv.2 H h).2)).trans
        (Nat.mul_le_mul_right _ (inv.1.trans pre.length_le))
    simp only [S,F,stateBits,encOption_some,List.length_cons,length_encPair,encBool_apply,List.length_nil]
    omega

theorem recover_poly : ComputableInPolyTime recover T (encOption L) := by
  have step := tick_poly.comp (fst (encPair T S) B)
  have count : PolyBounded (fun ts : Table => (T ts).length) (fun ts => (rounds ts).length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using
      ((length_list B).comp rounds_poly).polyBounded_length
  have space : PolyBounded (fun ts : Table => (T ts).length) stateBits :=
    ((PolyBounded.const 4).mul (count.mul
      (((PolyBounded.const 2).mul hullBits_poly).add (.const 1)))).add (.const 8)
  have fold := (foldlWith_spec (step := fun ts state (_ : Bool) => tick ts state)
    id' rounds_poly (const (some (false,(false,[])) : State)) step Invariant
    (fun _ => by simp [Invariant]) (fun ts done state b _ => tick_invariant ts done state b)
    space invariant_bound).1
  exact (finish_poly.comp fold).of_enc_eq (fun ts => by rw [← execute_eq_recover ts]; rfl)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
