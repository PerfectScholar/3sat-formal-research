import ResidualLinearPacketSyndromeWedgeContractionNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Feedback

open Cslib.Logic.PL Cslib.Complexity
open Contraction (table)
open PairBatch.SignSplit.Graph (MenuModel menuModel_exact)

set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

abbrev Inspected := List (Wedge × Option Board)

def inspect (q : Query) : Inspected :=
  let ps := table (names q) q.1
  q.2.map (fun w => (w,collapse (signature ps w)))

def gather (rs : Inspected) : Board := rs.flatMap (fun r => r.2.getD [])

def keep (rs : Inspected) : List Wedge := (rs.filter (fun r => r.2.isNone)).map Prod.fst

def step (q : Query) : Query :=
  let marked := inspect q
  (q.1 ++ gather marked,keep marked)

theorem keep_filter (q : Query) :
    (step q).2 =
      q.2.filter (fun w => (collapse (signature (table (names q) q.1) w)).isNone) := by
  simp only [step,keep,inspect,List.filter_map,List.map_map,Function.comp_def,List.map_id']

theorem inspect_mem {q : Query} {w : Wedge} {b : Option Board} :
    (w,b) ∈ inspect q ↔ w ∈ q.2 ∧ collapse (signature (table (names q) q.1) w) = b := by
  constructor
  · intro found
    obtain ⟨u,hu,equal⟩ := List.mem_map.mp found
    obtain ⟨rfl,hit⟩ := Prod.mk.inj equal
    exact ⟨hu,hit⟩
  · rintro ⟨used,rfl⟩
    exact List.mem_map_of_mem (f := fun w => (w,collapse (signature (table (names q) q.1) w))) used

theorem signature_on_pins {q : Query} {w : Wedge} {p : Potential}
    (legal : ∀ e ∈ q.1, edgeBit p e.1 = e.2) (used : w ∈ q.2) :
    RowHolds (signature (table (names q) q.1) w) p ↔ wedgeHolds w p := by
  rw [signature_exact]
  have fitted := (Contraction.pins_hold q.1 p).mpr legal
  have covered {v : Nat} (seen : v ∈ wedgeNames w) : v ∈ names q :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,used,seen⟩)
  have x := Contraction.expand_model fitted (covered (v := w.1) (by simp [wedgeNames]))
  have y := Contraction.expand_model fitted (covered (v := w.2.1) (by simp [wedgeNames]))
  have z := Contraction.expand_model fitted (covered (v := w.2.2) (by simp [wedgeNames]))
  simp only [wedgeHolds,edgeBit,x,y,z]

theorem step_exact (q : Query) : Models (step q) ↔ Models q := by
  constructor
  · rintro ⟨p,hpins,hrows⟩
    have past : ∀ e ∈ q.1, edgeBit p e.1 = e.2 :=
      fun e he => hpins e (List.mem_append_left _ he)
    refine ⟨p,past,?_⟩
    intro w hw
    cases hit : collapse (signature (table (names q) q.1) w) with
    | none =>
      apply hrows w
      rw [keep_filter]
      exact List.mem_filter.mpr ⟨hw,by simp [hit]⟩
    | some out =>
      apply (signature_on_pins past hw).mp
      apply (collapse_exact hit p).mp
      intro e he
      apply hpins e (List.mem_append_right _ _)
      exact List.mem_flatMap.mpr ⟨(w,some out),inspect_mem.mpr ⟨hw,hit⟩,he⟩
  · rintro ⟨p,hpins,hrows⟩
    refine ⟨p,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with old | added
      · exact hpins e old
      · obtain ⟨⟨w,b⟩,used,he⟩ := List.mem_flatMap.mp added
        obtain ⟨hw,hit⟩ := inspect_mem.mp used
        cases b with
        | none => simp at he
        | some out => exact (collapse_exact hit p).mpr ((signature_on_pins hpins hw).mpr (hrows w hw)) e he
    · intro w hw
      rw [keep_filter] at hw
      exact hrows w (List.mem_filter.mp hw).1

theorem collapse_shape {r : Row} {out : Board} (used : collapse r = some out) :
    out = [] ∨ out = need r.1 r.2.1 ∨ out = need r.1 r.2.2 := by
  simp only [collapse] at used
  split at used <;> rename_i first
  · split at used <;> simp_all
  · split at used <;> rename_i second
    · split at used <;> simp_all
    · split at used <;> rename_i last
      · split at used <;> simp_all
      · contradiction

theorem keep_sublist (q : Query) : (step q).2.Sublist q.2 := by
  rw [keep_filter]
  exact List.filter_sublist

theorem step_count (q : Query) : (step q).1.length + (step q).2.length ≤ q.1.length + q.2.length := by
  have bound (rs : Inspected)
      (small : ∀ r ∈ rs, (r.2.getD []).length ≤ 1) :
      (gather rs).length + (keep rs).length ≤ rs.length := by
    induction rs with
    | nil => simp [gather,keep]
    | cons r rs ih =>
      cases r with
      | mk w opt =>
        have tail := ih (fun e he => small e (List.mem_cons_of_mem _ he))
        have head := small (w,opt) List.mem_cons_self
        cases opt with
        | none => simpa [gather,keep,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.succ_le_succ tail
        | some out =>
          simp only [gather,keep,List.flatMap_cons,List.filter_cons,List.length_cons,
            Option.getD_some,Option.isNone_some,Bool.false_eq_true,ite_false,List.length_append]
          change out.length ≤ 1 at head
          change (gather rs).length + (keep rs).length ≤ rs.length at tail
          change (out.length + (gather rs).length) + (keep rs).length ≤ rs.length + 1
          omega
  have size := bound (inspect q) (by
    rintro ⟨w,b⟩ used
    cases b with
    | none => simp
    | some out =>
      rcases collapse_shape (inspect_mem.mp used).2 with rfl | rfl | rfl <;> simp [need])
  have rows : (inspect q).length = q.2.length := List.length_map _
  simp only [step,List.length_append]
  omega

theorem step_fixed_iff (q : Query) :
    step q = q ↔ ∀ w ∈ q.2, collapse (signature (table (names q) q.1) w) = none := by
  constructor
  · intro eq
    have same : (step q).2.length = q.2.length := congrArg (fun p : Query => p.2.length) eq
    rw [keep_filter,List.length_filter_eq_length_iff] at same
    intro w hw
    exact Option.isNone_iff_eq_none.mp (same w hw)
  · intro all
    have first : gather (inspect q) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      rintro ⟨w,b⟩ used
      obtain ⟨hw,hit⟩ := inspect_mem.mp used
      rw [all w hw] at hit
      subst b
      rfl
    have last : (step q).2 = q.2 := by
      rw [keep_filter]
      exact List.filter_eq_self.mpr (fun w hw => by simp [all w hw])
    exact Prod.ext (by simp only [step,first,List.append_nil]) last

theorem step_decreases {q : Query} (live : step q ≠ q) : (step q).2.length < q.2.length := by
  apply Nat.lt_of_le_of_ne (keep_sublist q).length_le
  intro same
  rw [keep_filter,List.length_filter_eq_length_iff] at same
  exact live ((step_fixed_iff q).mpr (fun w hw => Option.isNone_iff_eq_none.mp (same w hw)))

def close (q : Query) : Query := (step^[q.2.length]) q

private theorem held (q : Query) (stable : step q = q) (n : Nat) : (step^[n]) q = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,stable]

theorem fixed_after (q : Query) (n : Nat) (enough : q.2.length ≤ n) :
    step ((step^[n]) q) = (step^[n]) q := by
  induction n generalizing q with
  | zero =>
    change step q = q
    have empty : q.2 = [] := List.length_eq_zero_iff.mp (by omega)
    exact (step_fixed_iff q).mpr (by simp [empty])
  | succ n ih =>
    by_cases stable : step q = q
    · rw [held q stable]
      exact stable
    · rw [Function.iterate_succ_apply]
      have drops := step_decreases stable
      exact ih (step q) (by omega)

theorem close_fixed (q : Query) : step (close q) = close q := fixed_after q _ le_rfl

theorem close_exact (q : Query) : Models (close q) ↔ Models q := by
  have invariant (n : Nat) : Models ((step^[n]) q) ↔ Models q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact invariant _

def solve (q : Query) : Option Bool := WedgeContraction.attempt (close q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Models q :=
  (attempt_exact hit).trans (close_exact q)

def fromCNF (p : CNF Nat × Board) : Query := (p.2,(menusFor p.1).map fromMenu)

def solveCNF (p : CNF Nat × Board) : Option Bool := solve (fromCNF p)

attribute [local irreducible] solve menusFor in
theorem solveCNF_exact {f : CNF Nat} {pins : Board} {b : Bool} (hit : solveCNF (f,pins) = some b) :
    b = true ↔ ∃ p : Potential, (∀ e ∈ pins,edgeBit p e.1 = e.2) ∧ MenuModel (menusFor f) p := by
  unfold solveCNF at hit
  have meaning := solve_exact (q := fromCNF (f,pins)) hit
  dsimp only [fromCNF,Models] at meaning
  exact meaning.trans (exists_congr (fun p => and_congr Iff.rfl (cnf_models f p)))

theorem solveCNF_unconditioned {f : CNF Nat} {b : Bool} (hit : solveCNF (f,[]) = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  rw [solveCNF_exact hit]
  simp only [List.not_mem_nil,false_implies,implies_true,true_and,menuModel_exact]
  rw [exists_comm]
  exact ((exists_congr fun bits => (learn_none nd bits).symm).trans (learnThreeSAT_exact f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Feedback
