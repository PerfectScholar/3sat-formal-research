import ResidualIncidenceSharedPivot

namespace CanonicalResidual.FourCube.SharedPivot.Examples

open Cslib.Logic.PL
open BoundaryStates (Fits MajorityClosed majority)

private def terms : FourCube.Quad :=
  ([(1,false),(2,false),(3,true)],[(0,false),(1,false)],
    [(1,true),(2,false),(3,false)],[(0,false),(2,true),(3,false)])

private def frame : CNF Nat := [[(0,true),(2,true)]]
private def first (sign : Bool) : Clause Nat := [(0,sign),(1,true),(3,true)]
private def extra (i : Nat) : Clause Nat := [(0,true),(2,false),(6+i,true)]
private def wide (n : Nat) (sign : Bool) : CNF Nat := first sign :: (List.range n).map extra

def family (n : Nat) (sign : Bool) : Guarded.Query := (frame,wide n sign,terms)

private def core : CNF Nat :=
  [[(0,true),(2,true)],[(0,false),(2,false)],[(1,true),(3,true)],[(1,false),(3,false)]]

private def shortRow (i : Nat) : Clause Nat := [(0,true),(6+i,true)]

def binaryFamily (n : Nat) : CNF Nat := core ++ (List.range n).map shortRow

theorem family_wide_count (n : Nat) (sign : Bool) : (family n sign).2.1.length = n+1 := by
  simp [family,wide]

theorem family_shape (n : Nat) (sign : Bool) : shape (family n sign) = true := by
  apply (shape_exact _).mpr
  constructor
  · intro r used
    simp [family,frame] at used
    subst r
    decide
  · intro r used
    rcases List.mem_cons.mp used with h | h
    · rw [h]
      simp [first]
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      simp [extra]

theorem family_first (n : Nat) (sign : Bool) : CommonPivot.find (family n sign).2.1 = some (0,sign) := by
  have touch : CommonPivot.common (family n sign).2.1 0 = true := by
    apply (CommonPivot.common_iff ..).mpr
    intro r used
    rcases List.mem_cons.mp used with h | h
    · exact ⟨(0,sign),h ▸ List.mem_cons_self,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨(0,true),List.mem_cons_self,rfl⟩
  change ((first sign).find? fun l => CommonPivot.common (family n sign).2.1 l.1) = _
  simp only [first,List.find?_cons,touch]

private theorem core_width : Context.Binary core := by
  intro r seen
  simp [core] at seen
  rcases seen with rfl | rfl | rfl | rfl <;> decide

theorem binaryFamily_width (n : Nat) : Context.Binary (binaryFamily n) := by
  intro r seen
  rcases List.mem_append.mp seen with h | h
  · exact core_width _ h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [shortRow]

private theorem models_bool (a : Nat → Bool) :
    (FourCube.terms terms).any (fun t => t.all (Literal.eval a)) = true ↔ Models terms a := by
  simp [Models,Fits,List.any_eq_true,List.all_eq_true,Literal.eval_eq_true_iff]

private theorem core_exact (a : Nat → Bool) :
    Guarded.Holds (frame,[first true],terms) a ↔ core.eval a = true := by
  simp only [Guarded.Holds,← models_bool]
  cases e0 : a 0 <;> cases e1 : a 1 <;> cases e2 : a 2 <;> cases e3 : a 3 <;>
    simp [frame,first,terms,FourCube.terms,core,CNF.eval_cons,Clause.eval_cons,Literal.eval,e0,e1,e2,e3]

private theorem core_flip {a : Nat → Bool} (good : core.eval a = true) : a 2 = !(a 0) := by
  cases e0 : a 0 <;> cases e2 : a 2 <;>
    simp [core,CNF.eval_cons,Clause.eval_cons,Literal.eval,e0,e2] at good ⊢

private theorem tail_exact (n : Nat) (a : Nat → Bool) (anti : a 2 = !(a 0)) :
    CNF.eval a ((List.range n).map extra) = CNF.eval a ((List.range n).map shortRow) := by
  suffices h : ∀ i, (extra i).eval a = (shortRow i).eval a by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_eq_true_iff,List.forall_mem_map,h]
  intro i
  cases e : a 0 <;> simp [extra,shortRow,Clause.eval_cons,Literal.eval,anti,e]

theorem positive_family_exact (n : Nat) (a : Nat → Bool) :
    Guarded.Holds (family n true) a ↔ (binaryFamily n).eval a = true := by
  change frame.eval a = true ∧ (wide n true).eval a = true ∧ Models terms a ↔ _
  simp only [wide,binaryFamily,CNF.eval_cons,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨base,⟨firstGood,extrasGood⟩,fits⟩
    have h : CNF.eval a [first true] = true := by simp [CNF.eval_cons,firstGood]
    have matchCore := (core_exact a).mp ⟨base,h,fits⟩
    exact ⟨matchCore,(tail_exact n a (core_flip matchCore)).symm.trans extrasGood⟩
  · rintro ⟨matchCore,short⟩
    obtain ⟨base,firstGood,fits⟩ := (core_exact a).mpr matchCore
    have h := (CNF.eval_eq_true_iff ..).mp firstGood (first true) List.mem_cons_self
    exact ⟨base,⟨h,(tail_exact n a (core_flip matchCore)).trans short⟩,fits⟩

theorem positive_family_synth (n : Nat) : ∃ g, synth (family n true) = some g := by
  let q := family n true
  let cap := q.2.1.length
  by_contra no
  have decline : synth q = none := by
    cases e : synth q with
    | none => rfl
    | some g => exact (no ⟨g,e⟩).elim
  have thin := ((shape_exact q).mp (family_shape n true)).1
  have old : Guarded.synth cap q = none :=
    (synth_eq_guarded (family_shape n true) (family_first n true) (cap := cap) le_rfl).symm.trans decline
  obtain ⟨a,summary,miss⟩ := (Guarded.decline_witness ((Guarded.ready_exact cap q).mpr ⟨thin,le_rfl⟩)).mp old
  have closed : MajorityClosed (Guarded.Holds q) := by
    intro v w x hv hw hx
    exact (positive_family_exact n _).mpr
      (BinaryCoreSummary.widthTwo_majority _ (binaryFamily_width n) v w x
        ((positive_family_exact n _).mp hv) ((positive_family_exact n _).mp hw) ((positive_family_exact n _).mp hx))
  exact miss ((Guarded.summary_exact_of_majority thin le_rfl closed a).mp summary)

theorem fixed_count_declines (cap n : Nat) (bound : cap ≤ n) (sign : Bool) :
    Guarded.synth cap (family n sign) = none := by
  have notReady : Guarded.ready cap (family n sign) ≠ true := by
    intro ok
    have count := ((Guarded.ready_exact ..).mp ok).2
    rw [family_wide_count] at count
    omega
  simp [Guarded.synth,notReady]

private def ext (bits : List Nat) (v : Nat) : Bool := decide (6 ≤ v) || bits.contains v

private theorem extHigh (bits : List Nat) (i : Nat) : ext bits (6+i) = true := by
  simp [ext]

theorem extra_essential {n i : Nat} (inRange : i < n) :
    extra i ∈ (family n true).2.1 ∧ ∃ a : Nat → Bool,
      Guarded.Holds (frame,[first true],terms) a ∧ (extra i).eval a = false ∧
      ∀ j < n, j ≠ i → (extra j).eval a = true := by
  refine ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr inRange)),?_⟩
  let a (v : Nat) := if v = 6+i then false else ext [1,2] v
  have atLow (v : Nat) (low : v < 6) : a v = ext [1,2] v := by
    have different : v ≠ 6+i := by omega
    simp [a,different]
  have h0 : a 0 = false := (atLow 0 (by decide)).trans (by decide +kernel)
  have h1 : a 1 = true := (atLow 1 (by decide)).trans (by decide +kernel)
  have h2 : a 2 = true := (atLow 2 (by decide)).trans (by decide +kernel)
  have h3 : a 3 = false := (atLow 3 (by decide)).trans (by decide +kernel)
  have hit : a (6+i) = false := by simp [a]
  have inner : core.eval a = true := by
    simp [core,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1,h2,h3]
  refine ⟨a,(core_exact a).mpr inner,?_,?_⟩
  · simp [extra,Clause.eval_cons,Literal.eval,h0,h2,hit]
  · intro j _ different
    have clean : a (6+j) = true := by simp [a,different,extHigh]
    simp [extra,Clause.eval_cons,Literal.eval,clean]

private theorem ignore_tail (n : Nat) (sign : Bool) (a : Nat → Bool)
    (high : ∀ i, a (6+i) = true) :
    Guarded.Holds (family n sign) a ↔ Guarded.Holds (frame,[first sign],terms) a := by
  have good : CNF.eval a ((List.range n).map extra) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r seen
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(6+i,true),by simp [extra],high i⟩
  simp [Guarded.Holds,family,wide,CNF.eval_cons,good]

private theorem negative_closed_fails (n : Nat) : ¬ MajorityClosed (Guarded.Holds (family n false)) := by
  intro closed
  let a := ext [0,1]
  let b := ext [2]
  let c := ext [0,3]
  have one : Guarded.Holds (frame,[first false],terms) a := by
    simp only [Guarded.Holds,← models_bool]
    decide +kernel
  have two : Guarded.Holds (frame,[first false],terms) b := by
    simp only [Guarded.Holds,← models_bool]
    decide +kernel
  have three : Guarded.Holds (frame,[first false],terms) c := by
    simp only [Guarded.Holds,← models_bool]
    decide +kernel
  have result := closed a b c ((ignore_tail n false a (extHigh _)).mpr one)
    ((ignore_tail n false b (extHigh _)).mpr two) ((ignore_tail n false c (extHigh _)).mpr three)
  have guard := (CNF.eval_eq_true_iff ..).mp result.2.1 (first false) List.mem_cons_self
  exact Bool.false_ne_true ((show (first false).eval
    (fun v => majority (a v) (b v) (c v)) = false by decide +kernel).symm.trans guard)

theorem negative_family_no_binary (n : Nat) (g : CNF Nat) (short : Context.Binary g) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (Guarded.scope (family n false)) a ↔
      Guarded.Holds (family n false) a := by
  intro repr
  apply negative_closed_fails n
  intro a b c ha hb hc
  exact (repr _).mp (BinaryCoreSummary.projected_majority _ _ short a b c
    ((repr _).mpr ha) ((repr _).mpr hb) ((repr _).mpr hc))

theorem negative_family_declines (n : Nat) : synth (family n false) = none := by
  cases h : synth (family n false) with
  | none => rfl
  | some g =>
    obtain ⟨short,eq⟩ := synth_exact h
    apply (negative_closed_fails n ?_).elim
    intro a b c ha hb hc
    exact (eq _).mp (BinaryCoreSummary.widthTwo_majority _ short a b c
      ((eq _).mpr ha) ((eq _).mpr hb) ((eq _).mpr hc))

private def rawPart (x y : Bool) (t : Clause Nat) : CNF Nat := t.map fun l => [(4,!x),(5,!y),l]

private def raw (n : Nat) (sign : Bool) : CNF Nat :=
  rawPart false false terms.1 ++ rawPart false true terms.2.1 ++
    rawPart true false terms.2.2.1 ++ rawPart true true terms.2.2.2 ++ frame ++ wide n sign

theorem raw_one_extracts (sign : Bool) :
    IncidenceGuarded.query (raw 1 sign,4,5) = family 1 sign := by
  cases sign <;> rfl

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
theorem raw_one_recovered : IncidenceGuarded.binary 1 (raw 1 true) = none ∧
    IncidenceSharedPivot.binary (raw 1 true) = some true := by
  decide +kernel

theorem staged_one_recovered : IncidenceSharedPivot.probe 1 (raw 1 true) = some true :=
  IncidenceSharedPivot.probe_of_binary raw_one_recovered.2

end CanonicalResidual.FourCube.SharedPivot.Examples
