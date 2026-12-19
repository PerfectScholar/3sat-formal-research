import ResidualScopeMomentBall
import ResidualScopeClauseHullNative

/-! Search the fixed radius directly on binary variable names. -/
namespace CanonicalResidual.PinSummary.MomentBall

open Cslib.Logic.PL
open Partial (SmallSupport supportRow)

def selections : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | d+1, ns =>
    let shorter := selections d ns
    shorter ++ ns.flatMap (fun v => shorter.map (v :: ·))

theorem selections_exact (d : Nat) (ns xs : List Nat) :
    xs ∈ selections d ns ↔ xs.length ≤ d ∧ xs ⊆ ns := by
  induction d generalizing xs with
  | zero => cases xs <;> simp [selections]
  | succ d ih =>
    simp only [selections,List.mem_append,List.mem_flatMap,List.mem_map,ih]
    constructor
    · rintro (⟨size,only⟩ | ⟨v,hv,ws,⟨size,only⟩,rfl⟩)
      · exact ⟨by omega,only⟩
      · exact ⟨by simp at *; omega,fun x hx =>
          (List.mem_cons.mp hx).elim (fun h => h.symm ▸ hv) (fun h => only h)⟩
    · rintro ⟨size,only⟩
      cases xs with
      | nil => exact Or.inl ⟨by simp,only⟩
      | cons v ws =>
        exact Or.inr ⟨v,only List.mem_cons_self,ws,
          ⟨by simpa using size,fun _ h => only (List.mem_cons_of_mem _ h)⟩,rfl⟩

private theorem prepend_count (ns : List Nat) (ts : List (List Nat)) :
    (ns.flatMap (fun v => ts.map (v :: ·))).length = ns.length * ts.length := by
  induction ns with
  | nil => simp
  | cons v rest ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem selections_count (d : Nat) (ns : List Nat) :
    (selections d ns).length = (ns.length+1)^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [selections,List.length_append,prepend_count,ih,Nat.pow_succ]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm ns.length,Nat.add_comm]

abbrev frame (f : CNF Nat) := f.distinctVars

def readName (f : CNF Nat) (i : Fin (frame f).length) : Nat := (frame f)[i.val]

theorem readName_mem (f : CNF Nat) (i : Fin (frame f).length) : readName f i ∈ frame f :=
  List.getElem_mem i.isLt

def rank (f : CNF Nat) {v : Nat} (seen : v ∈ frame f) : Fin (frame f).length :=
  ⟨(frame f).idxOf v,List.idxOf_lt_length_of_mem seen⟩

theorem readName_rank (f : CNF Nat) {v : Nat} (seen : v ∈ frame f) : readName f (rank f seen) = v :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem seen)

theorem readName_injective (f : CNF Nat) : Function.Injective (readName f) := by
  intro i j eq
  apply Fin.ext
  exact (f.nodup_distinctVars.getElem_inj).mp eq

def decode (f : CNF Nat) (a : Row (frame f).length) (v : Nat) : Bool :=
  if h : (frame f).idxOf v < (frame f).length then a ⟨_,h⟩ else false

theorem decode_rank (f : CNF Nat) (a : Row (frame f).length) {v : Nat} (used : v ∈ frame f) :
    decode f a v = a (rank f used) := dite_eq_left (List.idxOf_lt_length_of_mem used)

def finiteFalsifiers (f : CNF Nat) : Set (Row (frame f).length) := {a | f.eval (decode f a) = false}

def degreeHull (d : Nat) (f : CNF Nat) : AffineSubspace Field (Moments (frame f).length d) :=
  summary (monomialFeatures _ d) (finiteFalsifiers f)

def atMoves (center moves : List Nat) (v : Nat) : Bool := center.contains v ^^ moves.contains v

def tryRadius (d : Nat) (f : CNF Nat) (center : List Nat) : Option (List Nat) :=
  (selections d (frame f)).find? (fun moves => f.eval (atMoves center moves))

theorem tryRadius_sound {d : Nat} {f : CNF Nat} {center moves : List Nat}
    (returned : tryRadius d f center = some moves) :
    (moves.length ≤ d ∧ moves ⊆ frame f) ∧ f.eval (atMoves center moves) = true :=
  ⟨(selections_exact ..).mp (List.mem_of_find?_eq_some returned),
    List.find?_some (p := fun moves => f.eval (atMoves center moves)) returned⟩

theorem tryRadius_covers_ball {d : Nat} (f : CNF Nat) (center : List Nat)
    (s : SmallSupport (frame f).length d)
    (yes : f.eval (decode f (translate (fun i => center.contains (readName f i)) (supportRow s.val))) = true) :
    ∃ moves, tryRadius d f center = some moves := by
  classical
  let moves := s.val.toList.map (readName f)
  have hasMoves : moves ∈ selections d (frame f) := by
    apply (selections_exact ..).mpr
    refine ⟨by simpa [moves] using s.property,?_⟩
    intro v used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact readName_mem f i
  have bits (v : Nat) (seen : v ∈ frame f) : moves.contains v = decide (rank f seen ∈ s.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,decide_eq_true_eq]
    constructor
    · intro included
      obtain ⟨i,picked,eq⟩ := List.mem_map.mp included
      have same := readName_injective f (eq.trans (readName_rank f seen).symm)
      exact same ▸ Finset.mem_toList.mp picked
    · intro included
      exact List.mem_map.mpr ⟨rank f seen,Finset.mem_toList.mpr included,readName_rank f seen⟩
  have evaluates : f.eval (atMoves center moves) = true := by
    rw [← yes]
    apply CNF.eval_congr
    intro v used
    have seen : v ∈ frame f := CNF.mem_distinctVars.mpr used
    rw [decode_rank f _ seen]
    rw [atMoves,bits v seen,translate,supportRow,readName_rank f seen]
  cases result : tryRadius d f center with
  | some v => exact ⟨v,rfl⟩
  | none =>
    exact ((List.find?_eq_none.mp result) moves hasMoves evaluates).elim

theorem tryRadius_complete_for_proper_hull {d : Nat} (f : CNF Nat) (center : List Nat)
    (proper : degreeHull d f ≠ ⊤) : ∃ moves, tryRadius d f center = some moves := by
  obtain ⟨s,yes⟩ := proper_hull_hits_every_ball (fun i => center.contains (readName f i)) (finiteFalsifiers f) proper
  exact tryRadius_covers_ball f center s (Bool.eq_true_of_not_eq_false yes)

end CanonicalResidual.PinSummary.MomentBall
