import ResidualGuardedParityDelayedSyndromeRigidityRank

/-! Every bit pattern of a compact homogeneous guard can be realized. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open Periods (linear)
open Cslib.Logic.PL

private def Complete (G : Equations) : Prop :=
  ∀ bits : Bits, bits.length = G.length → ∃ a : Assignment, evaluations G a = bits

private theorem rhs_zero {G : Equations} (zero : G.Holds (fun _ => 0)) {e : Eqn} (he : e ∈ G) :
    e.rhs = 0 := (zero e he).symm.trans (by simp)

private theorem insert_complete (G : Equations) (e : Eqn)
    (zeroG : G.Holds (fun _ => 0)) (zeroE : e.Holds (fun _ => 0)) (prior : Complete G) :
    Complete (insert G e) := by
  by_cases implied : AffineWidthTwo.implies (G,e) = true
  · simpa only [insert,ite_eq_left implied] using prior
  have separates : ∃ w : Assignment, G.Holds w ∧ ¬ e.Holds w := by
    by_contra no
    apply implied
    apply (AffineWidthTwo.implies_exact G e).mpr
    intro w model
    by_contra fail
    exact no ⟨w,model,fail⟩
  obtain ⟨w,oldZero,newNonzero⟩ := separates
  have rhs : e.rhs = 0 := rhs_zero (G := [e]) (fun _ he => List.mem_singleton.mp he ▸ zeroE)
    List.mem_cons_self
  have newOne : linear e.vars w = true := by
    cases read : linear e.vars w
    · exact False.elim (newNonzero (read.trans rhs.symm))
    · rfl
  rw [insert,ite_eq_right implied]
  intro bits width
  cases bits with
  | nil => simp at width
  | cons head tail =>
    obtain ⟨a,seen⟩ := prior tail (Nat.succ.inj width)
    by_cases already : linear e.vars a = head
    · exact ⟨a,by simp only [evaluations,List.map_cons,List.cons.injEq] at ⊢; exact ⟨already,seen⟩⟩
    · refine ⟨Quotient.shift a w,?_⟩
      have kept : evaluations G (Quotient.shift a w) = evaluations G a := by
        unfold evaluations
        apply List.map_congr_left
        intro r hr
        have evaluates : linear r.vars w = 0 := (oldZero r hr).trans (rhs_zero zeroG hr)
        rw [Quotient.linear_shift,evaluates,add_zero]
      have first : linear e.vars (Quotient.shift a w) = head := by
        rw [Quotient.linear_shift,newOne]
        cases priorBit : linear e.vars a <;> cases head <;> simp_all <;> decide
      simp only [evaluations,List.map_cons,List.cons.injEq] at ⊢
      exact ⟨first,kept.trans seen⟩

private theorem compact_complete (G : Equations) (zero : G.Holds (fun _ => 0)) :
    Complete (compact G) := by
  have loop (todo start : Equations) (allZero : todo.Holds (fun _ => 0))
      (startZero : start.Holds (fun _ => 0)) (prior : Complete start) :
      Complete (todo.foldl insert start) := by
    induction todo generalizing start with
    | nil => exact prior
    | cons e todo ih =>
      have eZero := allZero e List.mem_cons_self
      have rest : AffineSystem.Holds todo (fun _ => 0) := fun r hr => allZero r (List.mem_cons_of_mem _ hr)
      exact ih _ rest ((insert_exact ..).mpr ⟨eZero,startZero⟩)
        (insert_complete start e startZero eZero prior)
  exact loop G [] zero (by simp [AffineSystem.Holds]) (by
    intro bits width
    have empty : bits = [] := List.length_eq_zero_iff.mp width
    subst bits
    exact ⟨fun _ => 0,rfl⟩)

private theorem probe_of_realizes (G : Equations)
    (complete : ∀ bits : Bits, bits.length = G.length → ∃ a : Assignment, evaluations G a = bits) :
    ∃ probe : (Fin G.length → Bool) → Assignment, Function.Injective (evaluations G ∘ probe) := by
  classical
  have realizes (x : Fin G.length → Bool) : ∃ a, evaluations G a = List.ofFn x :=
    complete _ (List.length_ofFn (f := x))
  let probe (x : Fin G.length → Bool) : Assignment := (realizes x).choose
  have reads (x : Fin G.length → Bool) : evaluations G (probe x) = List.ofFn x := (realizes x).choose_spec
  refine ⟨probe,?_⟩
  intro x y eq
  change evaluations G (probe x) = evaluations G (probe y) at eq
  simp only [reads] at eq
  funext i
  have xi : i.val < (List.ofFn x).length := by simp
  have yi : i.val < (List.ofFn y).length := by simp
  have read := congrArg (fun bits : Bits => bits[i.val]?) eq
  simp only [List.getElem?_eq_getElem xi,List.getElem?_eq_getElem yi,List.getElem_ofFn,Option.some.injEq] at read
  exact read

theorem rowMinimal_of_realizes (G : Equations) (zero : G.Holds (fun _ => 0))
    (complete : ∀ bits : Bits, bits.length = G.length → ∃ a : Assignment, evaluations G a = bits) :
    RowMinimal G := by
  obtain ⟨probe,injective⟩ := probe_of_realizes G complete
  exact rowMinimal_of_injective G zero probe injective

theorem compact_rowMinimal (G : Equations) (zero : G.Holds (fun _ => 0)) :
    RowMinimal (compact G) :=
  rowMinimal_of_realizes _ ((compact_exact ..).mpr zero) (compact_complete G zero)

theorem minimal_rows_ge_of_linear_pullback {G H : Equations} (minimal : RowMinimal G)
    (zeroG : G.Holds (fun _ => 0)) (zeroH : H.Holds (fun _ => 0))
    (chart : Assignment → Assignment)
    (linearChart : ∀ a b, chart (Quotient.shift a b) = Quotient.shift (chart a) (chart b))
    (recovers : ∀ a, H.Holds (chart a) → G.Holds a) : G.length ≤ H.length := by
  have lower : G.length ≤ (compact G).length := minimal _ (compact_exact _)
  obtain ⟨probe,injective⟩ := probe_of_realizes (compact G) (compact_complete G zeroG)
  exact lower.trans (rows_ge_of_linear_pullback ((compact_exact ..).mpr zeroG) zeroH probe injective
    chart linearChart (fun a yes => (compact_exact ..).mpr (recovers a yes)))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis.compact_rowMinimal
