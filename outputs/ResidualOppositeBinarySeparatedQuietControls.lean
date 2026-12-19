import ResidualOppositeBinarySeparatedQuietReplay
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)
open AffineRelativeBasis (holds_append)
open AffineClauseLearning (pin)
open ConditionalPartitionParity.Transversal.Range (PairExtends exterior)
open ConditionalPartitionParity.Transversal.Range.TwoPin (encoded encoded_pair_extends)
open SettleBasis (sourceControl paired_source_answer paired_encoded_answer smallControl small_control_answer)
open Feedback (Target catalogue catalogue_exact offer offer_sound parityRow_exact)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private theorem shifted_fit {f : CNF Nat} {a : Assignment} (fit : f.eval a = true) :
    AffineUnitPropagation.Holds (exteriorOnly f) (fun n => a (n - 5)) := by
  refine ⟨fun _ h => (List.not_mem_nil h).elim,?_⟩
  let m (n : Nat) := a (n - 5)
  have same : m ∘ exterior = a := by
    funext n
    simp [m,exterior]
  change (f.relabel exterior).eval m = true
  rwa [CNF.eval_relabel,same]

private theorem catalogue_high {f : CNF Nat} {t : Target} (listed : t ∈ catalogue (exteriorOnly f).2) :
    5 ≤ t.1.1 ∧ 5 ≤ t.1.2 := by
  have high (u : Nat) (used : u ∈ (exteriorOnly f).2.distinctVars) : 5 ≤ u := by
    obtain ⟨r,member,b,inside⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    have zone := (exterior_located f).2 r member (u,b) inside
    simpa [other,low] using zone
  obtain ⟨u,v,_⟩ := catalogue_exact.mp listed
  exact ⟨high _ u,high _ v⟩

theorem pairExtends_completeExterior_initial {f : CNF Nat} (spread : PairExtends f) :
    completeExterior (exteriorOnly f) = some (catalogue (exteriorOnly f).2) := by
  apply (completeExterior_initial_iff _).mpr
  constructor
  · cases h : exteriorOpen (exteriorOnly f)
    · obtain ⟨a,fit,_,_⟩ := spread (fun _ => false) 0 0
      exact (exteriorOpen_refutes h ⟨_,shifted_fit fit⟩).elim
    · rfl
  · rintro ⟨⟨u,v⟩,s⟩ listed
    apply Bool.eq_false_iff.mpr
    intro accepted
    have high : 5 ≤ u ∧ 5 ≤ v := catalogue_high listed
    have order : u < v := (catalogue_exact.mp listed).2.2
    have neq : u - 5 ≠ v - 5 := by omega
    let want (n : Nat) := if n = v - 5 then !s else false
    obtain ⟨a,fit,first,second⟩ := spread want (u-5) (v-5)
    have bitU : a (u-5) = false := by simpa [want,neq] using first
    have bitV : a (v-5) = !s := by simpa [want] using second
    have row := (parityRow_exact (fun n => a (n-5)) ((u,v),s)).mp (offer_sound accepted (shifted_fit fit))
    change (a (u-5) ^^ a (v-5)) = s at row
    rw [bitU,bitV,Bool.false_xor] at row
    cases s <;> contradiction

theorem wide_positive_quiet :
    completeExterior (exteriorOnly (encoded (sourceControl true))) =
      some (catalogue (exteriorOnly (encoded (sourceControl true))).2) := by
  have shape : (sourceControl true).IsExactThreeDistinct := by decide +kernel
  have sat := (paired_source_answer true).mpr rfl
  exact pairExtends_completeExterior_initial ((encoded_pair_extends shape).mpr sat)

private theorem settle_retains_closed_core {q : Query} {a : Assignment} (hit : (settle q).1.Holds a) :
    (RankOneClosure.close q).1.Holds a :=
  ((holds_append ..).mp (RankOneClosure.iterate_board
    (Implication.strengthen (MinimumClause.normalize (RankOneClosure.close q))) _ a hit)).2

private theorem settle_refutes_two_rank_one_rows {q : Query} {u : Nat} {c d : Clause Nat}
    (first : c ∈ q.2) (second : d ∈ q.2)
    (atFirst : ∀ a : Assignment, q.1.Holds a → (c.eval a = true ↔ a u = false))
    (atSecond : ∀ a : Assignment, q.1.Holds a → (d.eval a = true ↔ a u = true)) :
    XORSAT.solve (settle q).1 = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨a,good⟩ := (XORSAT.solve_eq_true_iff _).mp live
  have close := settle_retains_closed_core good
  have stable := RankOneClosure.close_stable q
  have localFirst : RankOneClosure.Local (RankOneClosure.close q).1 c :=
    ⟨pin (u,false),fun x on => (AffineClauseVolume.pin_holds ..).trans (atFirst x (stable.1 x on)).symm⟩
  have localSecond : RankOneClosure.Local (RankOneClosure.close q).1 d :=
    ⟨pin (u,true),fun x on => (AffineClauseVolume.pin_holds ..).trans (atSecond x (stable.1 x on)).symm⟩
  have one := (atFirst a (stable.1 a close)).mp (stable.2 c first localFirst a close)
  have two := (atSecond a (stable.1 a close)).mp (stable.2 d second localSecond a close)
  exact Bool.false_ne_true (one.symm.trans two)

private theorem mixed_rows_at_unequal_bits (a : Assignment) {u v : Nat} (unequal : a u ≠ a v) :
    (Clause.eval a [(u,true),(v,false)] = true ↔ a v = false) ∧
    (Clause.eval a [(u,false),(v,true)] = true ↔ a v = true) := by
  cases x : a u <;> cases y : a v <;> simp_all [Clause.eval_cons,Literal.eval]

private theorem small_negative_unary (b : Bool) :
    unaryImpossible (exteriorOnly (smallControl false)) 7 b = true := by
  let q := augment (slice (exteriorOnly (smallControl false)) 7 b)
  let c : Clause Nat := [(8,true),(9,false)]
  let d : Clause Nat := [(8,false),(9,true)]
  have data : equation (8,9) ∈ q.1 ∧ c ∈ q.2 ∧ d ∈ q.2 := by cases b <;> decide +kernel
  have differs (a : Assignment) (fits : q.1.Holds a) :
      a 8 ≠ a 9 := (equation_exact a (8,9)).mp (fits _ data.1)
  have none := settle_refutes_two_rank_one_rows (u := 9) data.2.1 data.2.2
    (fun a fits => (mixed_rows_at_unequal_bits a (differs a fits)).1)
    (fun a fits => (mixed_rows_at_unequal_bits a (differs a fits)).2)
  change (!XORSAT.solve (settle q).1) = true
  simp only [none,Bool.not_false]

theorem small_negative_two_unary_refutations :
    unaryImpossible (exteriorOnly (smallControl false)) 7 false = true ∧
    unaryImpossible (exteriorOnly (smallControl false)) 7 true = true :=
  ⟨small_negative_unary false,small_negative_unary true⟩

private theorem first_gate_closed {q : Query} (gate : exteriorOpen q = false) :
    completeExterior q = none := by
  have first : advanceExterior q (some (catalogue q.2)) = none := by
    simp only [advanceExterior_some,Feedback.initial_exact,gate,Bool.false_eq_true,ite_false]
  have stop : advanceExterior q none = none := rfl
  unfold completeExterior
  rw [Function.iterate_succ_apply,first,Function.iterate_fixed stop]

private theorem two_unary_close_frames {f : CNF Nat} {v : Nat}
    (used : v ∈ (exteriorOnly f).2.distinctVars)
    (both : bothPinsRefuted (exteriorOnly f) v = true) : pairedFrames f = none := by
  let q := exteriorOnly f
  have test : mixedScan q = true := List.any_eq_true.mpr ⟨v,used,both⟩
  have gate : exteriorOpen q = false := by
    simp only [exteriorOpen,test,Bool.not_true,Bool.and_false]
  have done : completeExterior (exteriorOnly f) = none := first_gate_closed gate
  simp only [pairedFrames,done,Option.map_none]

theorem small_negative_rejected : pairedFrames (smallControl false) = none := by
  obtain ⟨no,yes⟩ := small_negative_two_unary_refutations
  have appears : 7 ∈ (exteriorOnly (smallControl false)).2.distinctVars := by decide +kernel
  exact two_unary_close_frames appears (Bool.and_eq_true_iff.mpr ⟨no,yes⟩)

theorem small_positive_offers_source_equality :
    offer (exteriorOnly (smallControl true),((7,8),false)) = true := by
  let q := exteriorOnly (smallControl true)
  have probes (b : Bool) : phaseImpossible q (7,8) b (!b) = true := by
    let sliced := pairSlice q (7,8) b (!b)
    have data : [(9,false)] ∈ sliced.2 ∧ [(9,true)] ∈ sliced.2 := by cases b <;> decide +kernel
    have none := settle_refutes_two_rank_one_rows (u := 9) data.1 data.2
      (fun a _ => by simp [Clause.eval_cons,Literal.eval])
      (fun a _ => by simp [Clause.eval_cons,Literal.eval])
    change (!XORSAT.solve (settle sliced).1) = true
    simp only [none,Bool.not_false]
  apply Feedback.offer_of_excluded
  exact Bool.and_eq_true_iff.mpr ⟨probes false,probes true⟩

theorem wide_negative_unsatisfiable : ¬ (encoded (sourceControl false)).Satisfiable := by
  intro model
  exact Bool.false_ne_true ((paired_encoded_answer false).mp model)

theorem wide_negative_replay_consequence
    (quiet : replayQuiet (exteriorOnly (encoded (sourceControl false))) = true) :
    let f := encoded (sourceControl false)
    let q := exteriorOnly f
    completeExterior q = some (catalogue q.2) ∧ (pairedFrames f).isSome = true ∧
      ¬ PairExtends f := by
  let f := encoded (sourceControl false)
  let q := exteriorOnly f
  have fixed : completeExterior q = some (catalogue q.2) := (replayQuiet_exact q).mp quiet
  refine ⟨fixed,?_,?_⟩
  · change ((completeExterior q).map (fun p =>
      (rebuildSnapshot false (q,p),rebuildSnapshot true (q,p)))).isSome = true
    simp only [fixed,Option.map_some,Option.isSome_some]
  · intro family
    obtain ⟨a,valid,_,_⟩ := family (fun _ => false) 0 0
    exact wide_negative_unsatisfiable ⟨a,valid⟩

end CanonicalResidual.OppositeBinaryBalance.Separated
