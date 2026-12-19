import ResidualScopeGuardWitnessPropagationPrivateSplitBarrier
import ResidualScopeGuardStarLinearNative

/-! Polynomial many-one embedding in the direct pair-denial stall class. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1300000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Z := encPair R U
private abbrev Q := encPair R R
private abbrev Ns := encList N

private theorem visible_poly : ComputableInPolyTime visible N N := binary_mul' (const 2) id'

private theorem wire_poly : ComputableInPolyTime wire U N :=
  binary_add' (binary_mul' (const 2) unary_to_binary) (const 1)

private theorem record_pair_poly : ComputableInPolyTime (fun p : Clause Nat × Nat =>
    [fact p.1 p.2,denial p.1 p.2]) Z encBoard := by
  have label := (visible_poly.comp (fst N B)).prod (snd N B)
  let data := fst R U
  let index := snd R U
  have left := (map label).comp (listTakeWithInput data (const (encOut := U) 2))
  have right := (map label).comp (listDropWithInput data (const (encOut := U) 2))
  have inner (bit : Bool) := cons' ((wire_poly.comp index).prod (const (encOut := B) bit)) (const (encOut := R) [])
  exact cons' (left.prod (inner true)) (cons' (right.prod (inner false)) (const (encOut := encBoard) []))

theorem board_poly : ComputableInPolyTime board C encBoard := by
  have records := flatMapWithInput (encB := Q)
    (f := fun (_ : CNF Nat) (p : Clause Nat × Nat) => [fact p.1 p.2,denial p.1 p.2]) (zipIdx R)
    (record_pair_poly.comp (snd C Z))
  exact records.of_enc_eq fun _ => rfl

theorem scope_poly : ComputableInPolyTime scope C Ns :=
  (map (wire_poly.comp (snd R U))).comp (zipIdx R)

private theorem emit_poly : ComputableInPolyTime emit Q R := by
  have inv : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact listAppend' (fst R R) ((map inv).comp (snd R R))

theorem encode_poly : ComputableInPolyTime encode C Signals.encInput :=
  ((map emit_poly).comp board_poly).prod scope_poly

def UnitPairs (b : Board) : Prop := ∀ d ∈ b,
  ∃ v s, d.2 = [(v,s)] ∧ (∀ e ∈ b, e.2 = d.2 → e = d) ∧ ∃ e ∈ b, e.2 = [(v,!s)]

theorem board_unitPairs (f : CNF Nat) : UnitPairs (board f) := by
  have identify {r q : Clause Nat} {i j : Nat} (hr : (r,i) ∈ f.zipIdx) (hq : (q,j) ∈ f.zipIdx)
      (w : wire i = wire j) : r = q ∧ i = j := by
    have index : i = j := by unfold wire at w; omega
    subst j
    exact ⟨Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp hr).symm.trans (List.mem_zipIdx_iff_getElem?.mp hq)),rfl⟩
  intro d hd
  obtain ⟨r,i,hr,rfl | rfl⟩ := board_mem.mp hd
  · refine ⟨wire i,true,rfl,?_,denial r i,board_mem.mpr ⟨r,i,hr,.inr rfl⟩,rfl⟩
    intro e he eq
    obtain ⟨q,j,hq,rfl | rfl⟩ := board_mem.mp he
    · have w : wire i = wire j := by simpa [fact,eq_comm] using eq
      obtain ⟨rfl,rfl⟩ := identify hr hq w
      rfl
    · simp [fact,denial] at eq
  · refine ⟨wire i,false,rfl,?_,fact r i,board_mem.mpr ⟨r,i,hr,.inl rfl⟩,rfl⟩
    intro e he eq
    obtain ⟨q,j,hq,rfl | rfl⟩ := board_mem.mp he
    · simp [fact,denial] at eq
    · have w : wire i = wire j := by simpa [denial,eq_comm] using eq
      obtain ⟨rfl,rfl⟩ := identify hr hq w
      rfl

def Stalled (p : Obligations.Input) : Prop :=
  (∀ r ∈ p.1, r.length ≤ 3) ∧ PairDenials.run p = none ∧
    ∃ b, compile p = some b ∧ (∀ r ∈ b, r.1.length ≤ 2) ∧ UnitPairs b ∧
      PairDenials.consequences (b,PairDenials.catalog b) = []

theorem encode_stalled {f : CNF Nat} (shape : DistinctThree f) (nonempty : f ≠ []) : Stalled (encode f) := by
  have width : ∀ r ∈ f, r.length ≤ 3 := fun r hr => (shape r hr).1.le
  exact ⟨encode_width width,run_declines shape nonempty,board f,compile_encode f,
    fun r hr => (board_shape width r hr).1,board_unitPairs f,consequences_empty shape⟩

private theorem distinct_of_linear {f : CNF Nat} (linear : HornPair.LinearThree f) : DistinctThree f := by
  intro r used
  obtain ⟨len,count⟩ := linear.1 r used
  refine ⟨len,?_⟩
  have exactCount : (DistinctSupports.support r).card = (r.map Prod.fst).length := by
    simpa [len] using count
  change ((r.map Prod.fst : List Nat) : Multiset Nat).Nodup
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp exactCount

def reduce (f : CNF Nat) : Obligations.Input := encode (LinearEncoding.reduce f)

theorem reduce_poly : ComputableInPolyTime reduce C Signals.encInput := encode_poly.comp LinearEncoding.reduce_poly

theorem reduce_stalled (f : CNF Nat) : Stalled (reduce f) :=
  encode_stalled (distinct_of_linear (LinearEncoding.reduce_linear f).1) (LinearEncoding.reduce_linear f).2

theorem reduce_sat (f : CNF Nat) : (reduce f).1.Satisfiable ↔ f ∈ EUThreeSAT :=
  (encode_sat _).trans (LinearEncoding.reduce_preserves f)

def StalledSAT : Set Obligations.Input := {p | Stalled p ∧ p.1.Satisfiable}

theorem stalled_npHard : NPHard Signals.encInput StalledSAT :=
  EUThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f =>
    ⟨fun h => ⟨reduce_stalled f,(reduce_sat f).mpr h⟩,fun h => (reduce_sat f).mp h.2⟩⟩

theorem P_eq_NP_if_stalled_decided (decider : Obligations.Input → Bool)
    (native : ComputableInPolyTime decider Signals.encInput B)
    (correct : ∀ p, Stalled p → (decider p = true ↔ p.1.Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨decider ∘ reduce,native.comp reduce_poly,fun f => ?_⟩
    exact ((correct (reduce f) (reduce_stalled f)).trans (reduce_sat f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit
