import ResidualProbeSharedSeedPairCoverTwoPortClosure
import ResidualProbeSharedSeedPairCoverTwoPortNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin)
open Gadget (Slots labels)

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev OW := encOption W
private abbrev B := encBool
private abbrev OB := encOption B
private abbrev SC := encPair B OW
private abbrev Four := encPair N (encPair N E)
private abbrev Offers := encPair (encPair (encList N) E) (encPair Four Four)

set_option maxHeartbeats 1800000

theorem mass_poly : ComputableInPolyTime mass W N := by
  let data := (fst (encPair Es Es) N)
  exact CoverPlateau.listScore_poly.comp (data.snd'.prod (vertices_poly.comp data.fst'))

def growth (q : WeightedQuery) : Nat :=
  152 * (W q).length + 16 * (N (mass q)).length + 84

theorem growth_poly : PolyBounded (fun q : WeightedQuery => (W q).length) growth :=
  (((PolyBounded.const 152).mul .self).add ((PolyBounded.const 16).mul mass_poly.polyBounded_length)).add
    (.const 84)

private theorem name_bits {q : WeightedQuery} {x : Nat} (live : x ∈ vertices q.1.1) :
    (N x).length ≤ (W q).length := by
  obtain ⟨e,he,hx⟩ := vertices_iff.mp live
  have field : (N x).length ≤ (E e).length := hx.elim
    (fun eq => eq ▸ length_le_encPair_left N N e) (fun eq => eq ▸ length_le_encPair_right N N e)
  exact field.trans ((SizedListEncoding.length_elem_le (encL := Es) q.1.1 e he).trans
    ((length_le_encPair_left Es Es q.1).trans (length_le_encPair_left (encPair Es Es) N q)))

private theorem gadget_bits {origin q : WeightedQuery} {xs : List Nat} {u v : Nat} {s : Slots} {t : Prices}
    (names : vertices (contract q xs u v s t).1.1 ⊆ vertices origin.1.1) :
    (Es (Gadget.edges u v s (code t))).length ≤ 5 * (6 * (W origin).length + 3) := by
  have edgeBound := length_encList_le E (Gadget.edges u v s (code t))
    (b := 3 * (W origin).length + 1) (fun e he => by
      have present : e ∈ (contract q xs u v s t).1.1 := List.mem_append_right _ he
      have left := name_bits (names (vertices_iff.mpr ⟨e,present,.inl rfl⟩))
      have right := name_bits (names (vertices_iff.mpr ⟨e,present,.inr rfl⟩))
      rw [length_encPair]
      omega)
  have count : (Gadget.edges u v s (code t)).length ≤ 5 := by
    cases style : (code t).series <;> simp [Gadget.edges,style]
  rw [show 2 * (3 * (W origin).length + 1) + 1 = 6 * (W origin).length + 3 by omega] at edgeBound
  exact edgeBound.trans (Nat.mul_le_mul_right _ count)

private theorem weight_bits {origin : WeightedQuery} {s : Slots} {t : Prices}
    (names : labels s ⊆ vertices origin.1.1)
    (amounts : (code t).left ≤ mass origin ∧ (code t).right ≤ mass origin ∧ (code t).mixed ≤ mass origin) :
    (Es (Gadget.store [] s (code t))).length ≤
      4 * (4 * (W origin).length + 2 * (N (mass origin)).length + 3) := by
  have each (e : Nat × Nat) (he : e ∈ Gadget.store [] s (code t)) :
      (E e).length ≤ 2 * (W origin).length + 1 + (N (mass origin)).length := by
    have live : e.1 ∈ labels s := by
      simp only [Gadget.store,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [labels]
    have charge : e.2 ≤ mass origin := by
      simp only [Gadget.store,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact amounts.1
      · exact amounts.2.1
      · exact amounts.2.2
      · exact amounts.2.2
    have bits := name_bits (names live)
    have value : (N e.2).length ≤ (N (mass origin)).length := length_encNat_mono charge
    rw [length_encPair]
    omega
  have bound := length_encList_le E (Gadget.store [] s (code t)) each
  change (Es (Gadget.store [] s (code t))).length ≤ 4 * _ at bound
  exact bound.trans (by omega)

theorem contract_bits {origin q : WeightedQuery} {xs : List Nat} {u v : Nat} {s : Slots} {t : Prices}
    (names : vertices q.1.1 ⊆ vertices origin.1.1) (small : mass q ≤ mass origin)
    (boundary : CoverPlateau.ports q.1.1 xs = [u,v]) (slots : labels s ⊆ xs)
    (scope : xs ⊆ vertices q.1.1) (profile : Profile q.1.1 q.1.2 xs u v t) :
    (W (contract q xs u v s t)).length ≤ (W q).length + growth origin := by
  have retained := contract_names t boundary slots scope
  have newNames : vertices (contract q xs u v s t).1.1 ⊆ vertices origin.1.1 :=
    fun _ h => names (retained h)
  have edges := gadget_bits (origin := origin) newNames
  have amounts := pieces_bounded scope profile
  have weights := weight_bits (s := s) (t := t) (fun _ h => names (scope (slots h)))
    ⟨amounts.1.trans small,amounts.2.1.trans small,amounts.2.2.trans small⟩
  have filtered : (Es (Pivot.drop q.1.1 xs)).length ≤ (Es q.1.1).length :=
    length_encList_sublist E List.filter_sublist
  have graphSize : (Es (Pivot.drop q.1.1 xs ++ Gadget.edges u v s (code t))).length ≤
      (Es q.1.1).length + 5 * (6 * (W origin).length + 3) := by
    rw [encList_append,List.length_append]
    exact Nat.add_le_add filtered edges
  have storeSize : (Es (Gadget.store q.1.2 s (code t))).length ≤
      (Es q.1.2).length + 4 * (4 * (W origin).length + 2 * (N (mass origin)).length + 3) := by
    change (Es (Gadget.store [] s (code t) ++ q.1.2)).length ≤ _
    rw [encList_append,List.length_append,Nat.add_comm]
    exact Nat.add_le_add (Nat.le_refl _) weights
  have budget : (N (q.2 - (code t).fixed)).length ≤ (N q.2).length :=
    length_encNat_mono (Nat.sub_le q.2 (code t).fixed)
  simp only [contract,length_encPair] at *
  unfold growth
  simp only [length_encPair]
  omega

def Bounded (origin : WeightedQuery) (s : State) : Prop :=
  s.elim True (fun q => vertices q.1.1 ⊆ vertices origin.1.1 ∧ mass q ≤ mass origin)

private theorem step_bounds {origin : WeightedQuery} {s : State} (before : Bounded origin s) :
    Bounded origin (step s) ∧ (OW (step s)).length ≤ (OW s).length + growth origin := by
  cases s with
  | none => exact ⟨trivial,Nat.le_add_right ..⟩
  | some q =>
    obtain ⟨names,small⟩ := before
    cases found : discover q with
    | none => simpa [step,reduce,found] using
        (show Bounded origin (some q) ∧ (OW (some q)).length ≤ (OW (some q)).length + growth origin
          from ⟨⟨names,small⟩,Nat.le_add_right ..⟩)
    | some o =>
      by_cases canPay : (code o.2.2).fixed ≤ q.2
      · obtain ⟨⟨boundary,valid,slots,_,_,profile⟩,scope⟩ := discover_exact found
        have retained := contract_names o.2.2 boundary slots scope
        have cost := contract_mass boundary valid slots scope profile
        have bits := contract_bits names small boundary slots scope profile
        simp only [step,Option.bind_some,reduce,found,Option.elim_some,commit,canPay,ite_true,Bounded,
          encOption_some,List.length_cons,Option.elim_some]
        exact ⟨⟨fun _ h => names (retained h),(Nat.le_add_left ..).trans (cost.trans small)⟩,by omega⟩
      · simp [step,reduce,found,commit,canPay,Bounded,encOption_none,encOption_some]

attribute [local irreducible] reduce discover commit contract

theorem step_poly : ComputableInPolyTime step OW OW := by
  have body := optionElimWithInput (body := fun (_ : State) q => reduce q) (id' (encIn := OW))
    (const none) (reduce_poly.comp (snd OW W))
  exact body.of_enc_eq (fun s => by cases s <;> rfl)

theorem tick_poly : ComputableInPolyTime tick SC SC := by
  let pending : ComputableInPolyTime (fun (q : WeightedQuery) => (discover q).elim (true,some q)
      (fun o => (false,commit q o))) W SC := by
    have ready := (const (encOut := B) true).prod (optionSome W)
    have spend := (const (encIn := encPair W Offers) (encOut := B) false).prod commit_poly
    exact optionElimWithInput (body := fun (q : WeightedQuery) o => (false,commit q o))
      discover_poly ready spend
  have active := optionElimWithInput (body := fun (_ : ScanState) q =>
    (discover q).elim (true,some q) (fun o => (false,commit q o)))
    (snd B OW) (const (encOut := SC) (true,none)) (pending.comp (snd SC W))
  exact ((fst B OW).ite (id' (encIn := SC)) active).of_enc_eq (fun _ => rfl)

attribute [local irreducible] tick

theorem run_early_poly : ComputableInPolyTime runEarly W OW := by
  let count := (length_list N).comp (vertices_poly.comp (fst (encPair Es Es) N).fst')
  let start := (const (encIn := W) (encOut := B) false).prod (optionSome W)
  have scan := (iterate_spec count start tick_poly
    (fun q i s => (s.1 = true → step s.2 = s.2) ∧ Bounded q s.2 ∧
      (SC s).length ≤ (SC (false,some q)).length + i * growth q)
    (fun _ => ⟨by simp,⟨fun _ h => h,Nat.le_refl _⟩,by simp⟩)
    (fun q i s _ h => by
      obtain ⟨marked,bounded,before⟩ := h
      obtain ⟨next,delta⟩ := step_bounds bounded
      have state := tick_projection marked
      have bits : (SC (tick s)).length ≤ (SC s).length + growth q := by
        simp only [length_encPair,encBool_apply,List.length_singleton,state]
        omega
      refine ⟨tick_marks marked,state.symm ▸ next,?_⟩
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
        bits.trans (Nat.add_le_add_right before (growth q)))
    (start.polyBounded_length.add (count.polyBounded.mul growth_poly))
    (fun q _ _ rounds h => h.2.2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right (growth q) rounds) _))).1
  exact (snd B OW).comp scan

theorem run_poly : ComputableInPolyTime run W OW :=
  run_early_poly.of_enc_eq (fun q => congrArg OW (run_early_eq q).symm)

attribute [local irreducible] runEarly PendantCredit.solve

theorem solve_poly : ComputableInPolyTime solve W OB :=
  optionElimWithInput (body := fun (_ : WeightedQuery) rest => PendantCredit.solve rest)
    run_early_poly (const (some false)) (PendantCredit.solve_poly.comp (snd W W))

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => TwoPortPrices.portfolio k cap width q)

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {answer : Bool}
    (h : portfolio k cap width q = some answer) : answer = true ↔ weightedWithin q := by
  cases new : solve q with
  | none => exact TwoPortPrices.portfolio_exact (by simpa [portfolio,new] using h)
  | some value =>
    have eq : value = answer := by simpa [portfolio,new] using h
    exact eq ▸ solve_exact new

theorem portfolio_preserves {k cap width : Nat} {q : WeightedQuery} {answer : Bool}
    (h : TwoPortPrices.portfolio k cap width q = some answer) : portfolio k cap width q = some answer := by
  cases new : solve q with
  | none => simpa [portfolio,new] using h
  | some value =>
    have eq := Bool.eq_iff_iff.mpr ((solve_exact new).trans (TwoPortPrices.portfolio_exact h).symm)
    simp [portfolio,new,eq]

attribute [local irreducible] solve TwoPortPrices.portfolio

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W OB := by
  have combined := optionElimWithInput (body := fun (_ : WeightedQuery) v => some v) solve_poly
    (TwoPortPrices.portfolio_poly k cap width) ((optionSome B).comp (snd W B))
  exact combined.of_enc_eq (fun q => by cases h : solve q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Closure
