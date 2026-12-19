import ResidualAffineCoverGuardTrailBound

/-! At rank four, a genuinely new refutation on an expanding linear
formula has just two local patterns on five relative variables. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select_length)
open DistinctSupports (support)
open Linear (Nonzero query Pins make_pins)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
  (value_zero value_one value_mix)

set_option maxRecDepth 12300
set_option maxHeartbeats 2500000

private theorem singleton_exit {f : CNF Nat} {h k : Equations} {c : Clause Nat}
    (walk : Trail f h [c] k) :
    ∃ e : Eqn,k = h ++ [AffineWidthTwo.negate e] ∧ AffineRelativeBasis.Presents h (make c) [e] := by
  cases walk with
  | extend earlier used fresh live one presentation =>
    cases earlier
    exact ⟨_,rfl,presentation⟩

private theorem other_side_pins {h : Equations} {e : Eqn} {s : Finset Nat}
    {a b : Assignment} (aH : h.Holds a) (aE : e.Holds a) (bH : h.Holds b) (bE : ¬ e.Holds b)
    (fixed : ∀ t : Assignment,(h ++ [AffineWidthTwo.negate e]).Holds t → Pins s (relative b) t)
    {t : Assignment} (tH : h.Holds t) (tE : e.Holds t) : Pins s (relative a) t := by
  let mix : Assignment := fun v => a v + t v + b v
  have mixH : h.Holds mix := AffineWidthTwo.mix3 aH tH bH
  have off : ¬ e.Holds mix := by
    apply (value_one ..).mp
    rw [value_mix,(value_zero ..).mpr aE,(value_zero ..).mpr tE,(value_one ..).mpr bE]
    rfl
  have mixNeg : AffineSystem.Holds [AffineWidthTwo.negate e] mix := by
    simpa [AffineSystem.Holds,AffineWidthTwo.negate_exact] using off
  have equality := fixed mix ((holds_append ..).mpr ⟨mixH,mixNeg⟩)
  intro v seen
  have cancel : ∀ x x₀ y y₀ z z₀ : Bool,
      (((x+y+z) ^^ (x₀+y₀+z₀))) = (z ^^ z₀) →
      (y ^^ y₀) = (x ^^ x₀) := by decide
  exact cancel (a v) (a 0) (t v) (t 0) (b v) (b 0) (equality v seen)

private theorem exact_fiber {s : Finset Nat} {b : Equations} {a : Assignment}
    (nz : 0 ∉ s) (on : b.Holds a) (size : rank [] b ≤ s.card)
    (fixed : ∀ t : Assignment,b.Holds t → Pins s (relative a) t) (t : Assignment) :
    b.Holds t ↔ Pins s (relative a) t := by
  have inside : Entails b (pinRows s a) := fun w hw => (pinRows_exact ..).mpr (fixed w hw)
  have back := (rank_entailment ⟨a,on⟩ inside).2 (by rwa [pinRows_rank s a nz])
  exact ⟨fixed t,fun pins => back t ((pinRows_exact ..).mpr pins)⟩

theorem rank_four_two_patterns {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    (expands : ExpansionThrough f 4) {h : Equations} (size : rank [] h = 4)
    (live : XORSAT.Satisfiable h) (refuted : impossible (query f) h = true) :
    (∃ c ∈ f, Entails h (make c)) ∨
      ∃ c ∈ f,∃ d ∈ f,c ≠ d ∧ (support c ∩ support d).card = 1 ∧
        ∃ a b : Assignment,(make c).Holds a ∧ ¬ (make d).Holds a ∧
          (make d).Holds b ∧ ¬ (make c).Holds b ∧
          ∀ t : Assignment,h.Holds t ↔
            Pins (support c ∪ support d) (relative a) t ∨ Pins (support c ∪ support d) (relative b) t := by
  classical
  by_cases trivial : ∃ c ∈ f, Entails h (make c)
  · exact Or.inl trivial
  · have shape := CoveredPivot.Linear.exact_three linear
    obtain ⟨trace,cert,small⟩ := small_rank_refutation shape nz live refuted size.le (by decide) expands
    obtain ⟨d,past,k,traceEq,walk,endRank⟩ := cert.last
    have hd : d ∈ f := cert.included (by simp [traceEq])
    cases past with
    | nil =>
      cases walk
      have compatible : XORSAT.Satisfiable (make d ++ h) := by
        obtain ⟨a,hHere⟩ := live
        obtain ⟨c,cHere,off⟩ := cert.refutes a hHere
        obtain rfl : c = d := by simpa [traceEq] using cHere
        exact ⟨a,(holds_append ..).mpr ⟨off,hHere⟩⟩
      exact (trivial ⟨d,hd,(rank_zero_iff compatible).mp endRank⟩).elim
    | cons c tail =>
      have empty : tail = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [traceEq,List.length_cons] at small
        omega
      subst tail
      have hc : c ∈ f := cert.included (by simp [traceEq])
      have distinct : c ≠ d := by
        have nd := cert.distinct
        rw [traceEq] at nd
        simpa [eq_comm] using nd
      obtain ⟨e,rfl,pres⟩ := singleton_exit walk
      obtain ⟨b,bOn⟩ := trail_live live walk
      obtain ⟨bH,bNeg⟩ := (holds_append ..).mp bOn
      have bOff := ((trail_exact walk b).mp bOn).2 c (by simp)
      have bE := (AffineWidthTwo.negate_exact e b).mp (bNeg (AffineWidthTwo.negate e) (by simp))
      have forced := (rank_zero_iff ⟨b,(holds_append ..).mpr ⟨?_,bOn⟩⟩).mp endRank
      · have missing : ¬ Entails h (make d) := fun yes => trivial ⟨d,hd,yes⟩
        obtain ⟨a,hole⟩ := not_forall.mp missing
        obtain ⟨aH,aOff⟩ := not_imp.mp hole
        have aE : e.Holds a := by
          by_contra off
          have aNeg : AffineSystem.Holds [AffineWidthTwo.negate e] a := by
            simpa [AffineSystem.Holds,AffineWidthTwo.negate_exact] using off
          exact aOff (forced a ((holds_append ..).mpr ⟨aH,aNeg⟩))
        have aBad := (pres a aH).mp (by simpa [AffineSystem.Holds] using aE)
        let s := support c ∪ support d
        have footprintEq : footprint trace = s := by
          rw [traceEq]
          simp [footprint,s,Finset.union_comm]
        have supportLimit := cert.terminal
        rw [footprintEq,size,traceEq] at supportLimit
        have cardUnion := Finset.card_union_add_card_inter (support c) (support d)
        have smallOverlap := linear.2 c hc d hd distinct
        have cSize := (linear.1 c hc).2
        have dSize := (linear.1 d hd).2
        rw [cSize,dSize] at cardUnion
        change s.card + (support c ∩ support d).card = 3 + 3 at cardUnion
        have shared : (support c ∩ support d).card = 1 := by
          change s.card + 1 ≤ 4 + 2 at supportLimit
          omega
        have sSize : s.card = 5 := by omega
        have noZero : 0 ∉ s := fun hit => (Finset.mem_union.mp hit).elim (nz c hc) (nz d hd)
        have bFixed (t : Assignment) (on : (h ++ [AffineWidthTwo.negate e]).Holds t) :
            Pins s (relative b) t := by
          intro v used
          rcases Finset.mem_union.mp used with left | right
          · exact pinned_after_exit (shape c hc) pres aH aBad bOn on v left
          · exact ((make_pins (shape d hd) t).mp (forced t on) v right).trans
              (((make_pins (shape d hd) b).mp (forced b bOn) v right).symm)
        have aOn : (h ++ [e]).Holds a :=
          (holds_append ..).mpr ⟨aH,by simpa [AffineSystem.Holds] using aE⟩
        have rankCap (r : Eqn) : rank [] (h ++ [r]) ≤ s.card := by
          rw [absolute_append,size,sSize]
          have one : rank h [r] ≤ 1 := select_length _ _
          omega
        have first (t : Assignment) : (h ++ [e]).Holds t ↔ Pins s (relative a) t := by
          apply exact_fiber noZero aOn (rankCap e) _ t
          intro x on
          obtain ⟨xH,xE⟩ := (holds_append ..).mp on
          exact other_side_pins aH aE bH bE bFixed xH (xE e (by simp))
        have second := exact_fiber noZero bOn (rankCap (AffineWidthTwo.negate e)) bFixed
        refine Or.inr ⟨c,hc,d,hd,distinct,shared,a,b,aBad,aOff,forced b bOn,bOff,fun t => ?_⟩
        rw [← first t,← second t,holds_append,holds_append]
        simp only [AffineSystem.Holds,List.forall_mem_singleton,AffineWidthTwo.negate_exact]
        tauto
      · have satisfies : h.Holds b := bH
        obtain ⟨r,inTrace,bad⟩ := cert.refutes b satisfies
        have cases : r = d ∨ r = c := by simpa [traceEq] using inTrace
        exact cases.elim (fun eq => eq ▸ bad) (fun eq => (bOff (eq ▸ bad)).elim)

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
