import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullExport

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
set_option maxHeartbeats 2400000

def remainder (cap : Nat) (r : TallyRow) (anchor : Mask) : Equations :=
  AffineRelativeBasis.select (raw cap r anchor) (Period.Learn.close cap r)

theorem remainder_zero (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r) :
    Period.Learn.Homogeneous (remainder cap r anchor) := by
  intro e em
  have present := (AffineRelativeBasis.select_sublist (raw cap r anchor) (Period.Learn.close cap r)).subset em
  exact (Period.Learn.close_good cap r valid).1 e (List.mem_reverse.mp present)

theorem combined_compact (cap : Nat) (r : TallyRow) (anchor : Mask) :
    remainder cap r anchor ++ hull cap r anchor =
      GuardBasis.compact (raw cap r anchor ++ Period.Learn.close cap r) := by
  rw [AffineRelativeBasis.compact_append,hull_compact]
  rfl

theorem combined_exact (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (live : Direction.Holds anchor.contains r) (a : Nat→Bool) :
    (remainder cap r anchor ++ hull cap r anchor).Holds a↔(Period.Learn.close cap r).Holds a := by
  rw [combined_compact,GuardBasis.compact_exact,AffineRelativeBasis.holds_append]
  exact ⟨And.right,fun h=>⟨periods_in_hull cap r anchor valid live a h,h⟩⟩

theorem rank_balance (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (live : Direction.Holds anchor.contains r) :
    (remainder cap r anchor).length+(hull cap r anchor).length=(Period.Learn.close cap r).length := by
  let p := Period.Learn.close cap r
  let t := remainder cap r anchor ++ hull cap r anchor
  have eq (a : Nat→Bool) : t.Holds a↔p.Holds a := combined_exact cap r anchor valid live a
  have pg := Period.Learn.close_good cap r valid
  have minimal := GuardBasis.rowMinimal_of_realizes p pg.1 pg.2.1
  have lo : p.length≤t.length := minimal _ eq
  have bothZero : (raw cap r anchor ++ p).Holds (fun _=>false) :=
    (AffineRelativeBasis.holds_append _ _ _).mpr ⟨raw_zero cap r anchor,pg.1⟩
  have compactMinimal := GuardBasis.compact_rowMinimal (raw cap r anchor++p) bothZero
  have hi : t.length≤p.length := by
    have side (a : Nat→Bool) : p.Holds a↔(GuardBasis.compact (raw cap r anchor++p)).Holds a := by
      rw [←combined_compact]
      exact (eq a).symm
    have n := compactMinimal p side
    rw [←combined_compact] at n
    exact n
  have equal := Nat.le_antisymm hi lo
  simpa only [t,p,List.length_append] using equal

theorem signed_shift (h : Equations) (anchor : Mask) (zero : Period.Learn.Homogeneous h) (a b : Nat→Bool)
    (ha : (signed h anchor).Holds a) (hb : (signed h anchor).Holds b) :
    h.Holds (Quotient.shift a b) := by
  intro e em
  have aa := ha (⟨e.vars,linear e.vars anchor.contains⟩ : Eqn) (List.mem_map_of_mem em)
  have bb := hb (⟨e.vars,linear e.vars anchor.contains⟩ : Eqn) (List.mem_map_of_mem em)
  change linear e.vars a=linear e.vars anchor.contains at aa
  change linear e.vars b=linear e.vars anchor.contains at bb
  change linear e.vars (Quotient.shift a b)=e.rhs
  rw [Quotient.linear_shift,aa,bb,Period.Learn.homogeneous_rhs h zero e em]
  cases linear e.vars anchor.contains <;> rfl

theorem fibre_exact (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (live : Direction.Holds anchor.contains r) (a b : Nat→Bool)
    (ha : (signed (hull cap r anchor) anchor).Holds a) (hb : (signed (hull cap r anchor) anchor).Holds b)
    (same : Period.QuotientRow.signature (remainder cap r anchor) a=
      Period.QuotientRow.signature (remainder cap r anchor) b) :
    Direction.Holds a r↔Direction.Holds b r := by
  have small := (equal_evaluations (remainder cap r anchor) (remainder_zero cap r anchor valid) a b).mp same
  have base := signed_shift _ anchor (hull_zero cap r anchor) a b ha hb
  have old := (combined_exact cap r anchor valid live _).mp
    ((AffineRelativeBasis.holds_append _ _ _).mpr ⟨small,base⟩)
  have eq := (equal_evaluations (Period.Learn.close cap r) (Period.Learn.close_good cap r valid).1 a b).mpr old
  exact Period.QuotientRow.fibre_exact cap r valid a b eq

def permitted (r : TallyRow) (h q : Equations) (bs : List Bool) : Bool :=
  r.2.contains (Gram.read (Period.QuotientRow.zeroModel (h++Period.QuotientRow.withBits q bs)).contains r.1)

theorem permitted_exact (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (live : Direction.Holds anchor.contains r) (a : Nat→Bool) (fit : (signed (hull cap r anchor) anchor).Holds a) :
    permitted r (signed (hull cap r anchor) anchor) (remainder cap r anchor)
      (Period.QuotientRow.signature (remainder cap r anchor) a)=true↔Direction.Holds a r := by
  let h := signed (hull cap r anchor) anchor
  let q := remainder cap r anchor
  let bs := Period.QuotientRow.signature q a
  let board := h++Period.QuotientRow.withBits q bs
  have len := Period.QuotientRow.signature_length q a
  have known : board.Holds a := (AffineRelativeBasis.holds_append _ _ _).mpr
    ⟨fit,(Period.QuotientRow.with_bits_exact q bs len a).mpr rfl⟩
  have model := Period.QuotientRow.zero_model_exact board ⟨a,known⟩
  obtain ⟨base,read⟩ := (AffineRelativeBasis.holds_append _ _ _).mp model
  have eq := (Period.QuotientRow.with_bits_exact q bs len _).mp read
  exact List.contains_iff_mem.trans (fibre_exact cap r anchor valid live _ a base fit eq)

def denials (k : Nat) (r : TallyRow) (h q : Equations) : List Equations :=
  ((Period.QuotientRow.words k q).filter fun bs=> !permitted r h q bs).map (Period.QuotientRow.withBits q)

theorem denials_exact (k cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (live : Direction.Holds anchor.contains r) (fits : (remainder cap r anchor).length≤k)
    (a : Nat→Bool) :
    ((signed (hull cap r anchor) anchor).Holds a ∧
      ∀ d∈denials k r (signed (hull cap r anchor) anchor) (remainder cap r anchor),¬d.Holds a)↔Direction.Holds a r := by
  let h := signed (hull cap r anchor) anchor
  let q := remainder cap r anchor
  constructor
  · rintro ⟨fit,all⟩
    by_contra no
    let bs := Period.QuotientRow.signature q a
    have bm : bs∈Period.QuotientRow.words k q :=
      (Period.QuotientRow.words_exact k q fits bs).mpr (Period.QuotientRow.signature_length q a)
    have denied : permitted r h q bs=false := Bool.eq_false_iff.mpr
      (fun yes=>no ((permitted_exact cap r anchor valid live a fit).mp yes))
    have dm : Period.QuotientRow.withBits q bs∈denials k r h q :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨bm,by simp [denied]⟩)
    exact all _ dm ((Period.QuotientRow.with_bits_exact q bs (Period.QuotientRow.signature_length q a) a).mpr rfl)
  · intro fit
    have base := hull_sound cap r anchor valid a fit
    refine ⟨base,?_⟩
    intro d dm rejected
    obtain ⟨bs,bm,rfl⟩ := List.mem_map.mp dm
    obtain ⟨inWords,denied⟩ := List.mem_filter.mp bm
    have len := (Period.QuotientRow.words_exact k q fits bs).mp inWords
    have eq := (Period.QuotientRow.with_bits_exact q bs len a).mp rejected
    rw [←eq] at denied
    have yes := (permitted_exact cap r anchor valid live a base).mpr fit
    simp [q,yes] at denied

abbrev Packet := Equations×Option (List Equations)

def packet (k cap : Nat) (r : TallyRow) : Packet :=
  match initial cap r with
  | none=>([⟨[],true⟩],some [])
  | some anchor=>
    let h := signed (hull cap r anchor) anchor
    let q := remainder cap r anchor
    (h,if q.length≤k then some (denials k r h q) else none)

theorem packet_sound (k cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r)
    (a : Nat→Bool) (fit : Direction.Holds a r) :
    (packet k cap r).1.Holds a ∧ ∀ d∈(packet k cap r).2.getD [],¬d.Holds a := by
  cases init : initial cap r with
  | none => exact False.elim (((initial_none cap r valid).mp init) ⟨a,fit⟩)
  | some anchor =>
    have live := initial_sound cap r anchor valid init
    by_cases h : (remainder cap r anchor).length≤k
    · simpa [packet,init,h] using (denials_exact k cap r anchor valid live h a).mpr fit
    · simp [packet,init,h,hull_sound cap r anchor valid a fit]

theorem packet_complete (k cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r)
    (a : Nat→Bool) (gate : (packet k cap r).2.isSome=true)
    (fit : (packet k cap r).1.Holds a ∧ ∀ d∈(packet k cap r).2.getD [],¬d.Holds a) :
    Direction.Holds a r := by
  cases init : initial cap r with
  | none =>
    have bad := fit.1 (⟨[],true⟩ : Eqn) (by simp [packet,init])
    contradiction
  | some anchor =>
    have live := initial_sound cap r anchor valid init
    by_cases h : (remainder cap r anchor).length≤k
    · exact (denials_exact k cap r anchor valid live h a).mp (by simpa [packet,init,h] using fit)
    · simp [packet,init,h] at gate

theorem packet_count (k cap : Nat) (r : TallyRow) :
    ((packet k cap r).2.getD []).length≤2^k ∧
    ∀ d∈(packet k cap r).2.getD [],d.length≤k := by
  cases init : initial cap r with
  | none => simp [packet,init]
  | some anchor =>
    by_cases fits : (remainder cap r anchor).length≤k
    · simp only [packet,init,fits,ite_true,Option.getD_some]
      let q := remainder cap r anchor
      have count : (Period.QuotientRow.words k q).length=2^q.length := by
        unfold Period.QuotientRow.words
        rw [ClosedComponentSqueeze.assignments_count (by simpa using fits),List.length_range]
      constructor
      · unfold denials
        exact (List.length_map _).le.trans ((List.length_filter_le _ _).trans
          (count.le.trans (Nat.pow_le_pow_right (by decide) fits)))
      · intro d dm
        obtain ⟨bs,bm,rfl⟩ := List.mem_map.mp dm
        rw [Period.QuotientRow.with_bits_length q bs
          ((Period.QuotientRow.words_exact k q fits bs).mp (List.mem_filter.mp bm).1)]
        exact fits
    · simp [packet,init,fits]

#print axioms combined_exact
#print axioms rank_balance
#print axioms fibre_exact
#print axioms permitted_exact
#print axioms denials_exact
#print axioms packet_sound
#print axioms packet_complete
#print axioms packet_count

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull
