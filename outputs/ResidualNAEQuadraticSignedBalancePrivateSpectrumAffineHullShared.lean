import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullQuotientNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Shared

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
open CanonicalResidual.PhaseJoin.AffineCoverLeaf (Query SAT)
set_option maxHeartbeats 2400000

abbrev Plan := TallyRow×Equations×Equations
abbrev Plans := List Plan

def summary (cap : Nat) (r : TallyRow) : Equations×Equations :=
  match initial cap r with
  | none=>([⟨[],true⟩],[])
  | some anchor=>(signed (hull cap r anchor) anchor,remainder cap r anchor)

def Sound (p : Plan) : Prop :=
  (∀ a,Direction.Holds a p.1→p.2.1.Holds a) ∧ Period.Learn.Homogeneous p.2.2 ∧
  (∀ a b,p.2.1.Holds a→p.2.1.Holds b→Period.QuotientRow.signature p.2.2 a=
      Period.QuotientRow.signature p.2.2 b→(Direction.Holds a p.1↔Direction.Holds b p.1))

theorem summary_sound (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) : Sound (r,summary cap r) := by
  unfold summary
  cases init : initial cap r with
  | none =>
    refine ⟨?_,?_,?_⟩
    · intro a fit
      exact False.elim (((initial_none cap r valid).mp init) ⟨a,fit⟩)
    · intro e em
      exact False.elim (List.not_mem_nil em)
    · intro a b ha hb same
      have bad := ha (⟨[],true⟩ : Eqn) List.mem_cons_self
      contradiction
  | some anchor =>
    have live := initial_sound cap r anchor valid init
    exact ⟨fun a fit=>hull_sound cap r anchor valid a fit,remainder_zero cap r anchor valid,
      fun a b ha hb same=>fibre_exact cap r anchor valid live a b ha hb same⟩

def plans (cap : Nat) (s : TallyState) : Plans := s.2.map fun r=>(r,summary cap r)

def background (g : Equations) (ps : Plans) : Equations := g++ps.flatMap fun p=>p.2.1

theorem plans_sound (cap : Nat) (s : TallyState) (valid : TallyBank.ValidState cap s) (p : Plan)
    (pm : p∈plans cap s) : Sound p := by
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp pm
  exact summary_sound cap r (valid r rm)

theorem background_sound (cap : Nat) (s : TallyState) (valid : TallyBank.ValidState cap s) (a : Nat→Bool)
    (fit : Direction.Models s a) : (background s.1 (plans cap s)).Holds a := by
  apply (AffineRelativeBasis.holds_append _ _ _).mpr
  refine ⟨fit.1,?_⟩
  intro e em
  obtain ⟨p,pm,inside⟩ := List.mem_flatMap.mp em
  have source : p.1∈s.2 := by
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp pm
    exact rm
  exact (plans_sound cap s valid p pm).1 a (fit.2 p.1 source) e inside

theorem background_source (g : Equations) (ps : Plans) (a : Nat→Bool)
    (fit : (background g ps).Holds a) : g.Holds a :=
  ((AffineRelativeBasis.holds_append _ _ _).mp fit).1

theorem background_local (g : Equations) (ps : Plans) (a : Nat→Bool)
    (fit : (background g ps).Holds a) (p : Plan) (pm : p∈ps) : p.2.1.Holds a := by
  intro e em
  exact fit e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,pm,em⟩))

def homogeneous (g : Equations) : Equations := g.map fun e=>Period.Learn.equation e.vars

theorem homogeneous_shift (g : Equations) (a b : Nat→Bool) (ha : g.Holds a) (hb : g.Holds b) :
    (homogeneous g).Holds (Quotient.shift a b) := by
  intro e em
  obtain ⟨f,fm,rfl⟩ := List.mem_map.mp em
  have aa : linear f.vars a=f.rhs := ha f fm
  have bb : linear f.vars b=f.rhs := hb f fm
  change linear f.vars (Quotient.shift a b)=false
  rw [Quotient.linear_shift,aa,bb]
  cases f.rhs <;> rfl

def relative (g : Equations) (p : Plan) : Equations := AffineRelativeBasis.select (homogeneous g) p.2.2

theorem relative_zero (g : Equations) (p : Plan) (sound : Sound p) :
    Period.Learn.Homogeneous (relative g p) := by
  intro e em
  exact sound.2.1 e (List.mem_reverse.mp ((AffineRelativeBasis.select_sublist _ _).subset em))

theorem relative_length (g : Equations) (p : Plan) : (relative g p).length≤p.2.2.length :=
  AffineRelativeBasis.select_length _ _

theorem relative_fibre (g : Equations) (p : Plan) (sound : Sound p)
    (entails : ∀ a,g.Holds a→p.2.1.Holds a) (a b : Nat→Bool) (ha : g.Holds a) (hb : g.Holds b)
    (same : Period.QuotientRow.signature (relative g p) a=Period.QuotientRow.signature (relative g p) b) :
    Direction.Holds a p.1↔Direction.Holds b p.1 := by
  have small := (equal_evaluations (relative g p) (relative_zero g p sound) a b).mp same
  have base := homogeneous_shift g a b ha hb
  have old := (AffineRelativeBasis.select_exact (homogeneous g) p.2.2 _ base).mp small
  have eq := (equal_evaluations p.2.2 sound.2.1 a b).mpr old
  exact sound.2.2 a b (entails a ha) (entails b hb) eq

theorem permitted_exact (g : Equations) (p : Plan) (sound : Sound p)
    (entails : ∀ a,g.Holds a→p.2.1.Holds a) (a : Nat→Bool) (fit : g.Holds a) :
    AffineHull.permitted p.1 g (relative g p)
      (Period.QuotientRow.signature (relative g p) a)=true↔Direction.Holds a p.1 := by
  let q := relative g p
  let bs := Period.QuotientRow.signature q a
  let board := g++Period.QuotientRow.withBits q bs
  have len := Period.QuotientRow.signature_length q a
  have known : board.Holds a := (AffineRelativeBasis.holds_append _ _ _).mpr
    ⟨fit,(Period.QuotientRow.with_bits_exact q bs len a).mpr rfl⟩
  have model := Period.QuotientRow.zero_model_exact board ⟨a,known⟩
  obtain ⟨base,read⟩ := (AffineRelativeBasis.holds_append _ _ _).mp model
  have eq := (Period.QuotientRow.with_bits_exact q bs len _).mp read
  exact List.contains_iff_mem.trans (relative_fibre g p sound entails _ a base fit eq)

theorem denials_exact (k : Nat) (g : Equations) (p : Plan) (sound : Sound p)
    (entails : ∀ a,g.Holds a→p.2.1.Holds a) (fits : (relative g p).length≤k) (a : Nat→Bool) (base : g.Holds a) :
    (∀ d∈denials k p.1 g (relative g p),¬d.Holds a)↔Direction.Holds a p.1 := by
  let q := relative g p
  constructor
  · intro all
    by_contra no
    let bs := Period.QuotientRow.signature q a
    have bm : bs∈Period.QuotientRow.words k q :=
      (Period.QuotientRow.words_exact k q fits bs).mpr (Period.QuotientRow.signature_length q a)
    have denied : AffineHull.permitted p.1 g q bs=false := Bool.eq_false_iff.mpr
      (fun yes=>no ((permitted_exact g p sound entails a base).mp yes))
    have dm : Period.QuotientRow.withBits q bs∈denials k p.1 g q :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨bm,by simp [denied]⟩)
    exact all _ dm ((Period.QuotientRow.with_bits_exact q bs (Period.QuotientRow.signature_length q a) a).mpr rfl)
  · intro fit d dm rejected
    obtain ⟨bs,bm,rfl⟩ := List.mem_map.mp dm
    obtain ⟨inWords,denied⟩ := List.mem_filter.mp bm
    have len := (Period.QuotientRow.words_exact k q fits bs).mp inWords
    have eq := (Period.QuotientRow.with_bits_exact q bs len a).mp rejected
    rw [←eq] at denied
    have yes := (permitted_exact g p sound entails a base).mpr fit
    simp [q,yes] at denied

def report (k : Nat) (g : Equations) (p : Plan) : Option (List Equations) :=
  let q := relative g p
  if q.length≤k then some (denials k p.1 g q) else none

theorem report_exact (k : Nat) (g : Equations) (p : Plan) (sound : Sound p)
    (entails : ∀ a,g.Holds a→p.2.1.Holds a) (ds : List Equations) (hit : report k g p=some ds)
    (a : Nat→Bool) (base : g.Holds a) :
    (∀ d∈ds,¬d.Holds a)↔Direction.Holds a p.1 := by
  unfold report at hit
  dsimp only at hit
  split at hit
  · rename_i fits
    obtain rfl := Option.some.inj hit
    exact denials_exact k g p sound entails fits a base
  · contradiction

theorem report_ready (k : Nat) (g : Equations) (p : Plan) :
    (report k g p).isSome=true↔(relative g p).length≤k := by
  by_cases fits : (relative g p).length≤k <;> simp [report,fits]

theorem report_count (k : Nat) (g : Equations) (p : Plan) (ds : List Equations) (hit : report k g p=some ds) :
    ds.length≤2^k ∧ ∀ d∈ds,d.length≤k := by
  unfold report at hit
  dsimp only at hit
  split at hit
  · rename_i fits
    obtain rfl := Option.some.inj hit
    let q := relative g p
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
  · contradiction

#print axioms summary_sound
#print axioms background_sound
#print axioms homogeneous_shift
#print axioms relative_length
#print axioms relative_fibre
#print axioms report_exact
#print axioms report_ready
#print axioms report_count

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Shared
