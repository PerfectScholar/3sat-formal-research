import ResidualAffinePhaseMaskGramHullGrow

/-! Recover the least affine envelope of the support of an explicit signed table. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations Eqn Board)
open Cofactor (Assignment)
open AffineClauseLearning (pin)

abbrev Frame := (Table × Names) × Equations

def escapePoint (p : Frame) : Option (Pins × Eqn) :=
  (escape (p.1.1,p.2)).bind fun e =>
    (witness ((p.1.1,[AffineWidthTwo.negate e]),p.1.2)).map fun w => (w,e)

theorem escapePoint_none (p : Frame) : escapePoint p = none ↔ Closed (p.1.1,p.2) := by
  rw [← escape_none]
  cases h : escape (p.1.1,p.2) with
  | none => simp [escapePoint,h]
  | some e =>
    have hit : occurs (p.1.1,[AffineWidthTwo.negate e]) = true :=
      List.find?_some (p := fun r => occurs (p.1.1,[AffineWidthTwo.negate r])) h
    simp only [escapePoint,h,Option.bind_some,witness,hit,ite_true,Option.map_some,reduceCtorEq]

theorem escapePoint_exact {p : Frame} {w : Pins} {e : Eqn} (h : escapePoint p = some (w,e))
    (within : names p.1.1 ⊆ p.1.2) (board : Board p.1.2 p.2) :
    e ∈ p.2 ∧ ¬ e.Holds (read w) ∧ value (read w) p.1.1 ≠ 0 := by
  cases pick : escape (p.1.1,p.2) with
  | none => simp [escapePoint,pick] at h
  | some r =>
    have used : r ∈ p.2 := List.mem_of_find?_eq_some pick
    rw [escapePoint,pick,Option.bind_some] at h
    obtain ⟨sample,hit,eq⟩ := Option.map_eq_some_iff.mp h
    have equalW : sample = w := congrArg Prod.fst eq
    have equalE : r = e := congrArg Prod.snd eq
    subst w
    subst e
    have locality : Local p.1.2 [AffineWidthTwo.negate r] := by
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact (board r used).subset
    obtain ⟨off,nz⟩ := witness_exact hit within locality
    exact ⟨used,(AffineWidthTwo.negate_exact ..).mp (off _ (List.mem_singleton_self _)),nz⟩

def extendHull (p : Frame) : Equations :=
  (escapePoint p).elim p.2 (fun w => adjoin ((p.1.2,p.2),w))

theorem extendHull_board {p : Frame} (b : Board p.1.2 p.2) : Board p.1.2 (extendHull p) := by
  unfold extendHull
  cases escapePoint p with
  | none => exact b
  | some _ => exact adjoin_board _

theorem extendHull_shrinks {p : Frame} (scope : names p.1.1 ⊆ p.1.2) (b : Board p.1.2 p.2)
    (openSet : ¬ Closed (p.1.1,p.2)) : (extendHull p).length < p.2.length := by
  unfold extendHull
  cases h : escapePoint p with
  | none => exact (openSet ((escapePoint_none p).mp h)).elim
  | some pair =>
    obtain ⟨w,e⟩ := pair
    exact adjoin_shrinks (escapePoint_exact h scope b).1

theorem extendHull_length {p : Frame} (scope : names p.1.1 ⊆ p.1.2) (b : Board p.1.2 p.2) :
    (extendHull p).length ≤ p.2.length := by
  unfold extendHull
  cases h : escapePoint p with
  | none => exact le_rfl
  | some pair =>
    obtain ⟨w,e⟩ := pair
    exact (adjoin_shrinks (escapePoint_exact h scope b).1).le

theorem extendHull_keeps {p : Frame} (scope : names p.1.1 ⊆ p.1.2) (nd : p.1.2.Nodup)
    (b : Board p.1.2 p.2) {a : Assignment} (on : p.2.Holds a) : (extendHull p).Holds a := by
  unfold extendHull
  cases h : escapePoint p with
  | none => exact on
  | some pair =>
    obtain ⟨w,e⟩ := pair
    obtain ⟨used,miss,_⟩ := escapePoint_exact h scope b
    exact adjoin_keeps nd b used miss on

def Least (ts : Table) (F : Equations) : Prop :=
  ∀ G : Equations, Closed (ts,G) → ∀ a : Assignment, F.Holds a → G.Holds a

theorem extendHull_least {p : Frame} (scope : names p.1.1 ⊆ p.1.2) (nd : p.1.2.Nodup)
    (b : Board p.1.2 p.2) (nonempty : XORSAT.Satisfiable p.2) (least : Least p.1.1 p.2) :
    Least p.1.1 (extendHull p) := by
  intro G closed a on
  cases h : escapePoint p with
  | none => exact least G closed a (by simpa [extendHull,h] using on)
  | some pair =>
    obtain ⟨w,e⟩ := pair
    obtain ⟨hit,miss,nz⟩ := escapePoint_exact h scope b
    obtain ⟨r,ref⟩ := nonempty
    have fit : (adjoin ((p.1.2,p.2),(w,e))).Holds a := by simpa [extendHull,h] using on
    exact adjoin_least nd b hit miss ref (least G closed) (closed _ nz) fit

def seed (p : Names × Pins) : Equations := p.1.map fun v => pin (v,read p.2 v)

theorem seed_board (p : Names × Pins) : Board p.1 (seed p) := by
  intro e he
  obtain ⟨v,used,rfl⟩ := List.mem_map.mp he
  exact List.singleton_sublist.mpr used

theorem seed_holds (p : Names × Pins) : (seed p).Holds (read p.2) := by
  intro e he
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
  exact (AffineClauseVolume.pin_holds ..).mpr rfl

theorem seed_length (p : Names × Pins) : (seed p).length = p.1.length := List.length_map _

theorem seed_least {ts : Table} {p : Names × Pins} (scope : names ts ⊆ p.1)
    (nz : value (read p.2) ts ≠ 0) : Least ts (seed p) := by
  intro G closed a on
  apply closed
  have agree (v : Nat) (hv : v ∈ p.1) : a v = read p.2 v :=
    (AffineClauseVolume.pin_holds ..).mp (on _ (List.mem_map_of_mem hv))
  rwa [value_agree scope agree]

def grow (p : Table × Names) (F : Equations) : Equations :=
  p.2.foldl (fun board _ => extendHull (p,board)) F

private theorem iter_closed {ts : Table} {ns : Names} (scope : names ts ⊆ ns) (nd : ns.Nodup)
    (F : Equations) (board : Board ns F) (work : Names) :
    ¬ Closed (ts,work.foldl (fun b _ => extendHull ((ts,ns),b)) F) →
      (work.foldl (fun b _ => extendHull ((ts,ns),b)) F).length + work.length ≤ F.length := by
  induction work generalizing F with
  | nil => simp
  | cons u us ih =>
    let next := extendHull ((ts,ns),F)
    change ¬ Closed (ts,us.foldl _ next) → (us.foldl _ next).length + (u::us).length ≤ _
    intro openSet
    have before : ¬ Closed (ts,F) := by
      intro h
      have keep : Closed (ts,(u::us).foldl (fun b _ => extendHull ((ts,ns),b)) F) := by
        have retain (ls : Names) (E : Equations) (b : Board ns E) (ha : Closed (ts,E)) :
            Closed (ts,ls.foldl (fun b _ => extendHull ((ts,ns),b)) E) := by
          induction ls generalizing E with
          | nil => exact ha
          | cons _ tail ih =>
            exact ih _ (extendHull_board b) (fun a nz => extendHull_keeps scope nd b (ha a nz))
        exact retain (u::us) F board h
      exact openSet keep
    have smaller := extendHull_shrinks (p := ((ts,ns),F)) scope board before
    have tail := ih next (extendHull_board board) openSet
    change next.length < F.length at smaller
    simp only [List.length_cons]
    omega

private theorem iter_least {ts : Table} {ns : Names} (scope : names ts ⊆ ns) (nd : ns.Nodup)
    (work : Names) (F : Equations) (board : Board ns F) (live : XORSAT.Satisfiable F)
    (least : Least ts F) :
    XORSAT.Satisfiable (work.foldl (fun b _ => extendHull ((ts,ns),b)) F) ∧
      Least ts (work.foldl (fun b _ => extendHull ((ts,ns),b)) F) := by
  induction work generalizing F with
  | nil => exact ⟨live,least⟩
  | cons _ rest ih =>
    have alive : XORSAT.Satisfiable (extendHull ((ts,ns),F)) := by
      obtain ⟨a,ha⟩ := live
      exact ⟨a,extendHull_keeps scope nd board ha⟩
    exact ih _ (extendHull_board board) alive (extendHull_least (p := ((ts,ns),F)) scope nd board live least)

def hull (ts : Table) : Option Equations :=
  let ns := names ts
  (witness ((ts,[]),ns)).map fun w => grow (ts,ns) (seed (ns,w))

theorem hull_none (ts : Table) : hull ts = none ↔ ∀ a : Assignment, value a ts = 0 := by
  classical
  unfold hull
  rw [Option.map_eq_none_iff,witness_none]
  simp [AffineSystem.Holds]

theorem hull_exact {ts : Table} {H : Equations} (found : hull ts = some H) :
    Closed (ts,H) ∧ Least ts H ∧ XORSAT.Satisfiable H := by
  let ns := names ts
  obtain ⟨w,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  have nd : ns.Nodup := XORSAT.nodup_labels _
  obtain ⟨_,nz⟩ := witness_exact hit (fun _ h => h) (by simp [Local])
  have least := seed_least (ts := ts) (p := (ns,w)) (fun _ h => h) nz
  have initial : XORSAT.Satisfiable (seed (ns,w)) := ⟨read w,seed_holds _⟩
  have ⟨live,small⟩ := iter_least (ts := ts) (ns := ns) (fun _ h => h) nd ns (seed (ns,w))
    (seed_board _) initial least
  refine ⟨?_,small,live⟩
  change Closed (ts,grow (ts,ns) (seed (ns,w)))
  by_contra unfinished
  have count := iter_closed (ts := ts) (ns := ns) (fun _ h => h) nd (seed (ns,w)) (seed_board _) ns unfinished
  have room : (grow (ts,ns) (seed (ns,w))).length ≤ 0 := by
    change (grow (ts,ns) (seed (ns,w))).length + ns.length ≤ (seed (ns,w)).length at count
    rw [show (seed (ns,w)).length = ns.length from seed_length (ns,w)] at count
    omega
  have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero room)
  exact unfinished (by simp [empty,Closed,AffineSystem.Holds])

def recognize (ts : Table) : Option Table :=
  match hull ts with
  | none => some []
  | some F =>
    let p := (F,ts)
    if energy (errorTerms p) = 0 then some (replacement (F,anchorWeight p)) else none

theorem recognize_value {ts out : Table} (hit : recognize ts = some out) (a : Assignment) :
    value a out = value a ts := by
  cases h : hull ts with
  | none =>
    have eq : out = [] := by simpa [recognize,h] using hit.symm
    rw [eq,(hull_none _).mp h a]
    rfl
  | some F =>
    by_cases z : energy (errorTerms (F,ts)) = 0
    · have shape : replacement (F,anchorWeight (F,ts)) = out := by simpa [recognize,h,z] using hit
      have law := (error_exact F ts).mp z a
      rw [← shape,law]
      by_cases zero : anchorWeight (F,ts) = 0 <;> simp [replacement,zero,value]
    · simp [recognize,h,z] at hit

theorem recognize_complete {ts : Table} {G : Equations} {w : Int}
    (pointwise : ∀ a, value a ts = value a [(G,w)]) :
    ∃ out, recognize ts = some out := by
  cases h : hull ts with
  | none => exact ⟨[],by simp [recognize,h]⟩
  | some H =>
    have notzero : ¬ ∀ a, value a ts = 0 := fun k => by
      rw [(hull_none ts).mpr k] at h
      contradiction
    have weight : w ≠ 0 := by
      intro z
      exact notzero (fun a => by simp [pointwise,z])
    obtain ⟨closed,least,nonempty⟩ := hull_exact h
    have gs : Closed (ts,G) := by
      intro a nz
      by_contra fail
      exact nz (by simp [pointwise,indicator,fail])
    have same (a : Assignment) : H.Holds a ↔ G.Holds a := by
      refine ⟨least G gs a,?_⟩
      intro on
      apply closed
      simpa [pointwise,indicator,on] using weight
    have law (a : Assignment) : value a ts = value a [(H,w)] := by
      rw [pointwise]
      by_cases inside : H.Holds a
      · simp [indicator,inside,(same a).mp inside]
      · have outside : ¬ G.Holds a := fun g => inside ((same a).mpr g)
        simp [indicator,inside,outside]
    have found := anchorWeight_exact ((XORSAT.solve_eq_true_iff _).mpr nonempty) law
    have zero : energy (errorTerms (H,ts)) = 0 :=
      (error_exact ..).mpr (by simpa only [found] using law)
    exact ⟨replacement (H,w),by simp [recognize,h,zero,found]⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
