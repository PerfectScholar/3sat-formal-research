import ResidualAffineCoverLeafSolve
import ResidualAffinePhaseMaskGramHull

/-! Recover a shared affine envelope before reading residual denials. A
denial with one remaining equation contributes its negation to the
candidate survivors, which can absorb even higher-rank denials. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverEnvelope

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append Presents select select_exact select_cap_iff)
open AffineCoverLeaf (Query Denials SAT)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (Table value indicator)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (hull hull_exact hull_none)

set_option maxRecDepth 12000
set_option maxHeartbeats 6100000

abbrev Band := Equations × Equations

def Hits (q : Query) (a : Assignment) : Prop := q.1.Holds a ∧ ∃ d ∈ q.2,d.Holds a

def regions (q : Query) : Table := q.2.map fun d => (d ++ q.1,1)

def envelope (q : Query) : Equations := (hull (regions q)).getD AffineCoverLeaf.bottom

def blockNeg (h d : Equations) : Equations :=
  match select h d with
  | [] => AffineCoverLeaf.bottom
  | [e] => [AffineWidthTwo.negate e]
  | _ => []

def interior (q : Query) (h : Equations) : Equations := h ++ q.2.flatMap (blockNeg h)

def candidate (q : Query) : Band :=
  let h := envelope q
  (h,interior q h)

def crossing (q : Query) (k : Equations) : Bool :=
  q.2.any fun d => XORSAT.solve (d ++ k)

def compress (q : Query) : Option Band :=
  let b := candidate q
  if crossing q b.2 then none else some b

private theorem region_value (f : Equations) (ds : Denials) (a : Assignment) :
    0 ≤ value a (regions (f,ds)) ∧
      (value a (regions (f,ds)) ≠ 0 ↔ Hits (f,ds) a) := by
  classical
  induction ds with
  | nil => simp [regions,value,Hits]
  | cons d ds ih =>
    have next : value a (regions (f,d :: ds)) = indicator (d ++ f) a + value a (regions (f,ds)) := by
      simp [regions,value]
    rw [next]
    have split : Hits (f,d::ds) a ↔ (d ++ f).Holds a ∨ Hits (f,ds) a := by
      constructor
      · rintro ⟨base,e,used,holds⟩
        rcases List.mem_cons.mp used with rfl | later
        · exact Or.inl ((holds_append ..).mpr ⟨holds,base⟩)
        · exact Or.inr ⟨base,e,later,holds⟩
      · rintro (current | ⟨base,e,used,holds⟩)
        · obtain ⟨first,base⟩ := (holds_append ..).mp current
          exact ⟨base,d,List.mem_cons_self,first⟩
        · exact ⟨base,e,List.mem_cons_of_mem _ used,holds⟩
    rw [split]
    by_cases yes : (d ++ f).Holds a
    · simp [indicator,yes]
      omega
    · simpa [indicator,yes] using ih

theorem regions_exact (q : Query) (a : Assignment) : value a (regions q) ≠ 0 ↔ Hits q a :=
  (region_value q.1 q.2 a).2

private theorem bottom_never (a : Assignment) : ¬ AffineCoverLeaf.bottom.Holds a := by
  simp [AffineCoverLeaf.bottom,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

theorem envelope_contains {q : Query} {a : Assignment} (ha : Hits q a) : (envelope q).Holds a := by
  cases answer : hull (regions q) with
  | none => exact ((regions_exact q a).mpr ha ((hull_none _).mp answer a)).elim
  | some h => exact (by simpa [envelope,answer] using (hull_exact answer).1 a ((regions_exact q a).mpr ha))

theorem envelope_least {q : Query} {h : Equations} (guard : ∀ a,Hits q a → h.Holds a) :
    ∀ a,(envelope q).Holds a → h.Holds a := by
  intro a covers
  cases answer : hull (regions q) with
  | none => exact (bottom_never a (by simpa [envelope,answer] using covers)).elim
  | some b =>
    exact (hull_exact answer).2.1 h (fun x nz => guard x ((regions_exact q x).mp nz)) a
      (by simpa [envelope,answer] using covers)

theorem blockNeg_sound {h d : Equations} {a : Assignment} (base : h.Holds a)
    (avoid : ¬ d.Holds a) : (blockNeg h d).Holds a := by
  have spec := select_exact h d a base
  cases picked : select h d with
  | nil =>
    have nil : AffineSystem.Holds ([] : Equations) a := by simp [AffineSystem.Holds]
    exact (avoid (spec.mp (picked.symm ▸ nil))).elim
  | cons e more =>
    cases more with
    | nil =>
      have bad : ¬ e.Holds a := by
        intro fit
        apply avoid
        exact spec.mp (by simp [picked,AffineSystem.Holds,fit])
      simpa [blockNeg,picked,AffineSystem.Holds,AffineWidthTwo.negate_exact] using bad
    | cons next tail => simp [blockNeg,picked,AffineSystem.Holds]

theorem blockNeg_complete {h d : Equations} {a : Assignment} (base : h.Holds a)
    (thin : (select h d).length ≤ 1) (avoid : (blockNeg h d).Holds a) : ¬ d.Holds a := by
  have spec := select_exact h d a base
  cases picked : select h d with
  | nil => exact (bottom_never a (by simpa [blockNeg,picked] using avoid)).elim
  | cons e more =>
    cases more with
    | nil =>
      have off : ¬ e.Holds a := by
        simpa [blockNeg,picked,AffineSystem.Holds,AffineWidthTwo.negate_exact] using avoid
      exact fun fit => off (by simpa [picked,AffineSystem.Holds] using spec.mpr fit)
    | cons next tail => simp [picked] at thin

theorem interior_contains {q : Query} {h : Equations} {a : Assignment} (inside : h.Holds a)
    (clear : ∀ d ∈ q.2,¬ d.Holds a) : (interior q h).Holds a := by
  apply (holds_append ..).mpr
  refine ⟨inside,?_⟩
  intro e he
  obtain ⟨d,used,selected⟩ := List.mem_flatMap.mp he
  exact blockNeg_sound inside (clear d used) e selected

theorem crossing_exact (q : Query) (k : Equations) :
    crossing q k = true ↔ ∃ d ∈ q.2,∃ a : Assignment,d.Holds a ∧ k.Holds a := by
  simp only [crossing,List.any_eq_true,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,holds_append]

theorem compress_exact {q : Query} {b : Band} (hit : compress q = some b) (a : Assignment) :
    Hits q a ↔ b.1.Holds a ∧ ¬ b.2.Holds a := by
  have h : b = candidate q := by
    simp only [compress] at hit
    split at hit
    · contradiction
    · exact (Option.some.inj hit).symm
  subst b
  have no : crossing q (candidate q).2 ≠ true := by
    intro yes
    simp [compress,yes] at hit
  constructor
  · intro hold
    refine ⟨envelope_contains hold,fun inner => ?_⟩
    obtain ⟨_,d,used,excluded⟩ := hold
    exact no ((crossing_exact ..).mpr ⟨d,used,a,excluded,inner⟩)
  · rintro ⟨outer,noInterior⟩
    refine ⟨envelope_least (fun _ hold => hold.1) a outer,?_⟩
    by_contra outside
    push Not at outside
    exact noInterior (interior_contains outer outside)

theorem compress_inherits {q : Query} {b : Band} (hit : compress q = some b) (a : Assignment) :
    (b.2.Holds a → b.1.Holds a) ∧ (b.1.Holds a → q.1.Holds a) := by
  simp only [compress] at hit
  split at hit
  · contradiction
  · have same := Option.some.inj hit
    rw [← same]
    exact ⟨fun on => ((holds_append ..).mp on).1,envelope_least (fun _ on => on.1) a⟩

theorem compress_none (q : Query) :
    compress q = none ↔ ∃ d ∈ q.2,∃ a : Assignment,d.Holds a ∧ (candidate q).2.Holds a := by
  rw [compress,← crossing_exact]
  cases crossing q (candidate q).2 <;> simp

theorem recognizes_common_hyperplanes {q : Query} {h : Equations}
    (contains : ∀ a,Hits q a → h.Holds a)
    (thin : ∀ d ∈ q.2,∃ e : Equations,e.length ≤ 1 ∧ Presents h d e) :
    ∃ b,compress q = some b := by
  cases hit : compress q with
  | some b => exact ⟨b,rfl⟩
  | none =>
    obtain ⟨d,used,a,hitD,hitK⟩ := (compress_none q).mp hit
    have inHull : (envelope q).Holds a := ((holds_append ..).mp hitK).1
    have space : XORSAT.Satisfiable (d ++ envelope q) := ⟨a,(holds_append ..).mpr ⟨hitD,inHull⟩⟩
    obtain ⟨e,size,pres⟩ := thin d used
    have choose : (select (envelope q) d).length ≤ 1 :=
      (select_cap_iff _ _ _ space).mpr ⟨e,size,fun a on => pres a (envelope_least contains a on)⟩
    have impossible : (blockNeg (envelope q) d).Holds a := by
      intro r hr
      exact (((holds_append ..).mp hitK).2) r (List.mem_flatMap.mpr ⟨d,used,hr⟩)
    exact (blockNeg_complete inHull choose impossible hitD).elim

theorem recognizes_common_prefix (f h : Equations) (extras : Equations) :
    ∃ b,compress (f,extras.map fun e => e :: h) = some b := by
  apply recognizes_common_hyperplanes (h := h)
  · rintro a ⟨_,d,used,model⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
    exact fun r hr => model r (List.mem_cons_of_mem _ hr)
  · intro d used
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
    refine ⟨[e],by simp,?_⟩
    intro a on
    change AffineSystem.Holds [e] a ↔ AffineSystem.Holds ([e] ++ h) a
    rw [holds_append,and_iff_left on]

end CanonicalResidual.PhaseJoin.AffineCoverEnvelope

