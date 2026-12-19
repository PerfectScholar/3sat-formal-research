import ResidualAffinePhaseMaskCollectiveDenialGeometry
import ResidualSignedAffineStamps

/-! Canonical signed keys identify complementary one-dimensional denials before pair verification. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (deny deny_exact)
open AffineRelativeBasis (holds_append)
open SharedAffineDenialReplay (Book build mapPin)
open SignedPropagationSubstitution (signedValue)

abbrev Key := XORSAT.Dense.Row
abbrev Tag := Bool × Option Key

private theorem lookup_stamp (F : Equations) {v : Nat} (seen : v ∈ XORSAT.labels F) :
    SharedAffineDenialReplay.lookup (build F).2.2 v =
      (SignedAffineStamps.stamp (SignedAffineStamps.certificate F).1 (XORSAT.labels F) v).2 := by
  let stamp := SignedAffineStamps.stamp (SignedAffineStamps.certificate F).1 (XORSAT.labels F)
  have tag (w : Nat) : (stamp w).1 = w := rfl
  have search : ∃ p, ((XORSAT.labels F).map stamp).find? (fun p => p.1 == v) = some p := by
    cases h : ((XORSAT.labels F).map stamp).find? (fun p => p.1 == v) with
    | some p => exact ⟨p,rfl⟩
    | none =>
      have absent := List.find?_eq_none.mp h (stamp v) (List.mem_map_of_mem seen)
      simp [tag] at absent
  obtain ⟨p,hit⟩ := search
  have hb := List.mem_of_find?_eq_some hit
  have same := beq_iff_eq.mp (List.find?_some (p := fun p : SignedAffineStamps.Stamp => p.1 == v) hit)
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
  rw [tag] at same
  subst w
  unfold SharedAffineDenialReplay.lookup
  change ((((XORSAT.labels F).map stamp).find? (fun p => p.1 == v)).getD (v,⟨[],false⟩)).2 = (stamp v).2
  rw [hit,Option.getD_some]

def opposed (p : Key × Key) : Bool := (p.1.coeffs == p.2.coeffs) && (p.1.rhs != p.2.rhs)

private theorem sign_test (x y b c : Bool) :
    ((x + !b) != (y + !c)) = true ↔ (b == c) = (x != y) := by
  cases x <;> cases y <;> cases b <;> cases c <;> decide

private theorem lit_relation (x y b c : Bool) :
    ((x == b) = !(y == c)) ↔ x = signedValue y (b == c) := by
  cases x <;> cases y <;> cases b <;> cases c <;> decide

theorem opposed_exact {F : Equations} {l r : Literal Nat}
    (live : (build F).2.1 = true) (hl : l.1 ∈ XORSAT.labels F) (hr : r.1 ∈ XORSAT.labels F) :
    opposed (mapPin (build F) l,mapPin (build F) r) = true ↔
      ∀ a : Assignment, F.Holds a → l.eval a = !(r.eval a) := by
  have relation := SignedAffineStamps.related_exact F live hl hr (l.2 == r.2)
  have changeLit : (∀ a : Assignment, F.Holds a → l.eval a = !(r.eval a)) ↔
      ∀ a : Assignment, F.Holds a → a l.1 = signedValue (a r.1) (l.2 == r.2) :=
    ⟨fun h a on => (lit_relation ..).mp (h a on),fun h a on => (lit_relation ..).mpr (h a on)⟩
  rw [changeLit,relation]
  simp only [opposed,mapPin,lookup_stamp F hl,lookup_stamp F hr,Bool.and_eq_true,beq_iff_eq,sign_test]

def classify (p : Book × Row) : Tag :=
  match MinimumClause.trim p with
  | some [] => (true,none)
  | some [l] => (false,some (mapPin p.1 l))
  | _ => (false,none)

private theorem full_tag {p : Book × Row} : (classify p).1 = true ↔ MinimumClause.trim p = some [] := by
  unfold classify
  split <;> simp_all

private theorem half_tag {p : Book × Row} {key : Key} :
    (classify p).2 = some key ↔ ∃ l : Literal Nat, MinimumClause.trim p = some [l] ∧ key = mapPin p.1 l := by
  cases cut : MinimumClause.trim p with
  | none => simp [classify,cut]
  | some rows =>
    cases rows with
    | nil => simp [classify,cut]
    | cons l rest =>
      cases rest with
      | nil =>
        simp only [classify,cut,Option.some.injEq,List.cons.injEq,and_true,eq_comm]
        exact ⟨fun same => ⟨l,rfl,same⟩,fun ⟨_,rfl,same⟩ => same⟩
      | cons r tail => simp [classify,cut]

private theorem full_trim {F : Equations} {c : Row} (live : XORSAT.Satisfiable F)
    (names : SharedAffineDenialReplay.Covers F c) :
    MinimumClause.trim (build F,c) = some [] ↔ Whole F c := by
  constructor
  · intro hit a on
    have value := MinimumClause.trim_exact names on
    simpa [hit,Clause.eval_nil] using value.symm
  · intro full
    obtain ⟨a,on⟩ := live
    have yes : MinimumClause.live (build F) c = true :=
      (MinimumClause.live_exact names).mpr ⟨a,(holds_append ..).mpr ⟨(deny_exact ..).mpr (full a on),on⟩⟩
    let t := (MinimumClause.selected (build F) c).reverse
    have hit : MinimumClause.trim (build F,c) = some t := by rw [MinimumClause.trim,ite_eq_left yes]
    have size : t.length ≤ 0 := MinimumClause.trim_minimum (alternative := []) names hit (fun a ha => by simp [full a ha])
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)] at hit
    exact hit

private theorem trim_literal {F : Equations} {c : Row} {l : Literal Nat}
    (names : SharedAffineDenialReplay.Covers F c) (hit : MinimumClause.trim (build F,c) = some [l]) :
    l.1 ∈ XORSAT.labels F ∧ ∀ a : Assignment, F.Holds a → l.eval a = c.eval a := by
  have inRow := (MinimumClause.trim_sublist hit).subset (List.mem_cons_self : l ∈ [l])
  refine ⟨names l inRow,fun a on => ?_⟩
  simpa [hit,Clause.eval_cons,Clause.eval_nil,Bool.or_false] using MinimumClause.trim_exact names on

def keyCollision (xs : List Key) : Bool := xs.any fun x => xs.any fun y => opposed (x,y)

def readTags (xs : List Tag) : Bool :=
  xs.any Prod.fst || keyCollision (xs.filterMap Prod.snd)

def detects (p : Book × CNF Nat) : Bool :=
  if p.1.2.1 then readTags (p.2.map fun c => classify (p.1,c)) else true

def HasCover (F : Equations) (f : CNF Nat) : Prop :=
  ¬ XORSAT.Satisfiable F ∨ (∃ c ∈ f, Whole F c) ∨ ∃ c ∈ f, ∃ d ∈ f, CoverTwo F c d

theorem hasCover_mono {F : Equations} {f g : CNF Nat} (smaller : f ⊆ g) :
    HasCover F f → HasCover F g := by
  rintro (dead | single | pair)
  · exact Or.inl dead
  · obtain ⟨c,hc,one⟩ := single
    exact Or.inr (Or.inl ⟨c,smaller hc,one⟩)
  · obtain ⟨c,hc,d,hd,two⟩ := pair
    exact Or.inr (Or.inr ⟨c,smaller hc,d,smaller hd,two⟩)

private theorem key_mem {b : Book} {f : CNF Nat} {key : Key} :
    key ∈ (f.map (fun c => classify (b,c))).filterMap Prod.snd ↔
      ∃ c ∈ f, ∃ l : Literal Nat, MinimumClause.trim (b,c) = some [l] ∧ key = mapPin b l := by
  rw [List.filterMap_map,List.mem_filterMap]
  exact exists_congr (fun c => and_congr_right' half_tag)

theorem detects_exact {F : Equations} {f : CNF Nat} (names : ∀ r ∈ f, SharedAffineDenialReplay.Covers F r) :
    detects (build F,f) = true ↔ HasCover F f := by
  by_cases live : XORSAT.Satisfiable F
  · have good : (build F).2.1 = true := (SignedAffineStamps.analyze_live F).mpr live
    simp only [detects,good,ite_true,readTags,Bool.or_eq_true,keyCollision,List.any_eq_true,List.any_map,
      Function.comp_apply,HasCover,live,not_true_eq_false,false_or]
    constructor
    · rintro (one | pair)
      · obtain ⟨c,hc,hit⟩ := one
        exact Or.inl ⟨c,hc,(full_trim live (names c hc)).mp (full_tag.mp hit)⟩
      · obtain ⟨k,hk,t,ht,opp⟩ := pair
        obtain ⟨c,hc,l,lit,eq⟩ := key_mem.mp hk
        obtain ⟨d,hd,r,rit,eq'⟩ := key_mem.mp ht
        obtain ⟨namedL,readsL⟩ := trim_literal (names c hc) lit
        obtain ⟨namedR,readsR⟩ := trim_literal (names d hd) rit
        have swap := (opposed_exact good namedL namedR).mp (by simpa [eq,eq'] using opp)
        refine Or.inr ⟨c,hc,d,hd,fun a on => ?_⟩
        have eq : c.eval a = !(d.eval a) := by simpa [readsL a on,readsR a on] using swap a on
        cases verdict : d.eval a with
        | false => exact Or.inr rfl
        | true => exact Or.inl (by simpa [verdict] using eq)
    · rintro (⟨c,hc,full⟩ | ⟨c,hc,d,hd,two⟩)
      · exact Or.inl ⟨c,hc,full_tag.mpr ((full_trim live (names c hc)).mpr full)⟩
      · by_cases one : Whole F c
        · exact Or.inl ⟨c,hc,full_tag.mpr ((full_trim live (names c hc)).mpr one)⟩
        by_cases other : Whole F d
        · exact Or.inl ⟨d,hd,full_tag.mpr ((full_trim live (names d hd)).mpr other)⟩
        have halves := halves_of_cover two one other
        obtain ⟨l,lit⟩ := trim_singleton_of_half (names c hc) halves.1
        obtain ⟨r,rit⟩ := trim_singleton_of_half (names d hd) halves.2
        obtain ⟨namedL,readsL⟩ := trim_literal (names c hc) lit
        obtain ⟨namedR,readsR⟩ := trim_literal (names d hd) rit
        have opp := (opposed_exact good namedL namedR).mpr
          (fun a on => (readsL a on).trans ((complementary_of_cover two one other a on).trans (congrArg Bool.not (readsR a on).symm)))
        exact Or.inr ⟨_,key_mem.mpr ⟨c,hc,l,lit,rfl⟩,_,key_mem.mpr ⟨d,hd,r,rit,rfl⟩,opp⟩
  · have dead : ¬ (build F).2.1 = true := fun h => live ((SignedAffineStamps.analyze_live F).mp h)
    simp [detects,HasCover,dead,live]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial
