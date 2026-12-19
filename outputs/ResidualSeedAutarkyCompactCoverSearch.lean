import ResidualSeedAutarkyCompactPairedCover

namespace CanonicalResidual.SeedAutarky.Compact.Paired.CoverSearch

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (rail)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def hits (v : Nat) (r : Clause Nat) : Bool :=
  r.any fun l => l.1 == rail (v,true) || l.1 == rail (v,false)

def admits (g : CNF Nat) (r : Clause Nat) (v : Nat) : Bool :=
  g.contains (mutex v) && hits v r

def choices (g : CNF Nat) (r : Clause Nat) : List Nat :=
  ((r.map (decode ∘ Prod.fst)).filter (admits g r)).dedup

def wideRows (g : CNF Nat) : CNF Nat := g.filter fun r => decide (2 < r.length)

def remaining (v : Nat) (pending : CNF Nat) : CNF Nat :=
  pending.filter fun r => !hits v r

/-- A feasible cut uses only mutually exclusive rail pairs from the original frame. -/
def Covers (g pending : CNF Nat) (cut : List Nat) : Prop :=
  (∀ v ∈ cut, mutex v ∈ g) ∧ ∀ r ∈ pending, ∃ v ∈ cut, hits v r = true

/-- Search only the uncovered rows. Conditioning takes place after a cut is found. -/
def search (g : CNF Nat) : Nat → CNF Nat → Option (List Nat)
  | _, [] => some []
  | 0, _ :: _ => none
  | k+1, r :: rs =>
    (choices g r).findSome? fun v => (search g k (remaining v (r :: rs))).map (v :: ·)

def least (g p : CNF Nat) : Nat → Option (List Nat)
  | 0 => search g 0 p
  | k+1 => (least g p k).orElse fun _ => search g (k+1) p

theorem hits_exact {v : Nat} {r : Clause Nat} :
    hits v r = true ↔ ∃ l ∈ r, l.1 = rail (v,true) ∨ l.1 = rail (v,false) := by
  simp [hits,List.any_eq_true,Bool.or_eq_true]

theorem choices_exact {g : CNF Nat} {r : Clause Nat} {v : Nat} :
    v ∈ choices g r ↔ mutex v ∈ g ∧ hits v r = true := by
  rw [choices,List.mem_dedup]
  constructor
  · intro found
    exact ⟨List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp found).2).1,
      (Bool.and_eq_true_iff.mp (List.mem_filter.mp found).2).2⟩
  · rintro ⟨legal,seen⟩
    obtain ⟨l,hl,side⟩ := hits_exact.mp seen
    have same : decode l.1 = v := by
      rcases side with eq | eq <;> rw [eq,decode_rail]
    exact List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨l,hl,same⟩,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr legal,seen⟩⟩

theorem choices_le {g : CNF Nat} {r : Clause Nat} : (choices g r).length ≤ r.length := by
  exact (List.dedup_sublist _).length_le.trans
    ((List.length_filter_le ..).trans (List.length_map ..).le)

theorem search_sound {g p : CNF Nat} {k : Nat} {cut : List Nat} (hit : search g k p = some cut) :
    Covers g p cut ∧ cut.length ≤ k := by
  induction k generalizing p cut with
  | zero =>
    cases p with
    | nil =>
      cases hit
      simp [Covers]
    | cons r rs => contradiction
  | succ k ih =>
    cases p with
    | nil =>
      cases hit
      simp [Covers]
    | cons r rs =>
      change ((choices g r).findSome? fun v =>
        (search g k (remaining v (r :: rs))).map (v :: ·)) = some cut at hit
      obtain ⟨v,hv,stepHit⟩ := List.exists_of_findSome?_eq_some hit
      cases recursive : search g k (remaining v (r :: rs)) with
      | none => simp [recursive] at stepHit
      | some tail =>
        rw [recursive,Option.map_some] at stepHit
        cases stepHit
        obtain ⟨valid,small⟩ := ih recursive
        have allowed := choices_exact.mp hv
        refine ⟨⟨?_,?_⟩,Nat.succ_le_succ small⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | later
          · exact allowed.1
          · exact valid.1 w later
        · intro q hq
          cases covered : hits v q with
          | true => exact ⟨v,List.mem_cons_self,covered⟩
          | false =>
            obtain ⟨w,hw,yes⟩ := valid.2 q (List.mem_filter.mpr ⟨hq,by simp [covered]⟩)
            exact ⟨w,List.mem_cons_of_mem _ hw,yes⟩

theorem search_complete {g p : CNF Nat} {k : Nat} {cut : List Nat}
    (valid : Covers g p cut) (small : cut.length ≤ k) : (search g k p).isSome = true := by
  induction k generalizing p cut with
  | zero =>
    cases p with
    | nil => rfl
    | cons r rs =>
      have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
      obtain ⟨v,hv,_⟩ := valid.2 r List.mem_cons_self
      simp [empty] at hv
  | succ k ih =>
    cases p with
    | nil => rfl
    | cons r rs =>
      obtain ⟨v,hv,coversFirst⟩ := valid.2 r List.mem_cons_self
      have picked := choices_exact.mpr ⟨valid.1 v hv,coversFirst⟩
      have shrinks : (cut.erase v).length ≤ k := by
        rw [List.length_erase_of_mem hv]
        omega
      have later : Covers g (remaining v (r :: rs)) (cut.erase v) := by
        refine ⟨fun w hw => valid.1 w ((List.erase_sublist (a := v)).subset hw),?_⟩
        intro q hq
        obtain ⟨source,unhit⟩ := List.mem_filter.mp hq
        obtain ⟨w,hw,yes⟩ := valid.2 q source
        have apart : w ≠ v := by
          intro eq
          subst w
          simp [yes] at unhit
        exact ⟨w,(List.mem_erase_of_ne apart).mpr hw,yes⟩
      have hit := ih later shrinks
      cases answer : search g (k+1) (r :: rs) with
      | some _ => rfl
      | none =>
        change ((choices g r).findSome? fun w =>
          (search g k (remaining w (r :: rs))).map (w :: ·)) = none at answer
        have skipped := List.findSome?_eq_none_iff.mp answer v picked
        cases checked : search g k (remaining v (r :: rs)) <;> simp [checked] at hit skipped

theorem least_sound {g p : CNF Nat} {k : Nat} {cut : List Nat} (hit : least g p k = some cut) :
    Covers g p cut ∧ cut.length ≤ k := by
  induction k with
  | zero => exact search_sound hit
  | succ k ih =>
    cases prior : least g p k with
    | none => exact search_sound (by simpa only [least,prior,Option.orElse_none] using hit)
    | some c =>
      have same : c = cut := by simpa only [least,prior,Option.orElse_some,Option.some.injEq] using hit
      have earlier := ih (same ▸ prior)
      exact ⟨earlier.1,earlier.2.trans (Nat.le_succ _)⟩

theorem least_complete {g p : CNF Nat} {k : Nat} {cut : List Nat}
    (valid : Covers g p cut) (small : cut.length ≤ k) : (least g p k).isSome = true := by
  cases k with
  | zero => exact search_complete valid small
  | succ k =>
    cases prior : least g p k with
    | none => simpa only [least,prior,Option.orElse_none] using search_complete valid small
    | some c => simp only [least,prior,Option.orElse_some,Option.isSome_some]

theorem least_minimal {g p : CNF Nat} {k : Nat} {cut : List Nat} (hit : least g p k = some cut)
    {other : List Nat} (valid : Covers g p other) : cut.length ≤ other.length := by
  induction k with
  | zero => exact (least_sound hit).2.trans (Nat.zero_le _)
  | succ k ih =>
    cases prior : least g p k with
    | some c =>
      have same : c = cut := by simpa only [least,prior,Option.orElse_some,Option.some.injEq] using hit
      exact ih (same ▸ prior)
    | none =>
      by_contra! bigger
      have feasible := least_complete (k := k) valid (by have := (least_sound hit).2; omega)
      simp [prior] at feasible

theorem covers_pins {g : CNF Nat} {cut : List Nat} (width : ∀ r ∈ g, r.length ≤ 3)
    (valid : Covers g (wideRows g) cut) : GuardAnchorChain.covers (g,coverPins cut) = true := by
  simp only [GuardAnchorChain.covers,List.all_eq_true,GuardFactor.short,GuardAnchorChain.hit,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.contains_iff_mem]
  intro r hr
  by_cases small : r.length ≤ 2
  · exact Or.inl small
  · obtain ⟨v,hv,yes⟩ := valid.2 r (List.mem_filter.mpr ⟨hr,decide_eq_true (by omega)⟩)
    obtain ⟨l,hl,side⟩ := hits_exact.mp yes
    have rails (b : Bool) : rail (v,b) ∈ (coverPins cut).map Prod.fst := by
      apply List.mem_map.mpr
      refine ⟨(rail (v,b),false),List.mem_flatMap.mpr ⟨v,hv,?_⟩,rfl⟩
      cases b <;> simp [pins]
    exact Or.inr ⟨width r hr,l,hl,side.elim (fun h => h.symm ▸ rails true) (fun h => h.symm ▸ rails false)⟩

def widthThree (g : CNF Nat) : Bool := g.all fun r => decide (r.length ≤ 3)

def plan (cap : Nat) (g : CNF Nat) : Option (List (CNF Nat)) :=
  if ClauseMinimum.narrow g then some [g]
  else if widthThree g then (least g (wideRows g) cap).map (coverSlices g)
  else none

theorem plan_exact {cap : Nat} {g : CNF Nat} {bs : List (CNF Nat)} (hit : plan cap g = some bs) :
    (∀ h ∈ bs, ClauseMinimum.narrow h = true) ∧
    ∀ c : Nat → Bool, g.eval c = true ↔ ∃ h ∈ bs, h.eval c = true := by
  unfold plan at hit
  split at hit
  next small => cases hit; exact ⟨by simpa using small,by simp⟩
  next _ =>
    split at hit
    next width =>
      cases selected : least g (wideRows g) cap with
      | none => simp [selected] at hit
      | some cut =>
        have valid := (least_sound selected).1
        have three : ∀ r ∈ g,r.length ≤ 3 := by simpa [widthThree,List.all_eq_true] using width
        rw [selected,Option.map_some] at hit
        cases hit
        exact coverSlices_exact valid.1 (covers_pins three valid)
    · contradiction

theorem plan_table_bound {cap : Nat} {g : CNF Nat} {bs : List (CNF Nat)} (hit : plan cap g = some bs) :
    bs.length ≤ 3^cap := by
  unfold plan at hit
  split at hit
  · cases hit
    exact Nat.one_le_pow _ _ (by decide)
  · split at hit
    · cases h : least g (wideRows g) cap with
      | none => simp [h] at hit
      | some cut =>
        rw [h,Option.map_some] at hit
        cases hit
        rw [coverSlices_length]
        exact Nat.pow_le_pow_right (by decide) (least_sound h).2
    · contradiction

theorem plan_extends_paired {g : CNF Nat} {old : List (CNF Nat)} {cap : Nat}
    (enough : 1 ≤ cap) (used : Paired.plan g = some old) : ∃ bs, plan cap g = some bs := by
  by_cases binary : ClauseMinimum.narrow g = true
  · exact ⟨[g],by simp [plan,binary]⟩
  · have found : ∃ v, pivot g = some v := by
      cases h : pivot g with
      | some v => exact ⟨v,rfl⟩
      | none => simp [Paired.plan,binary,h] at used
    obtain ⟨v,hv⟩ := found
    have yes : approved g v = true := List.find?_some hv
    have shape : ∀ r ∈ g, r.length ≤ 2 ∨ r.length ≤ 3 ∧ hits v r = true := by
      simpa [GuardAnchorChain.covers,GuardAnchorChain.hit,GuardFactor.short,pins,hits_exact,
        List.all_eq_true,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true] using (Bool.and_eq_true_iff.mp yes).2
    have width : widthThree g = true := List.all_eq_true.mpr (fun r hr => decide_eq_true
      ((shape r hr).elim (fun hl => hl.trans (by decide)) And.left))
    have valid : Covers g (wideRows g) [v] := by
      refine ⟨?_,?_⟩
      · intro u hu
        rw [List.mem_singleton.mp hu]
        exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp yes).1
      · intro r hr
        have ⟨inG,long⟩ := List.mem_filter.mp hr
        exact ⟨v,List.mem_cons_self,((shape r inG).resolve_left
          (Nat.not_le_of_gt (of_decide_eq_true long))).2⟩
    have possibleCut := least_complete (k := cap) valid enough
    cases pick : least g (wideRows g) cap with
    | none => simp [pick] at possibleCut
    | some cut => exact ⟨coverSlices g cut,by simp [plan,binary,width,pick]⟩

#print axioms choices_exact
#print axioms choices_le
#print axioms search_sound
#print axioms search_complete
#print axioms least_minimal
#print axioms plan_exact
#print axioms plan_table_bound
#print axioms plan_extends_paired

end CanonicalResidual.SeedAutarky.Compact.Paired.CoverSearch
