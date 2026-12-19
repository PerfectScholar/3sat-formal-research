import ResidualSameScopeBinaryBoundarySolve

/-! Join two tables before hiding their joint private variables. The check
enumerates pairs of stored local words and at most eight boundary words. -/
namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 11000
set_option maxHeartbeats 3800000

abbrev On := Names × List Bool
abbrev Pair := Table × Table

def agrees (a b : On) : Bool :=
  a.1.all fun v => !(b.1.contains v) || (value a.1 a.2 v == value b.1 b.2 v)

def supports (ns : Names) (p : Pair) (w : List Bool) : Bool :=
  p.1.2.any fun a => p.2.2.any fun b =>
    let left : On := (p.1.1,a)
    let right : On := (p.2.1,b)
    agrees left right && agrees (ns,w) left && agrees (ns,w) right

def joint (ns : Names) (p : Pair) : Table := (ns,words.filter (supports ns p))

def rest (ts : Tables) (p : Pair) : Tables := Leaf.strip (Leaf.strip ts p.1) p.2

def boundary (rs : Tables) (p : Pair) : Names :=
  (p.1.1 ++ p.2.1).dedup.filter (Boundary.shared rs)

def privateOverlap (rs : Tables) (p : Pair) : Bool :=
  p.1.1.any fun v => p.2.1.contains v && !(Boundary.shared rs v)

def eligible (ts : Tables) (p : Pair) : Bool :=
  (p.1 != p.2) && privateOverlap (rest ts p) p && decide ((boundary (rest ts p) p).length ≤ 3)

def pairs (ts : Tables) : List Pair := ts.flatMap fun l => ts.map fun r => (l,r)

def pick (ts : Tables) : Option Pair := (pairs ts).find? (eligible ts)

def replace (ts : Tables) (p : Pair) : Tables :=
  let rs := rest ts p
  joint (boundary rs p) p :: rs

def advance (ts : Tables) : Tables := (pick ts).elim ts (replace ts)

def reduce (ts : Tables) : Tables := advance^[ts.length] ts

theorem agrees_exact {a b : On} :
    agrees a b = true ↔ ∀ v ∈ a.1,v ∈ b.1 → value a.1 a.2 v = value b.1 b.2 v := by
  simp only [agrees,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  refine forall_congr' fun v => ?_
  by_cases h : v ∈ b.1 <;> simp [h]

private theorem supports_exact {ns : Names} {p : Pair} {w : List Bool} :
    supports ns p w = true ↔ ∃ a ∈ p.1.2,∃ b ∈ p.2.2,
      agrees (p.1.1,a) (p.2.1,b) = true ∧
      agrees (ns,w) (p.1.1,a) = true ∧ agrees (ns,w) (p.2.1,b) = true := by
  simp [supports,List.any_eq_true,Bool.and_eq_true,and_assoc]

theorem joint_exact {ns : Names} (thin : ns.length ≤ 3) (p : Pair) (a : Nat → Bool) :
    Fits (joint ns p) a ↔
      ∃ b : Nat → Bool,(∀ v ∈ ns,b v = a v) ∧ Fits p.1 b ∧ Fits p.2 b := by
  constructor
  · rintro ⟨w,listed,match_⟩
    obtain ⟨l,usedL,r,usedR,both,left,right⟩ := supports_exact.mp (List.mem_filter.mp listed).2
    let b := fun v => if v ∈ p.1.1 then value p.1.1 l v else
      if v ∈ p.2.1 then value p.2.1 r v else a v
    refine ⟨b,?_,⟨l,usedL,fun v hv => by simp [b,hv]⟩,⟨r,usedR,?_⟩⟩
    · intro v used
      by_cases hv : v ∈ p.1.1
      · have eq := ((agrees_exact.mp left) v used hv).symm.trans (match_ v used)
        simpa [b,hv] using eq
      · by_cases onRight : v ∈ p.2.1
        · have eq := ((agrees_exact.mp right) v used onRight).symm.trans (match_ v used)
          simpa [b,hv,onRight] using eq
        · simp [b,hv,onRight]
    · intro v hv
      by_cases seen : v ∈ p.1.1
      · simpa [b,seen] using ((agrees_exact.mp both) v seen hv).symm
      · simp [b,seen,hv]
  · rintro ⟨b,coherent,⟨l,usedL,left⟩,⟨r,usedR,right⟩⟩
    obtain ⟨w,listed,match_⟩ := words_complete ns thin a
    refine ⟨w,List.mem_filter.mpr ⟨listed,supports_exact.mpr ⟨l,usedL,r,usedR,?_,?_,?_⟩⟩,match_⟩
    · exact agrees_exact.mpr (fun v hv seen => (left v hv).trans (right v seen).symm)
    · exact agrees_exact.mpr (fun v hv seen => (match_ v hv).trans ((left v seen).trans (coherent v hv)).symm)
    · exact agrees_exact.mpr (fun v hv seen => (match_ v hv).trans ((right v seen).trans (coherent v hv)).symm)

theorem rest_exact {ts : Tables} {p : Pair} {t : Table} :
    t ∈ rest ts p ↔ t ∈ ts ∧ t ≠ p.1 ∧ t ≠ p.2 := by
  simp [rest,Leaf.strip,List.mem_filter,and_comm]

theorem boundary_exact {rs : Tables} {p : Pair} {v : Nat} :
    v ∈ boundary rs p ↔ (v ∈ p.1.1 ∨ v ∈ p.2.1) ∧ ∃ t ∈ rs,v ∈ t.1 := by
  simp [boundary,Boundary.shared,List.any_eq_true]

theorem replace_lifts {ts : Tables} {p : Pair} (usedL : p.1 ∈ ts) (usedR : p.2 ∈ ts)
    (thin : (boundary (rest ts p) p).length ≤ 3) (a : Nat → Bool) :
    Holds (replace ts p) a ↔
      ∃ b : Nat → Bool,Leaf.Keeps (rest ts p) b a ∧ Holds ts b := by
  constructor
  · intro model
    have fits : Fits (joint (boundary (rest ts p) p) p) a := model _ (by simp [replace])
    obtain ⟨jointModel,side,left,right⟩ := (joint_exact thin p a).mp fits
    let b := fun v => if v ∈ p.1.1 ∨ v ∈ p.2.1 then jointModel v else a v
    have same : Leaf.Keeps (rest ts p) b a := by
      intro t ht v hv
      by_cases inside : v ∈ p.1.1 ∨ v ∈ p.2.1
      · simpa [b,inside] using side v (boundary_exact.mpr ⟨inside,t,ht,hv⟩)
      · simp [b,inside]
    refine ⟨b,same,?_⟩
    intro t ht
    by_cases h₁ : t = p.1
    · subst t
      obtain ⟨w,hw,match_⟩ := left
      exact ⟨w,hw,fun v hv => by simpa [b,hv] using match_ v hv⟩
    · by_cases h₂ : t = p.2
      · subst t
        obtain ⟨w,hw,match_⟩ := right
        exact ⟨w,hw,fun v hv => by simpa [b,hv] using match_ v hv⟩
      · have kept := rest_exact.mpr ⟨ht,h₁,h₂⟩
        obtain ⟨w,hw,match_⟩ := model t (List.mem_cons_of_mem _ kept)
        exact ⟨w,hw,fun v hv => (match_ v hv).trans (same t kept v hv).symm⟩
  · rintro ⟨b,same,model⟩ t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · apply (joint_exact thin p a).mpr
      refine ⟨b,?_,model _ usedL,model _ usedR⟩
      intro v hv
      obtain ⟨_,u,hu,seen⟩ := boundary_exact.mp hv
      exact same u hu v seen
    · obtain ⟨w,hw,match_⟩ := model t (rest_exact.mp tail).1
      exact ⟨w,hw,fun v hv => (match_ v hv).trans (same t tail v hv)⟩

theorem pick_exact {ts : Tables} {p : Pair} (hit : pick ts = some p) :
    p.1 ∈ ts ∧ p.2 ∈ ts ∧ p.1 ≠ p.2 ∧
      privateOverlap (rest ts p) p = true ∧ (boundary (rest ts p) p).length ≤ 3 := by
  have used : p ∈ pairs ts := List.mem_of_find?_eq_some hit
  have selected := List.find?_some (p := eligible ts) hit
  rcases p with ⟨l,r⟩
  have pair : l ∈ ts ∧ r ∈ ts := by simpa [pairs] using used
  simpa [eligible,Bool.and_eq_true,and_assoc,pair.1,pair.2] using selected

theorem advance_sat (ts : Tables) :
    (∃ a : Nat → Bool,Holds (advance ts) a) ↔ ∃ a : Nat → Bool,Holds ts a := by
  cases h : pick ts with
  | none => simp [advance,h]
  | some p =>
    have spec := pick_exact h
    simp only [advance,h,Option.elim_some]
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨b,_,original⟩ := (replace_lifts spec.1 spec.2.1 spec.2.2.2.2 a).mp model
      exact ⟨b,original⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(replace_lifts spec.1 spec.2.1 spec.2.2.2.2 a).mpr ⟨a,fun _ _ _ _ => rfl,model⟩⟩

theorem reduce_sat (ts : Tables) :
    (∃ a : Nat → Bool,Holds (reduce ts) a) ↔ ∃ a : Nat → Bool,Holds ts a := by
  have rounds (n : Nat) : (∃ a : Nat → Bool,Holds (advance^[n] ts) a) ↔ ∃ a : Nat → Bool,Holds ts a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]
  exact rounds ts.length

theorem advance_progress {ts : Tables} {p : Pair} (hit : pick ts = some p) :
    (advance ts).length < ts.length := by
  have spec := pick_exact hit
  have first : (Leaf.strip ts p.1).length < ts.length := by
    apply lt_of_le_of_ne (Leaf.strip_sublist ts p.1).length_le
    intro eq
    have same := (Leaf.strip_sublist ts p.1).eq_of_length eq
    have absent : p.1 ∉ Leaf.strip ts p.1 := by simp [Leaf.strip]
    exact absent (same.symm ▸ spec.1)
  have hr : p.2 ∈ Leaf.strip ts p.1 := List.mem_filter.mpr ⟨spec.2.1,by simpa using spec.2.2.1.symm⟩
  have second : (rest ts p).length < (Leaf.strip ts p.1).length := by
    apply lt_of_le_of_ne (Leaf.strip_sublist (Leaf.strip ts p.1) p.2).length_le
    intro eq
    have same := (Leaf.strip_sublist (Leaf.strip ts p.1) p.2).eq_of_length eq
    have absent : p.2 ∉ rest ts p := by simp [rest,Leaf.strip]
    apply absent
    change p.2 ∈ Leaf.strip (Leaf.strip ts p.1) p.2
    rwa [same]
  simp only [advance,hit,Option.elim_some,replace,List.length_cons]
  omega

theorem reduce_stops (ts : Tables) : pick (reduce ts) = none := by
  have finish (n : Nat) (cur : Tables) (bound : cur.length ≤ n) :
      pick (advance^[n] cur) = none := by
    induction n generalizing cur with
    | zero =>
      change pick cur = none
      cases hit : pick cur with
      | none => rfl
      | some p => have := advance_progress hit; omega
    | succ n ih =>
      cases hit : pick cur with
      | none =>
        have fixed : advance cur = cur := by simp [advance,hit]
        rwa [Function.iterate_fixed fixed]
      | some p =>
        rw [Function.iterate_succ_apply]
        exact ih _ (by have := advance_progress hit; omega)
  exact finish _ _ le_rfl

theorem advance_small {ts : Tables} (small : Small ts) : Small (advance ts) := by
  cases hit : pick ts with
  | none => simpa [advance,hit] using small
  | some p =>
    have thin := (pick_exact hit).2.2.2.2
    simp only [advance,hit,Option.elim_some,replace,Small]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · exact thin
    · exact small t (rest_exact.mp tail).1

theorem reduce_small {ts : Tables} (small : Small ts) : Small (reduce ts) := by
  unfold reduce
  generalize ts.length = n
  induction n with
  | zero => exact small
  | succ n ih => rw [Function.iterate_succ_apply']; exact advance_small ih

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary

