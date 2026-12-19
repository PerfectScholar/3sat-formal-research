import ResidualScopeAffineSamples
import ResidualPhaseAffineProjectionNative

/-! Odd sums of rows give a linear presentation of their affine hull. -/
namespace CanonicalResidual.ScopeAffineSamples

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Tables Word)

def positions (t : Table) (test : Word → Bool) : List Nat :=
  (t.2.zipIdx.filter (fun p => test p.1)).map Prod.snd

def weight (t : Table) (test : Word → Bool) (coeff : Nat → Bool) : Bool :=
  ((positions t test).map coeff).sum

def AffineReads (t : Table) (a : Nat → Bool) : Prop :=
  ∃ coeff : Nat → Bool, weight t (fun _ => true) coeff = true ∧
    ∀ v ∈ t.1, weight t (fun w => value t.1 w v) coeff = a v

private theorem positions_nodup (t : Table) (test : Word → Bool) : (positions t test).Nodup :=
  (List.nodup_zipIdx_map_snd t.2).sublist (List.filter_sublist.map _)

private theorem occurs_position {t : Table} {w : Word} {i : Nat} (point : t.2[i]? = some w)
    (test : Word → Bool) : i ∈ positions t test ↔ test w = true := by
  constructor
  · intro used
    obtain ⟨⟨z,j⟩,listed,index⟩ := List.mem_map.mp used
    change j = i at index
    subst j
    obtain ⟨source,accepted⟩ := List.mem_filter.mp listed
    have valueAt := List.mk_mem_zipIdx_iff_getElem?.mp source
    have same := Option.some.inj (valueAt.symm.trans point)
    simpa only [same] using accepted
  · intro h
    exact List.mem_map.mpr ⟨(w,i),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr point,h⟩,rfl⟩

private theorem one_hot (seen : List Nat) (unique : seen.Nodup) (i : Nat) :
    (seen.map (fun j => decide (j = i))).sum = decide (i ∈ seen) := by
  induction seen with
  | nil => rfl
  | cons j rest ih =>
    have sep := List.nodup_cons.mp unique
    by_cases same : j = i
    · subst j
      simp [ih sep.2,sep.1]; rfl
    · simp [ih sep.2,same,Ne.symm same]; rfl

theorem row_affine {t : Table} {w : Word} (used : w ∈ t.2) : AffineReads t (value t.1 w) := by
  obtain ⟨i,point⟩ := List.mem_iff_getElem?.mp used
  have computation (check : Word → Bool) :
      weight t check (fun j => decide (j = i)) = check w := by
    rw [weight,one_hot _ (positions_nodup ..)]
    simp [occurs_position point check]
  exact ⟨_,computation _,fun v _ => computation _⟩

theorem affineReads_congr {t : Table} {a b : Nat → Bool} (same : ∀ v ∈ t.1, a v = b v) :
    AffineReads t a ↔ AffineReads t b := by
  constructor <;> rintro ⟨coeff,odd,bits⟩
  · exact ⟨coeff,odd,fun v hv => (bits v hv).trans (same v hv)⟩
  · exact ⟨coeff,odd,fun v hv => (bits v hv).trans (same v hv).symm⟩

private theorem sum_add (keys : List Nat) (a b : Nat → Bool) :
    (keys.map (fun v => a v + b v)).sum = (keys.map a).sum + (keys.map b).sum := by
  induction keys with
  | nil => simp
  | cons v keys ih => simp only [List.map_cons,List.sum_cons,ih]; abel

theorem affineReads_triple (t : Table) (a b c : Nat → Bool)
    (ha : AffineReads t a) (hb : AffineReads t b) (hc : AffineReads t c) :
    AffineReads t (xorTriple a b c) := by
  obtain ⟨x,oddX,readX⟩ := ha
  obtain ⟨y,oddY,readY⟩ := hb
  obtain ⟨z,oddZ,readZ⟩ := hc
  have addWeight (test : Word → Bool) (p q : Nat → Bool) :
      weight t test (fun v => p v + q v) = weight t test p + weight t test q :=
    sum_add (positions t test) p q
  refine ⟨fun i => (x i + y i) + z i,?_,?_⟩
  · rw [addWeight,addWeight,oddX,oddY,oddZ]
    rfl
  · intro v present
    rw [addWeight,addWeight,readX v present,readY v present,readZ v present]
    simp only [xorTriple,Bool.add_eq_xor]

private theorem transpose (rows : List (Word × Nat)) (test : Word → Bool) (coeff : Nat → Bool) :
    ((rows.filter (fun p => test p.1)).map (fun p => coeff p.2)).sum =
      ((rows.filter (fun p => coeff p.2)).map (fun p => test p.1)).sum := by
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    cases h : test p.1 <;> cases k : coeff p.2 <;> simp [h,k,ih] <;> rfl

private def odd (xs : List (Nat → Bool)) : Bool := (xs.map (fun _ => true)).sum

private def pointSum (xs : List (Nat → Bool)) (v : Nat) : Bool := (xs.map (fun a => a v)).sum

private theorem odd_closed {good : (Nat → Bool) → Prop}
    (closed : ∀ a b c, good a → good b → good c → good (xorTriple a b c))
    (xs : List (Nat → Bool)) (inside : ∀ a ∈ xs, good a) (count : odd xs = true) : good (pointSum xs) := by
  match xs with
  | [] => simp [odd] at count
  | [a] =>
    have mean : pointSum [a] = a := by funext v; simp [pointSum]
    rw [mean]
    exact inside _ List.mem_cons_self
  | a :: b :: tail =>
    have countTail : odd tail = true := by
      change true + (true + odd tail) = true at count
      rwa [← add_assoc,show (true : Bool) + true = 0 from rfl,zero_add] at count
    have rest := odd_closed closed tail (fun c hc => inside c (by simp [hc])) countTail
    have mean : pointSum (a :: b :: tail) = xorTriple a b (pointSum tail) := by
      funext v
      simp [pointSum,xorTriple,← Bool.add_eq_xor,add_assoc]
    rw [mean]
    exact closed _ _ _ (inside _ (by simp)) (inside _ (by simp)) rest
termination_by xs.length

theorem affine_induction {t : Table} {a : Nat → Bool} (h : AffineReads t a)
    {good : (Nat → Bool) → Prop}
    (closed : ∀ x y z, good x → good y → good z → good (xorTriple x y z))
    (agree : ∀ b, (∀ v ∈ t.1, b v = a v) → good b → good a)
    (words : ∀ w ∈ t.2, good (value t.1 w)) : good a := by
  obtain ⟨coeff,parity,coordinates⟩ := h
  let chosen := t.2.zipIdx.filter fun p => coeff p.2
  let points := chosen.map fun p => value t.1 p.1
  have sum_eq (test : Word → Bool) : weight t test coeff = (chosen.map (fun p => test p.1)).sum := by
    rw [weight,positions,List.map_map]
    exact transpose _ _ _
  have oddSet : odd points = true := by
    simpa only [odd,points,List.map_map,Function.comp_def] using (sum_eq (fun _ => true)).symm.trans parity
  have accepted : ∀ point ∈ points, good point := by
    intro point hp
    obtain ⟨⟨w,j⟩,hw,rfl⟩ := List.mem_map.mp hp
    exact words w (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp ((List.mem_filter.mp hw).1)))
  refine agree (pointSum points) ?_ (odd_closed closed points accepted oddSet)
  intro v hv
  have sameValue := (sum_eq (fun w => value t.1 w v)).symm.trans (coordinates v hv)
  simpa only [pointSum,points,List.map_map,Function.comp_def] using sameValue

theorem odd_sum_affine (t : Table) (points : List (Nat → Bool))
    (inside : ∀ a ∈ points, AffineReads t a) (parity : (points.map (fun _ => true)).sum = true) :
    AffineReads t (fun v => (points.map (fun a => a v)).sum) :=
  odd_closed (affineReads_triple t) points inside parity

theorem hull_mono {t u : Table} (same : t.1 = u.1)
    (words : ∀ w ∈ t.2, AffineReads u (value t.1 w)) {a : Nat → Bool} (h : AffineReads t a) :
    AffineReads u a := by
  refine affine_induction h (affineReads_triple u) (fun b agrees => ?_) words
  exact (affineReads_congr (t := u) (a := b) (b := a) (fun v hv => agrees v (same.symm ▸ hv))).mp

theorem equation_transfer {t : Table} {a : Nat → Bool} (h : AffineReads t a)
    (eqn : AffineEquation Nat) (covers : eqn.vars ⊆ t.1)
    (laws : ∀ w ∈ t.2, eqn.Holds (value t.1 w)) : eqn.Holds a := by
  refine affine_induction h ?_ ?_ laws
  · intro x y z hx hy hz
    have known := (isPolymorphism_parity_iff.mp eqn.isPolymorphism_parity) x hx y hy z hz
    have code : xorTriple x y z = x + y + z := by
      funext v
      simp [xorTriple,Bool.add_eq_xor]
    exact code.symm ▸ known
  · intro b same holds
    have reads := List.map_congr_left (fun v hv => same v (covers hv))
    exact (congrArg List.sum reads).symm.trans holds

theorem sampled_hull_exact (t u : Table) (a : Nat → Bool) :
    AffineReads (sample t u) a ↔ AffineReads (ScopePairLift.fuse t u) a := by
  constructor
  · exact hull_mono (t := sample t u) (u := ScopePairLift.fuse t u) rfl
      (fun _ used => row_affine (sample_sub used))
  · exact hull_mono (t := ScopePairLift.fuse t u) (u := sample t u) rfl
      ((affine_checks t u (AffineReads (sample t u))
        (affineReads_triple (sample t u))).mp (fun _ used => row_affine used))

end CanonicalResidual.ScopeAffineSamples
