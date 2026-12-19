import ResidualAffineSharedEliminationSparse
import ResidualPhaseCommonQuotientNative

/-! One reduced coordinate equation per name represents all signed binary affine consequences. -/
namespace CanonicalResidual.SignedAffineStamps

open Cslib.Logic.PL Cslib.Complexity
open XORSAT.Dense (dot)
open AffineSharedElimination (Tape scan replay)
open SignedPropagationSubstitution (signedValue)
open ProjectionWidth.CommonQuotient (rows_eval)

set_option maxHeartbeats 1050000

abbrev Stamp := Nat × XORSAT.Dense.Row
abbrev Stamps := List Stamp

def unit (names : List Nat) (v : Nat) : XORSAT.Dense.Row := ⟨names.map (· == v),false⟩

def stamp (t : Tape) (names : List Nat) (v : Nat) : Stamp := (v,replay t (unit names v))

def certificate (f : XORSAT.System) : Tape × Bool :=
  let data := XORSAT.compile f
  scan data.width data.rows

def stamps (f : XORSAT.System) (t : Tape) : Stamps :=
  (XORSAT.labels f).map (stamp t (XORSAT.labels f))

def analyze (f : XORSAT.System) : Bool × Stamps :=
  let cert := certificate f
  (cert.2,stamps f cert.1)

theorem analyze_live (f : XORSAT.System) : (analyze f).1 = true ↔ XORSAT.Satisfiable f :=
  (AffineSharedElimination.scan_decides (XORSAT.width_compile f)).trans (XORSAT.satisfiable_compile_iff f)

private theorem dot_away (names : List Nat) (v : Nat) (a : Nat → Bool) (off : v ∉ names) :
    dot (unit names v).coeffs (names.map a) = false := by
  induction names with
  | nil => rfl
  | cons w rest ih =>
    have ne : w ≠ v := fun eq => off (eq ▸ List.mem_cons_self)
    have tail := ih (fun h => off (List.mem_cons_of_mem _ h))
    simpa only [unit,List.map_cons,dot,beq_eq_false_iff_ne.mpr ne,
      show (false : Bool) = 0 from rfl,zero_mul,zero_add] using tail

private theorem dot_unit {names : List Nat} (unique : names.Nodup) {v : Nat}
    (seen : v ∈ names) (a : Nat → Bool) : dot (unit names v).coeffs (names.map a) = a v := by
  induction names with
  | nil => contradiction
  | cons w rest ih =>
    obtain ⟨away,nodup⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp seen with rfl | used
    · have zero := dot_away rest v a away
      change (v == v) * a v + dot (unit rest v).coeffs (rest.map a) = a v
      rw [zero]
      simp only [beq_self_eq_true,show (true : Bool) = 1 from rfl,show (false : Bool) = 0 from rfl,
        one_mul,add_zero]
    · have ne : w ≠ v := fun eq => away (eq.symm ▸ used)
      change (w == v) * a w + dot (unit rest v).coeffs (rest.map a) = a v
      simp only [beq_eq_false_iff_ne.mpr ne,show (false : Bool) = 0 from rfl,zero_mul,zero_add,ih nodup used]

theorem stamp_width (f : XORSAT.System) (v : Nat) :
    (stamp (certificate f).1 (XORSAT.labels f) v).2.coeffs.length = (XORSAT.labels f).length :=
  (AffineSharedElimination.replay_width ..).trans (AffineSharedElimination.tape_length ..)

private theorem encoded_value (f : XORSAT.System) {v : Nat} (seen : v ∈ XORSAT.labels f)
    {seed : List Bool} (size : seed.length = (XORSAT.labels f).length)
    {a : Nat → Bool} (lifted : (XORSAT.labels f).map a =
      AffineSharedElimination.lift (certificate f).1 seed) :
    AffineSharedElimination.residual (stamp (certificate f).1 (XORSAT.labels f) v).2 seed = a v := by
  have eq := AffineSharedElimination.replay_exact (XORSAT.width_compile f)
    (q := unit (XORSAT.labels f) v) (List.length_map _) size
  change AffineSharedElimination.residual (stamp (certificate f).1 (XORSAT.labels f) v).2 seed =
    AffineSharedElimination.residual (unit (XORSAT.labels f) v) (AffineSharedElimination.lift (certificate f).1 seed) at eq
  rw [eq,← lifted,AffineSharedElimination.residual]
  change dot (unit (XORSAT.labels f) v).coeffs ((XORSAT.labels f).map a) + false = a v
  rw [dot_unit (XORSAT.nodup_labels f) seen]
  exact add_zero _

theorem stamp_value (f : XORSAT.System) {a : Nat → Bool} (ha : f.Holds a) {v : Nat}
    (seen : v ∈ XORSAT.labels f) :
    AffineSharedElimination.residual (stamp (certificate f).1 (XORSAT.labels f) v).2 ((XORSAT.labels f).map a) = a v := by
  apply encoded_value f seen (List.length_map _)
  exact (AffineSharedElimination.scan_recovers (XORSAT.width_compile f) (List.length_map _)
    ((XORSAT.holds_compile f a).mpr ha)).symm

private theorem realize {names : List Nat} (unique : names.Nodup) {bits : List Bool}
    (size : bits.length = names.length) : ∃ a : Nat → Bool,names.map a = bits := by
  induction names generalizing bits with
  | nil => exact ⟨fun _ => false,(List.length_eq_zero_iff.mp size).symm⟩
  | cons v names ih =>
    cases bits with
    | nil => simp at size
    | cons b bs =>
      obtain ⟨no,rest⟩ := List.nodup_cons.mp unique
      obtain ⟨a,ha⟩ := ih rest (Nat.add_right_cancel size)
      refine ⟨Function.update a v b,?_⟩
      rw [List.map_cons,Function.update_self,← ha]
      exact congrArg (b :: ·) (List.map_congr_left fun w used =>
        Function.update_of_ne (fun eq : w = v => no (eq ▸ used)) b a)

theorem seed_model (f : XORSAT.System) (live : (certificate f).2 = true)
    {seed : List Bool} (size : seed.length = (XORSAT.labels f).length) :
    ∃ a : Nat → Bool, f.Holds a ∧ ∀ v ∈ XORSAT.labels f,
      AffineSharedElimination.residual (stamp (certificate f).1 (XORSAT.labels f) v).2 seed = a v := by
  have tapeSize : (certificate f).1.length = (XORSAT.labels f).length := AffineSharedElimination.tape_length ..
  have model := (AffineSharedElimination.scan_lift_iff (XORSAT.width_compile f) size).mpr live
  obtain ⟨a,ha⟩ := realize (XORSAT.nodup_labels f)
    ((AffineSharedElimination.lift_length (size.trans tapeSize.symm)).trans tapeSize)
  exact ⟨a,(XORSAT.holds_compile f a).mp (ha.symm ▸ model),fun _ hv => encoded_value f hv size ha⟩

private theorem dot_zero (coeffs : List Bool) (n : Nat) :
    dot coeffs (List.replicate n false) = false := by
  induction coeffs generalizing n with
  | nil => rfl
  | cons b rest ih =>
    cases n with
    | zero => rfl
    | succ n => rw [List.replicate_succ,dot,ih]; cases b <;> rfl

private theorem dot_injective {xs ys : List Bool} (size : xs.length = ys.length)
    (same : ∀ bits : List Bool,bits.length = xs.length → dot xs bits = dot ys bits) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp size.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      have len := Nat.add_right_cancel size
      have head := same (true::List.replicate xs.length false) (by simp)
      have eq : x = y := by
        simp only [dot,dot_zero] at head
        simpa only [show (true : Bool) = 1 from rfl,show (false : Bool) = 0 from rfl,
          mul_one,add_zero] using head
      have tail := ih len (fun bits bs => by
        simpa only [dot,show (false : Bool) = 0 from rfl,mul_zero,zero_add] using
          same (false::bits) (by simp [bs]))
      simp only [eq,tail]

theorem charge_eq (x y : Bool) : signedValue y (x != y) = x := by cases x <;> cases y <;> rfl

private theorem charge_of_match : ∀ x y flip : Bool,
    x = signedValue y flip → flip = (x != y) := by decide +kernel

private theorem cancel_match : ∀ u v x y flip : Bool,
    x = signedValue y flip → u + x = signedValue (v + y) flip → u = v := by
  decide +kernel

theorem residual_relation {p q : XORSAT.Dense.Row} (same : p.coeffs = q.coeffs) (seed : List Bool) :
    AffineSharedElimination.residual p seed = signedValue (AffineSharedElimination.residual q seed) (p.rhs != q.rhs) := by
  simp only [AffineSharedElimination.residual,same]
  cases dot q.coeffs seed <;> cases p.rhs <;> cases q.rhs <;> rfl

theorem related_exact (f : XORSAT.System) (live : (certificate f).2 = true)
    {x y : Nat} (hx : x ∈ XORSAT.labels f) (hy : y ∈ XORSAT.labels f) (flip : Bool) :
    (∀ a : Nat → Bool,f.Holds a → a x = signedValue (a y) flip) ↔
      let l := (stamp (certificate f).1 (XORSAT.labels f) x).2
      let r := (stamp (certificate f).1 (XORSAT.labels f) y).2
      l.coeffs = r.coeffs ∧ flip = (l.rhs != r.rhs) := by
  let p := (stamp (certificate f).1 (XORSAT.labels f) x).2
  let q := (stamp (certificate f).1 (XORSAT.labels f) y).2
  change _ ↔ p.coeffs = q.coeffs ∧ flip = (p.rhs != q.rhs)
  constructor
  · intro all
    have onSeeds (bits : List Bool) (size : bits.length = (XORSAT.labels f).length) :
        AffineSharedElimination.residual p bits = signedValue (AffineSharedElimination.residual q bits) flip := by
      obtain ⟨a,ha,eq⟩ := seed_model f live size
      rw [eq x hx,eq y hy]
      exact all a ha
    have zero := onSeeds (List.replicate (XORSAT.labels f).length false) List.length_replicate
    have sign : p.rhs = signedValue q.rhs flip := by
      simp only [AffineSharedElimination.residual,dot_zero] at zero
      simpa only [show (false : Bool) = 0 from rfl,zero_add] using zero
    refine ⟨dot_injective ((stamp_width f x).trans (stamp_width f y).symm) ?_,?_⟩
    · intro bits hbits
      have eq := onSeeds bits (hbits.trans (stamp_width f x))
      exact cancel_match _ _ _ _ _ sign eq
    · exact charge_of_match _ _ _ sign
  · rintro ⟨same,rfl⟩ a ha
    rw [← stamp_value f ha hx,← stamp_value f ha hy]
    exact residual_relation same _

theorem forced_exact (f : XORSAT.System) (live : (certificate f).2 = true)
    {v : Nat} (used : v ∈ XORSAT.labels f) (b : Bool) :
    (∀ a : Nat → Bool,f.Holds a → a v = b) ↔
      let r := (stamp (certificate f).1 (XORSAT.labels f) v).2
      r.coeffs.all (!·) = true ∧ r.rhs = b := by
  let r := (stamp (certificate f).1 (XORSAT.labels f) v).2
  let zero : XORSAT.Dense.Row := ⟨r.coeffs,false⟩
  have sized : r.coeffs.length = (XORSAT.labels f).length := stamp_width f v
  have test : AffineSharedElimination.constantTrue zero = true ↔ r.coeffs.all (!·) = true := by
    simp [zero,AffineSharedElimination.constantTrue]
  change _ ↔ r.coeffs.all (!·) = true ∧ r.rhs = b
  constructor
  · intro all
    have value (bits : List Bool) (size : bits.length = r.coeffs.length) : AffineSharedElimination.residual r bits = b := by
      obtain ⟨a,ha,eq⟩ := seed_model f live (size.trans sized)
      exact (eq v used).trans (all a ha)
    have constant : r.rhs = b := by
      have origin := value (List.replicate r.coeffs.length false) List.length_replicate
      simp only [AffineSharedElimination.residual,dot_zero] at origin
      simpa only [show (false : Bool) = 0 from rfl,zero_add] using origin
    refine ⟨test.mp ((AffineSharedElimination.constantTrue_iff zero).mpr ?_),constant⟩
    intro bits size
    have eq := value bits size
    change dot r.coeffs bits + r.rhs = b at eq
    change dot r.coeffs bits = false
    rw [constant] at eq
    exact add_right_cancel (eq.trans (zero_add b).symm)
  · rintro ⟨zeroed,sign⟩ a ha
    have evaluates := stamp_value f ha used
    have coeff := (AffineSharedElimination.constantTrue_iff zero).mp (test.mpr zeroed)
      ((XORSAT.labels f).map a) ((List.length_map _).trans sized.symm)
    change dot r.coeffs ((XORSAT.labels f).map a) = false at coeff
    rw [← evaluates]
    change dot r.coeffs ((XORSAT.labels f).map a) + r.rhs = b
    rw [coeff,sign]
    exact zero_add _

end CanonicalResidual.SignedAffineStamps

