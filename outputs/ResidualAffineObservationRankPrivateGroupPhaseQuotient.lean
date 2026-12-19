import ResidualAffineObservationRankPrivateGroupPhasesNative

/-! One projection of the private affine directions identifies all projected
phase regions. A signature uses only the observations of the clause group. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Quotient

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Bits Covered Satisfiable worlds nonempty_worlds)
open AffineRelativeBasis (holds_append select)
open AffineTriangularPivots (cold_exact)
open PrivateGroupMass (directions locked locked_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Hardness (kernel_xor_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open SameScopeTrim (value)

set_option maxHeartbeats 1700000
set_option maxRecDepth 16200

private theorem directions_exact (F : Equations) (outside : List Nat) (d : Assignment) :
    (directions F outside).Holds d ↔ (homogeneous F).Holds d ∧ ∀ v ∈ outside, d v = false := by
  rw [directions,holds_append,cold_exact,and_comm]
  rfl

private theorem zero_directions (F : Equations) (outside : List Nat) :
    (directions F outside).Holds (fun _ => false) := by
  refine (directions_exact ..).mpr ⟨?_,fun _ _ => rfl⟩
  intro e he
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  simp [AffineEquation.Holds,List.map_const',← Bool.zero_eq_false]

def privateImage (F : Equations) (outside names : List Nat) : Equations :=
  image (directions F outside) names

def rows (F : Equations) (outside names : List Nat) : Equations :=
  select [] (privateImage F outside names)

private theorem privateImage_zero (F : Equations) (outside names : List Nat) :
    (privateImage F outside names).Holds (fun _ => false) :=
  (image_exact ..).mpr ⟨_,zero_directions F outside,fun _ _ => rfl⟩

theorem rows_exact (F : Equations) (outside names : List Nat) (a : Assignment) :
    (rows F outside names).Holds a ↔ (privateImage F outside names).Holds a :=
  AffineRelativeBasis.select_exact [] (privateImage F outside names) a (fun _ h => (List.not_mem_nil h).elim)

theorem rows_support (F : Equations) (outside names : List Nat) :
    ∀ e ∈ rows F outside names, e.vars ⊆ names := by
  intro e he
  have sub := (AffineRelativeBasis.select_sublist [] (privateImage F outside names)).subset he
  exact image_support (directions F outside) names e (List.mem_reverse.mp sub)

theorem rows_homogeneous (F : Equations) (outside names : List Nat) :
    ∀ e ∈ rows F outside names, e.rhs = false := by
  intro e he
  have zero := (rows_exact F outside names _).mpr (privateImage_zero F outside names) e he
  have sum : (e.vars.map fun _ => false).sum = false := by
    induction e.vars with
    | nil => rfl
    | cons _ rest ih => simp only [List.map_cons,List.sum_cons,ih]; rfl
  exact zero.symm.trans sum

theorem rows_length_le (F : Equations) (outside names : List Nat) :
    (rows F outside names).length ≤ names.length := by
  let S := names.toFinset
  let R := privateImage F outside names
  have listed : Covered S R := fun e he v hv =>
    List.mem_toFinset.mpr (image_support (directions F outside) names e he hv)
  have empty : Covered S ([] : Equations) := fun _ h => (List.not_mem_nil h).elim
  have sat : XORSAT.Satisfiable (R ++ ([] : Equations)) := ⟨_,by simpa using privateImage_zero F outside names⟩
  have live := Finset.card_pos.mpr ((nonempty_worlds (DenialRank.covered_append listed empty)).mpr sat)
  have mass := DenialRank.rank_volume empty listed sat
  have full : (worlds S ([] : Equations)).card = 2 ^ S.card := by
    rw [show worlds S ([] : Equations) = Finset.univ by
      classical
      ext a
      simp [AffineClauseVolume.mem_worlds,AffineSystem.Holds]]
    simp [Bits]
  rw [full] at mass
  have bound : 2 ^ (rows F outside names).length ≤ 2 ^ S.card := by
    rw [← mass]
    exact Nat.le_mul_of_pos_right _ live
  have rankBound : (rows F outside names).length ≤ S.card :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp bound
  exact rankBound.trans (List.toFinset_card_le names)

def readRows (R : Equations) (a : Assignment) : List Bool :=
  R.map fun e => (e.vars.map a).sum

def signature (R : Equations) (names : List Nat) (w : List Bool) : List Bool :=
  readRows R (value names w)

theorem signature_length (R : Equations) (names : List Nat) (w : List Bool) :
    (signature R names w).length = R.length := List.length_map _

private theorem reads_congr {R : Equations} {names : List Nat} {a b : Assignment}
    (scope : ∀ e ∈ R, e.vars ⊆ names) (same : ∀ v ∈ names, a v = b v) :
    readRows R a = readRows R b := by
  apply List.map_congr_left
  exact fun e he => congrArg List.sum (List.map_congr_left fun v hv => same v (scope e he hv))

private theorem bool_sum_eq_zero_iff (a b : Bool) : a + b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem reads_diff_exact {R : Equations} (zero : ∀ e ∈ R, e.rhs = false) (a b : Assignment) :
    readRows R a = readRows R b ↔ R.Holds (FlipNormalization.xor a b) := by
  rw [readRows,readRows,List.map_inj_left]
  apply forall₂_congr
  intro e he
  change (e.vars.map a).sum = (e.vars.map b).sum ↔
    (e.vars.map (fun v => a v + b v)).sum = e.rhs
  rw [List.sum_map_add,zero e he,bool_sum_eq_zero_iff]

private theorem private_agrees {ns : List Nat} {a : Assignment} {w : List Bool}
    (read : ns.map a = w) :
    ∀ v ∈ ns, value ns w v = a v := by
  intro v hv
  rw [← read]
  have index := List.idxOf_lt_length_iff.mpr hv
  simp [value,index]

private theorem phase_reads {p : Input} {u : List Bool} {a : Assignment}
    (valid : u.length = (basis p).length) (ha : (phase p u).Holds a) :
    readRows (rows p.1.1 p.1.2 (basis p)) a = signature (rows p.1.1 p.1.2 (basis p)) (basis p) u := by
  have bits := (phasePins_exact valid a).mp ((holds_append ..).mp ha).1
  exact reads_congr (rows_support p.1.1 p.1.2 (basis p)) (fun v hv => (private_agrees bits v hv).symm)

private theorem phase_lives {p : Input} {w : List Bool}
    (live : XORSAT.Satisfiable p.1.1) (size : w.length = (basis p).length) :
    XORSAT.Satisfiable (phase p w) :=
  phase_realizes (q := (p.1.1,p.2)) live p.2.distinctVars size

private theorem xor_at_equal (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem xor_at_swap (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

/-- For models of the same board, the signature agrees precisely when one
can transfer the second model's observations to the first one's exterior. -/
theorem readRows_exact {F : Equations} {outside names : List Nat} {a b : Assignment}
    (ha : F.Holds a) :
    readRows (rows F outside names) a = readRows (rows F outside names) b ↔
      ∃ c : Assignment, F.Holds c ∧
        (∀ v ∈ names, c v = b v) ∧ (∀ v ∈ outside, c v = a v) := by
  rw [reads_diff_exact (rows_homogeneous F outside names),rows_exact]
  constructor
  · intro visible
    obtain ⟨d,hd,reads⟩ := (image_exact ..).mp visible
    obtain ⟨on,quiet⟩ := (directions_exact ..).mp hd
    let c := FlipNormalization.xor a d
    have cModel : F.Holds c := AffineTriangularPivots.xor_board ha fun e he =>
      on ⟨e.vars,false⟩ (List.mem_map_of_mem he)
    refine ⟨c,cModel,fun v hv => ?_,fun v hv => ?_⟩
    · change (a v ^^ d v) = b v
      have eq := reads v hv
      change d v = (a v ^^ b v) at eq
      rw [eq,xor_at_swap]
    · change (a v ^^ d v) = a v
      rw [quiet v hv,Bool.xor_false]
  · rintro ⟨c,hc,known,agree⟩
    let d := FlipNormalization.xor a c
    refine (image_exact ..).mpr ⟨d,(directions_exact ..).mpr ⟨(kernel_xor_exact ha c).mpr hc,?_⟩,?_⟩
    · intro v hv
      exact (xor_at_equal ..).mpr (agree v hv).symm
    · intro v hv
      change (a v ^^ c v) = (a v ^^ b v)
      rw [known v hv]

/-- A single quotient signature replaces every projected-pair overlap test. -/
theorem signature_iff_overlap {p : Input} {u v : List Bool} (live : XORSAT.Satisfiable p.1.1)
    (fitU : u.length = (basis p).length) (fitV : v.length = (basis p).length) :
    signature (rows p.1.1 p.1.2 (basis p)) (basis p) u =
      signature (rows p.1.1 p.1.2 (basis p)) (basis p) v ↔
      XORSAT.Satisfiable (projected p u ++ projected p v) := by
  constructor
  · intro equal
    obtain ⟨a,ha⟩ := phase_lives live fitU
    obtain ⟨b,hb⟩ := phase_lives live fitV
    have baseA := ((holds_append ..).mp ha).2
    have keys := (phase_reads fitU ha).trans (equal.trans (phase_reads fitV hb).symm)
    obtain ⟨c,hc,reads,agree⟩ := (readRows_exact baseA).mp keys
    have phaseC : (phase p v).Holds c := by
      obtain ⟨pins,_⟩ := (holds_append ..).mp hb
      have maps := List.map_congr_left (l := basis p) reads
      have target := (phasePins_exact fitV b).mp pins
      exact (holds_append ..).mpr ⟨(phasePins_exact fitV c).mpr (maps.trans target),hc⟩
    exact ⟨a,(holds_append ..).mpr ⟨(image_exact ..).mpr ⟨a,ha,fun _ _ => rfl⟩,
      (image_exact ..).mpr ⟨c,phaseC,agree⟩⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨hU,hV⟩ := (holds_append ..).mp hx
    obtain ⟨a,ha,onA⟩ := (image_exact ..).mp hU
    obtain ⟨b,hb,onB⟩ := (image_exact ..).mp hV
    have baseA := ((holds_append ..).mp ha).2
    have baseB := ((holds_append ..).mp hb).2
    have same := (readRows_exact (names := basis p) (outside := p.1.2) (b := b) baseA).mpr
      ⟨b,baseB,fun _ _ => rfl,fun v hv => (onB v hv).trans (onA v hv).symm⟩
    exact (phase_reads fitU ha).symm.trans (same.trans (phase_reads fitV hb))

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Quotient

