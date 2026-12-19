import ResidualSignedAffineStampsNative
import ResidualAffineDisjointCover

/-! Reuse coordinate stamps for a block of pins, then reuse that block's pivots for extensions. -/
namespace CanonicalResidual.SharedAffineDenialReplay

open Cslib.Logic.PL Cslib.Complexity
open XORSAT.Dense (Width dot)
open SignedAffineStamps (Stamp Stamps analyze)
open AffineSharedElimination (Tape scan replay)
open PhaseJoin.AffineClauseVolume (deny deny_exact)

set_option maxHeartbeats 850000
attribute [local irreducible] SignedAffineStamps.certificate SignedAffineStamps.stamp

abbrev Book := Nat × (Bool × Stamps)
abbrev Cut := Tape × Bool
private abbrev DenseRow := XORSAT.Dense.Row

def build (f : XORSAT.System) : Book :=
  let ready := analyze f
  (ready.2.length,ready)

def lookup (st : Stamps) (v : Nat) : DenseRow :=
  ((st.find? fun p => p.1 == v).getD (v,⟨[],false⟩)).2

def mapPin (b : Book) (l : Literal Nat) : DenseRow :=
  let row := lookup b.2.2 l.1
  ⟨row.coeffs,row.rhs + !l.2⟩

def pins (b : Book) (r : Clause Nat) : List DenseRow := r.map (mapPin b)

def Covers (f : XORSAT.System) (r : Clause Nat) : Prop :=
  ∀ l ∈ r,l.1 ∈ XORSAT.labels f

def condition (b : Book) (r : Clause Nat) : Cut := scan b.1 (pins b r)

def survives (b : Book) (t : Cut) (r : Clause Nat) : Bool :=
  (b.2.1 && t.2) && XORSAT.Dense.decide ⟨b.1,(pins b r).map (replay t.1)⟩

theorem book_width (f : XORSAT.System) : (build f).1 = (XORSAT.labels f).length := by
  simp [build,analyze,SignedAffineStamps.stamps]

theorem pins_count (b : Book) (r : Clause Nat) : (pins b r).length = r.length :=
  List.length_map _

theorem replay_count (b : Book) (t : Cut) (r : Clause Nat) :
    ((pins b r).map (replay t.1)).length = r.length := by rw [List.length_map,pins_count]

private theorem stamp_lookup (f : XORSAT.System) {v : Nat} (seen : v ∈ XORSAT.labels f) :
    lookup (build f).2.2 v =
      (SignedAffineStamps.stamp (SignedAffineStamps.certificate f).1 (XORSAT.labels f) v).2 := by
  let other := SignedAffineStamps.stamp (SignedAffineStamps.certificate f).1 (XORSAT.labels f)
  have tag (w : Nat) : (other w).1 = w := by simp [other,SignedAffineStamps.stamp]
  have found : ∃ p, ((XORSAT.labels f).map other).find? (fun p => p.1 == v) = some p := by
    cases h : ((XORSAT.labels f).map other).find? (fun p => p.1 == v) with
    | some p => exact ⟨p,rfl⟩
    | none =>
      have no := List.find?_eq_none.mp h (other v) (List.mem_map_of_mem seen)
      simp [tag] at no
  obtain ⟨p,found⟩ := found
  have used := List.mem_of_find?_eq_some found
  have same := beq_iff_eq.mp (List.find?_some (p := fun p : Stamp => p.1 == v) found)
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp used
  rw [tag] at same
  subst w
  simp only [lookup,build,analyze,SignedAffineStamps.stamps]
  change _ = (other v).2
  rw [found,Option.getD_some]

theorem pins_width (f : XORSAT.System) {r : Clause Nat} (cover : Covers f r) :
    Width (build f).1 (pins (build f) r) := by
  intro p used
  obtain ⟨l,seen,rfl⟩ := List.mem_map.mp used
  change (lookup (build f).2.2 l.1).coeffs.length = (build f).1
  rw [stamp_lookup f (cover l seen),book_width]
  exact SignedAffineStamps.stamp_width _ _

private theorem pin_exact (p : DenseRow) (l : Literal Nat) (seed : List Bool) :
    dot p.coeffs seed = p.rhs + !l.2 ↔ AffineSharedElimination.residual p seed = !l.2 := by
  unfold AffineSharedElimination.residual
  generalize dot p.coeffs seed = x
  cases x <;> cases p.rhs <;> cases l.2 <;> decide

theorem pins_exact (f : XORSAT.System) {r : Clause Nat} (cover : Covers f r)
    (seed : List Bool) (a : Nat → Bool)
    (coordinates : ∀ v ∈ XORSAT.labels f,
      AffineSharedElimination.residual
        (SignedAffineStamps.stamp (SignedAffineStamps.certificate f).1 (XORSAT.labels f) v).2 seed = a v) :
    XORSAT.Dense.Holds (pins (build f) r) seed ↔ r.eval a = false := by
  rw [← deny_exact]
  simp only [deny,AffineSystem.Holds,pins,XORSAT.Dense.Holds,List.forall_mem_map]
  apply forall_congr' fun l => imp_congr_right fun seen => ?_
  change dot (lookup (build f).2.2 l.1).coeffs seed =
    (lookup (build f).2.2 l.1).rhs + !l.2 ↔ a l.1 + 0 = !l.2
  rw [pin_exact,stamp_lookup f (cover l seen),coordinates _ (cover l seen),add_zero]

private theorem replay_holds {n : Nat} {sys req : List DenseRow} (w : Width n sys) (q : Width n req)
    {seed : List Bool} (len : seed.length = n) :
    XORSAT.Dense.Holds (req.map (replay (scan n sys).1)) seed ↔
      XORSAT.Dense.Holds req (AffineSharedElimination.lift (scan n sys).1 seed) := by
  simp only [XORSAT.Dense.Holds,List.forall_mem_map]
  apply forall_congr' fun r => imp_congr_right fun used => ?_
  have eq := AffineSharedElimination.replay_exact w (q r used) len
  have zero (p : DenseRow) (bs : List Bool) :
      dot p.coeffs bs = p.rhs ↔ AffineSharedElimination.residual p bs = false := by
    unfold AffineSharedElimination.residual
    cases dot p.coeffs bs <;> cases p.rhs <;> decide
  rw [zero,zero,eq]

theorem survives_dense (f : XORSAT.System) {r q : Clause Nat} (rc : Covers f r) (qc : Covers f q) :
    survives (build f) (condition (build f) r) q = true ↔
      (build f).2.1 = true ∧ XORSAT.Dense.Satisfiable (build f).1 (pins (build f) r ++ pins (build f) q) := by
  let b := build f
  let n := b.1
  let sys := pins b r
  let req := pins b q
  let t := scan n sys
  have ws : Width n sys := pins_width f rc
  have wq : Width n req := pins_width f qc
  have width : Width n (req.map (replay t.1)) := by
    intro p hp
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    exact (AffineSharedElimination.replay_width ..).trans (AffineSharedElimination.tape_length ..)
  change ((b.2.1 && t.2) && XORSAT.Dense.decide ⟨n,req.map (replay t.1)⟩) = true ↔ _
  simp only [Bool.and_eq_true_iff,XORSAT.Dense.decide_eq_true_iff,width,true_and]
  constructor
  · rintro ⟨⟨live,cut⟩,seed,len,valid⟩
    have base := (AffineSharedElimination.scan_lift_iff ws len).mpr cut
    have rest := (replay_holds ws wq len).mp valid
    have tl : t.1.length = n := AffineSharedElimination.tape_length ..
    refine ⟨live,_,(AffineSharedElimination.lift_length (len.trans tl.symm)).trans tl,?_⟩
    simpa only [XORSAT.Dense.Holds,List.forall_mem_append] using And.intro base rest
  · rintro ⟨live,seed,len,all⟩
    have both : XORSAT.Dense.Holds sys seed ∧ XORSAT.Dense.Holds req seed := by
      simpa only [XORSAT.Dense.Holds,List.forall_mem_append] using all
    have recovered := AffineSharedElimination.scan_recovers ws len both.1
    have cut := (AffineSharedElimination.scan_lift_iff ws len).mp (recovered.symm ▸ both.1)
    exact ⟨⟨live,cut⟩,seed,len,(replay_holds ws wq len).mpr (recovered.symm ▸ both.2)⟩

theorem survives_exact (f : XORSAT.System) {r q : Clause Nat} (rc : Covers f r) (qc : Covers f q) :
    survives (build f) (condition (build f) r) q = true ↔
      ∃ a, f.Holds a ∧ r.eval a = false ∧ q.eval a = false := by
  rw [survives_dense f rc qc]
  constructor
  · rintro ⟨live,seed,len,both⟩
    obtain ⟨a,model,coordinates⟩ := SignedAffineStamps.seed_model f live (len.trans (book_width f))
    have pinsBoth : XORSAT.Dense.Holds (pins (build f) r) seed ∧ XORSAT.Dense.Holds (pins (build f) q) seed := by
      simpa only [XORSAT.Dense.Holds,List.forall_mem_append] using both
    exact ⟨a,model,(pins_exact f rc seed a coordinates).mp pinsBoth.1,
      (pins_exact f qc seed a coordinates).mp pinsBoth.2⟩
  · rintro ⟨a,model,first,last⟩
    let seed := (XORSAT.labels f).map a
    have both := And.intro
      ((pins_exact f rc seed a (fun _ h => SignedAffineStamps.stamp_value f model h)).mpr first)
      ((pins_exact f qc seed a (fun _ h => SignedAffineStamps.stamp_value f model h)).mpr last)
    exact ⟨(SignedAffineStamps.analyze_live f).mpr ⟨a,model⟩,seed,
      (List.length_map _).trans (book_width f).symm,by
        simpa only [XORSAT.Dense.Holds,List.forall_mem_append] using both⟩

end CanonicalResidual.SharedAffineDenialReplay
