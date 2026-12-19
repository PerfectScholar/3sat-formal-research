import ResidualHornPairLinearBarrier
import ResidualSharedAffineBinaryProbe

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.EmptyAffine

open Cslib.Logic.PL Cslib.Complexity
open GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open DistinctSupports (support support_mono support_triple card_pair)
open PhaseJoin.AffineClauseLearning (pin)
open PhaseJoin.AffineClauseVolume (pin_holds)

set_option maxHeartbeats 850000
set_option maxRecDepth 3200

attribute [local irreducible] XORSAT.solve TwoSAT.solve GuardImplicationTable.build
  ProjectedPins.Shared.check AffineFrameConsequences.hull prepared

private theorem covering_row_eq {f : CNF Nat} {r q : Clause Nat}
    (linear : HornPair.LinearThree f) (used : r ∈ f)
    (same : support q = support r) (covered : AffineCertificate.covers f q = true) :
    r ⊆ q := by
  obtain ⟨d,hd,contains⟩ := List.any_eq_true.mp covered
  have sub : d ⊆ q := fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp contains l hl)
  have named : support d ⊆ support r := same ▸ support_mono sub
  have eq : d = r := by
    by_contra apart
    have bound := linear.2 d hd r used apart
    rw [Finset.inter_eq_left.mpr named, (linear.1 d hd).2] at bound
    omega
  simpa only [eq] using sub

theorem extract_empty_of_linear {f : CNF Nat} (linear : HornPair.LinearThree f) :
    AffineCertificate.extract f = [] := by
  rw [AffineCertificate.extract]
  suffices f.filter (AffineCertificate.eligible f) = [] by simp [this]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r present
  obtain ⟨used,pass⟩ := List.mem_filter.mp present
  obtain ⟨width,size⟩ := linear.1 r used
  obtain ⟨⟨x,sx⟩,⟨y,sy⟩,⟨z,sz⟩,rfl⟩ := List.length_eq_three.mp width
  have hyx : y ≠ x := by
    intro eq
    subst y
    rw [support_triple,Finset.insert_idem] at size
    have := card_pair x z
    omega
  have hyz : y ≠ z := by
    intro eq
    subst z
    rw [support_triple,Finset.insert_eq_of_mem (Finset.mem_singleton_self y)] at size
    have := card_pair x y
    omega
  let b := Bool.xor (Bool.xor sx sy) sz
  let q₀ : Clause Nat := [(x,true),(y,true),(z,b)]
  let q₁ : Clause Nat := [(x,true),(y,false),(z,!b)]
  have both := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2
  have first := covering_row_eq linear used
    (q := q₀) (by simp [q₀,support_triple])
    (both q₀ (by simp [q₀,b,AffineCertificate.gateAt,AffineCertificate.rows]))
  have second := covering_row_eq linear used
    (q := q₁) (by simp [q₁,support_triple])
    (both q₁ (by simp [q₁,b,AffineCertificate.gateAt,AffineCertificate.rows]))
  have a : (y,sy) ∈ q₀ := first (by simp)
  have c : (y,sy) ∈ q₁ := second (by simp)
  simp [q₀,q₁,hyx,hyz] at a c
  exact Bool.noConfusion (a.symm.trans c)

/-- On a satisfiable binary frame, the entailed affine equations fix exactly the same single literals. -/
theorem hull_live_eq {p : CNF Nat} (thin : Thin p) (sat : p.Satisfiable)
    (l : Literal Nat) :
    AffineFeedback.live (AffineFrameConsequences.hull p) l =
      ProjectedPins.Shared.check (build p) [l] := by
  apply Bool.eq_iff_iff.mpr
  rw [AffineFeedback.live_exact,GuardedPrivateEnvelope.pins_exact thin]
  simp only [List.mem_singleton,forall_eq]
  constructor
  · rintro ⟨a,holds,value⟩
    by_contra impossible
    by_cases used : l.1 ∈ p.vars
    · have entailed : ∀ w, p.eval w = true → (pin (l.1,!l.2)).Holds w := by
        intro w model
        apply (pin_holds w _).mpr
        exact Bool.eq_not_of_ne (fun eq => impossible ⟨w,model,eq⟩)
      have added := (AffineFrameConsequences.hull_iff thin (pin (l.1,!l.2))).mpr
        ⟨by simp [pin],by simpa [pin] using used,entailed⟩
      have wrong := (pin_holds a _).mp (holds _ added)
      cases h : l.2 <;> simp_all
    · obtain ⟨w,on⟩ := sat
      let updated := Function.update w l.1 l.2
      have agrees : p.eval updated = p.eval w := CNF.eval_congr fun v seen => by
        have away : v ≠ l.1 := fun eq => used (by simpa only [eq] using seen)
        exact Function.update_of_ne away ..
      exact impossible ⟨updated,agrees.trans on,by simp [updated]⟩
  · rintro ⟨a,model,value⟩
    exact ⟨a,AffineFrameConsequences.hull_holds thin model,value⟩

theorem hull_shortRows_eq {p : CNF Nat} (thin : Thin p) (sat : p.Satisfiable) (f : CNF Nat) :
    AffineFeedback.shortRows (AffineFrameConsequences.hull p) f = retained (build p) f := by
  have row : AffineFeedback.shorten (AffineFrameConsequences.hull p) = trim (build p) := by
    funext r
    unfold AffineFeedback.shorten trim
    exact congrArg List.dedup (List.filter_congr fun l _ => hull_live_eq thin sat l)
  simp only [AffineFeedback.shortRows,retained,row]

def refresh (f p : CNF Nat) : CNF Nat := p ++ retained (build p) f

/-- Refresh the binary implications before the second scan of the source clauses. -/
def deepTest (f g : CNF Nat) (c : Clause Nat) : Bool :=
  !TwoSAT.solve (refresh f (prepared f g c))

theorem empty_test_eq {f g : CNF Nat} (thin : Thin g) (c : Clause Nat) :
    AffineFeedback.test f [] g c = deepTest f g c := by
  let p := prepared f g c
  have pThin : Thin p := prepared_width thin c
  change (!XORSAT.solve (AffineFeedback.board [] p) ||
    !TwoSAT.solve (AffineFeedback.extend f p (AffineFeedback.board [] p))) =
    !TwoSAT.solve (refresh f p)
  simp only [AffineFeedback.board,List.nil_append,AffineFeedback.extend,refresh]
  by_cases sat : p.Satisfiable
  · obtain ⟨a,model⟩ := sat
    have affine := (XORSAT.solve_eq_true_iff _).mpr ⟨a,AffineFrameConsequences.hull_holds pThin model⟩
    simp only [affine,Bool.not_true,Bool.false_or,hull_shortRows_eq pThin ⟨a,model⟩]
  · have no (rs : CNF Nat) : TwoSAT.solve (p ++ rs) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro yes
      obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
      rw [CNF.eval_append,Bool.and_eq_true_iff] at model
      exact sat ⟨a,model.1⟩
    simp only [no,Bool.not_false,Bool.or_true]

def step (p : Work) (g : CNF Nat) : CNF Nat :=
  p.2.filter fun r => g.contains r || deepTest p.1 g r

def rounds (f : CNF Nat) (n : Nat) : CNF Nat := (step (work f))^[n] []

def close (f : CNF Nat) : CNF Nat := rounds f (pool f).length

def emptySourceRun (f : CNF Nat) : Option Bool :=
  if !TwoSAT.solve (close f) then some false else SharedBinaryProbeClosure.run f

def run (f : CNF Nat) : Option Bool :=
  if (AffineCertificate.extract f).isEmpty then emptySourceRun f else AffineFeedback.run f

theorem rounds_sublist (f : CNF Nat) (n : Nat) : (rounds f n).Sublist (pool f) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

theorem rounds_eq {f : CNF Nat} (bare : AffineCertificate.extract f = []) (n : Nat) :
    AffineFeedback.rounds f n = rounds f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let g := AffineFeedback.rounds f n
    have same : AffineFeedback.step (AffineFeedback.plan f) g = step (work f) g := by
      change (pool f).filter (fun r => g.contains r ||
        AffineFeedback.test f (AffineCertificate.extract f) g r) =
        (pool f).filter (fun r => g.contains r || deepTest f g r)
      rw [bare]
      apply List.filter_congr
      intro r _
      exact congrArg (fun b => g.contains r || b) (empty_test_eq (AffineFeedback.rounds_width f n) r)
    have next := same.trans (congrArg (step (work f)) ih)
    simpa only [g,AffineFeedback.rounds,rounds,Function.iterate_succ_apply'] using next

theorem emptySourceRun_eq {f : CNF Nat} (bare : AffineCertificate.extract f = []) :
    emptySourceRun f = AffineFeedback.run f := by
  have same : AffineFeedback.close f = close f := rounds_eq bare _
  rw [emptySourceRun,AffineFeedback.run,same]

attribute [local irreducible] AffineCertificate.extract emptySourceRun AffineFeedback.run in
theorem run_eq (f : CNF Nat) : run f = AffineFeedback.run f := by
  unfold run
  by_cases h : (AffineCertificate.extract f).isEmpty = true
  · simpa only [h,ite_true] using emptySourceRun_eq (List.isEmpty_iff.mp h)
  · simp only [h,Bool.false_eq_true,ite_false]

theorem run_exact {f : CNF Nat} {b : Bool} (answer : run f = some b) :
    b = true ↔ f.Satisfiable :=
  AffineFeedback.run_exact ((run_eq f).symm.trans answer)

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.EmptyAffine
