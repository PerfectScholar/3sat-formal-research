import ResidualHornSharedProductBranchReplayCube

/-! Count joint pair observations of finite affine worlds with a surjective readout. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Bits Covered extend worlds mem_worlds restrict_world)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins twist twist_holds)

set_option maxHeartbeats 2600000
set_option maxRecDepth 19000

abbrev Pairs (ι : Type) := ι → Bool × Bool
abbrev Observers (s : Finset Nat) (ι : Type) := ι × Bool → ↥s

def observe {ι : Type} {s : Finset Nat} (eqs : Observers s ι) (w : Bits s) : Pairs ι :=
  fun i => (w (eqs (i,false)),w (eqs (i,true)))

def FiniteObservation {ι : Type} {s : Finset Nat} (F : Equations) (eqs : Observers s ι) : Prop :=
  ∀ p, ∃ w ∈ worlds s F, observe eqs w = p

def liftReads {ι : Type} {s : Finset Nat} (origin : ι × Bool → Nat)
    (scope : ∀ i,single (origin i) ∈ s) : Observers s ι :=
  fun i => ⟨single (origin i),scope i⟩

theorem free_pair_observation {ι : Type} [Fintype ι] {s : Finset Nat} {F : Equations}
    {es : Edges} {ps : Pins} (ok : Coherent es ps) (shape : Loopless es) (keeps : Keeps es ps F)
    (covered : Covered s F) (origin : ι × Bool → Nat) (distinct : Function.Injective origin)
    (scope : ∀ i,single (origin i) ∈ s) (free : ∀ i,Free es ps (origin i)) :
    FiniteObservation F (liftReads origin scope) := by
  classical
  intro p
  let desired : ι × Bool → Bool := fun i => if i.2 then (p i.1).2 else (p i.1).1
  let a := Function.extend origin desired (fun _ => false)
  let ns := (Finset.univ.image origin).toList
  have named (i : ι × Bool) : origin i ∈ ns := by simp [ns]
  have independent : ∀ v ∈ ns, Free es ps v := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hv)
    exact free i
  obtain ⟨z,model,agrees⟩ := free_projection_surjective ok shape keeps ns independent a
  refine ⟨fun v => z v,restrict_world covered model,?_⟩
  have value (i : ι × Bool) : readback z (origin i) = desired i :=
    (agrees _ (named i)).trans (distinct.extend_apply ..)
  funext i
  exact Prod.ext (value (i,false)) (value (i,true))

private noncomputable def fiber {ι : Type} {s : Finset Nat} (F : Equations) (eqs : Observers s ι)
    (p : Pairs ι) : Finset (Bits s) := by
  classical exact (worlds s F).filter fun w => observe eqs w = p

private theorem fiber_mem {ι : Type} {s : Finset Nat} {F : Equations} {eqs : Observers s ι}
    {p : Pairs ι} {w : Bits s} : w ∈ fiber F eqs p ↔ w ∈ worlds s F ∧ observe eqs w = p := by
  classical simp [fiber]

private def translate {s : Finset Nat} (a b w : Bits s) : Bits s := fun i => w i + a i + b i

private theorem translate_twice {s : Finset Nat} (a b w : Bits s) : translate a b (translate a b w) = w := by
  funext i
  change w i + a i + b i + a i + b i = w i
  cases w i <;> cases a i <;> cases b i <;> rfl

private theorem extend_translate {s : Finset Nat} (a b w : Bits s) :
    extend s (translate a b w) = twist (extend s w) (extend s a) (extend s b) := by
  funext i
  by_cases used : i ∈ s <;> simp [extend,used,translate,twist]
  rfl

theorem equal_observation_fibers {ι : Type} {s : Finset Nat} {F : Equations} {eqs : Observers s ι}
    (onto : FiniteObservation F eqs) (p q : Pairs ι) : (fiber F eqs p).card = (fiber F eqs q).card := by
  have cardLe (p q : Pairs ι) : (fiber F eqs p).card ≤ (fiber F eqs q).card := by
    obtain ⟨a,ha,hap⟩ := onto p
    obtain ⟨b,hb,hbq⟩ := onto q
    apply Finset.card_le_card_of_injOn (translate a b)
    · intro w hw
      obtain ⟨model,read⟩ := fiber_mem.mp hw
      refine fiber_mem.mpr ⟨mem_worlds.mpr ?_,?_⟩
      · rw [extend_translate]
        exact twist_holds (mem_worlds.mp model) (mem_worlds.mp ha) (mem_worlds.mp hb)
      · have value (i : ι × Bool) : w (eqs i) = a (eqs i) := by
          have same := congrFun (read.trans hap.symm) i.1
          rcases i with ⟨j,bit⟩
          cases bit
          · exact congrArg Prod.fst same
          · exact congrArg Prod.snd same
        have simplifies (i : ι × Bool) : translate a b w (eqs i) = b (eqs i) := by
          simp only [translate,value]
          cases a (eqs i) <;> cases b (eqs i) <;> rfl
        have same : observe eqs (translate a b w) = observe eqs b := by
          funext i
          exact Prod.ext (simplifies (i,false)) (simplifies (i,true))
        exact same.trans hbq
    · intro u _ v _ same
      simpa only [translate_twice] using congrArg (translate a b) same
  exact Nat.le_antisymm (cardLe p q) (cardLe q p)

def ValidPair (p : Bool × Bool) : Prop := p.1 = true ∨ p.2 = true

private instance (p : Bool × Bool) : Decidable (ValidPair p) := by unfold ValidPair; infer_instance

noncomputable def allowedPatterns (ι : Type) [Fintype ι] : Finset (Pairs ι) := by
  classical exact Finset.univ.filter fun p => ∀ i,ValidPair (p i)

theorem mem_allowedPatterns {ι : Type} [Fintype ι] {p : Pairs ι} :
    p ∈ allowedPatterns ι ↔ ∀ i,ValidPair (p i) := by
  classical simp [allowedPatterns]

theorem card_allowedPatterns (ι : Type) [Fintype ι] : (allowedPatterns ι).card = 3 ^ Fintype.card ι := by
  classical
  let equiv : ↥(allowedPatterns ι) ≃ (ι → {p // ValidPair p}) :=
    { toFun := fun p i => ⟨p.1 i,mem_allowedPatterns.mp p.2 i⟩
      invFun := fun p => ⟨fun i => p i,mem_allowedPatterns.mpr (fun i => (p i).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have three : Fintype.card {p // ValidPair p} = 3 := by decide
  simpa [Fintype.card_pi,three] using Fintype.card_congr equiv

theorem count_observations {ι : Type} [Fintype ι] {s : Finset Nat} {F : Equations} {eqs : Observers s ι}
    (onto : FiniteObservation F eqs) (accept : Finset (Pairs ι)) :
    ((worlds s F).filter (fun w => observe eqs w ∈ accept)).card * 4 ^ Fintype.card ι =
      (worlds s F).card * accept.card := by
  classical
  let cap := (fiber F eqs (fun _ => (false,false))).card
  let picked := (worlds s F).filter (fun w => observe eqs w ∈ accept)
  have uniform (p : Pairs ι) : (fiber F eqs p).card = cap := equal_observation_fibers onto _ _
  have pickedCard : picked.card = accept.card * cap := by
    rw [Finset.card_eq_sum_card_fiberwise (f := observe eqs) (s := picked) (t := accept)
      (fun w h => (Finset.mem_filter.mp h).2)]
    have row (p : Pairs ι) (hp : p ∈ accept) : picked.filter (fun w => observe eqs w = p) = fiber F eqs p := by
      ext w
      simp only [picked,Finset.mem_filter,fiber_mem]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hp⟩,h.2⟩⟩
    simp [Finset.sum_congr rfl (fun p hp => congrArg Finset.card (row p hp)),uniform]
  have full : (worlds s F).card = (4 ^ Fintype.card ι) * cap := by
    rw [Finset.card_eq_sum_card_fiberwise (f := observe eqs) (s := worlds s F) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have same (p : Pairs ι) : ((worlds s F).filter (fun w => observe eqs w = p)).card = cap := by
      rw [show (worlds s F).filter (fun w => observe eqs w = p) = fiber F eqs p by
        ext w
        rw [Finset.mem_filter,fiber_mem]]
      exact uniform p
    simp [same,Fintype.card_pi]
  change picked.card * _ = _
  rw [pickedCard,full]
  ac_rfl

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier
