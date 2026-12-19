import ResidualAffineCoverTwoCutsSharing
import ResidualAffineCoverGroupedSaturationGreatest

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverClosure (Within)
open AffineRelativeBasis (holds_append)
open AffineCoverTwoCuts (Answer Correct ask cut cell directions repeats)

set_option maxRecDepth 13800
set_option maxHeartbeats 4400000

abbrev Cached := (Query × Eqn) × Query

def signs (e : Eqn) : Equations := [e,AffineWidthTwo.negate e]

def keys (q : Query) : Equations := (directions q).flatMap signs |>.dedup

def ready (p : Cached) (f : Eqn) : Bool :=
  XORSAT.solve (cell p.1.1 p.1.2 f).1 && !repeats p.1.1 p.1.2 f &&
    (ask (cut p.2 f) == some false)

def collect (p : Cached) (f : Eqn) : Denials :=
  if ready p f then [[f,p.1.2]] else []

def withFirst (p : Query × Equations) (e : Eqn) : Denials :=
  let cached := AffineCoverClosure.close (cut p.1 e)
  p.2.flatMap (collect ((p.1,e),cached))

def learn (q : Query) : Denials :=
  let ks := keys q
  (ks.flatMap (withFirst (q,ks))).dedup

def augment (q : Query) : Query := (q.1,q.2 ++ learn q)

def runLearned (q : Query) : Answer := AffineCoverGrouped.Saturation.run (augment q)

def continueWith (q : Query) : Answer :=
  match AffineCoverTwoCuts.fallback q with
  | some b => some b
  | none => runLearned q

def run (q : Query) : Answer := continueWith (AffineCoverGrouped.Saturation.close q)

def Certified (q : Query) (e f : Eqn) : Prop :=
  XORSAT.Satisfiable (cell q e f).1 ∧ repeats q e f = false ∧ ask (cell q e f) = some false

def SoundExtension (q : Query) (added : Denials) : Prop :=
  ∀ a : Assignment,AffineCoverClosure.Holds q a → ∀ d ∈ added,¬ d.Holds a

theorem ready_exact (q : Query) (e f : Eqn) :
    ready ((q,e),AffineCoverClosure.close (cut q e)) f = true ↔ Certified q e f := by
  simp only [ready,Certified,Bool.and_eq_true,and_assoc,Bool.not_eq_true',beq_iff_eq,XORSAT.solve_eq_true_iff]
  rw [ask_after_prefix (cut q e) f]
  rfl

theorem learned_exact {q : Query} {guard : Equations} :
    guard ∈ learn q ↔ ∃ e ∈ keys q, ∃ f ∈ keys q, Certified q e f ∧ guard = [f,e] := by
  simp only [learn,withFirst,List.mem_dedup,List.mem_flatMap]
  constructor
  · rintro ⟨e,he,f,hf,hit⟩
    change guard ∈ collect ((q,e),AffineCoverClosure.close (cut q e)) f at hit
    unfold collect at hit
    split at hit
    · rename_i done
      exact ⟨e,he,f,hf,(ready_exact q e f).mp done,List.mem_singleton.mp hit⟩
    · exact (List.not_mem_nil hit).elim
  · rintro ⟨e,he,f,hf,good,rfl⟩
    exact ⟨e,he,f,hf,by simp [collect,(ready_exact q e f).mpr good]⟩

theorem certificate_avoided {q : Query} {e f : Eqn} (proof : Certified q e f) (a : Assignment)
    (model : AffineCoverClosure.Holds q a) : ¬ AffineSystem.Holds [f,e] a := by
  intro both
  have first := both e (by simp)
  have second := both f (by simp)
  exact cell_refutation_exact proof.2.2 a model first second

theorem learn_sound (q : Query) : SoundExtension q (learn q) := by
  intro a model d added
  obtain ⟨e,_,f,_,certificate,rfl⟩ := learned_exact.mp added
  exact certificate_avoided certificate a model

theorem sound_extension_exact {q : Query} {added : Denials} (safe : SoundExtension q added) (a : Assignment) :
    AffineCoverClosure.Holds (q.1,q.2 ++ added) a ↔ AffineCoverClosure.Holds q a := by
  simp only [AffineCoverClosure.Holds,List.forall_mem_append]
  exact ⟨fun ⟨base,old,_⟩ => ⟨base,old⟩,fun h => ⟨h.1,h.2,safe a h⟩⟩

theorem augment_exact (q : Query) (a : Assignment) :
    AffineCoverClosure.Holds (augment q) a ↔ AffineCoverClosure.Holds q a :=
  sound_extension_exact (learn_sound q) a

/-- Enlarging an equivalent denial family keeps any verdict reached by mixed saturation. -/
theorem saturation_keeps_sound_extension {q : Query} {larger : Denials}
    (inside : q.2 ⊆ larger) (safe : SoundExtension q larger)
    {bit : Bool} (prior : AffineCoverGrouped.Saturation.run q = some bit) :
    AffineCoverGrouped.Saturation.run (q.1,larger) = some bit := by
  let enlarged : Query := (q.1,larger)
  let out := AffineCoverGrouped.Saturation.close enlarged
  let old := AffineCoverGrouped.Saturation.close q
  have oldDone : old.2 = [] := by
    change (if old.2.isEmpty then some (XORSAT.solve old.1) else none) = some bit at prior
    split at prior
    · rename_i empty
      exact List.isEmpty_iff.mp empty
    · contradiction
  have narrower : Within out.1 old.1 :=
    AffineCoverGrouped.Saturation.close_greatest q
      (AffineCoverGrouped.Saturation.rounds_geometry enlarged larger.length).1
      (AffineCoverGrouped.Saturation.stable_of_subset inside
        (AffineCoverGrouped.Saturation.close_stable_original enlarged))
  have solves (a : Assignment) (on : out.1.Holds a) : AffineCoverClosure.Holds q a :=
    (AffineCoverGrouped.Saturation.close_exact q a).mp
      ⟨narrower a on,show ∀ d ∈ old.2, ¬ d.Holds a by simp [oldDone]⟩
  have empty : out.2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d used
    have src := (AffineCoverGrouped.Saturation.rounds_geometry enlarged larger.length).2.subset used
    obtain ⟨a,both⟩ := ((AffineCoverGrouped.Saturation.stopped_exact _).mp
      (AffineCoverGrouped.Saturation.close_stops enlarged)).1 d used
    obtain ⟨hit,on⟩ := (holds_append ..).mp both
    exact safe a (solves a on) d src hit
  have found : AffineCoverGrouped.Saturation.run enlarged = some (XORSAT.solve out.1) := by
    change AffineCoverPairClosure.finish out = _
    simp [AffineCoverPairClosure.finish,empty]
  have sameSAT : AffineCoverLeaf.SAT enlarged ↔ AffineCoverLeaf.SAT q := by
    refine exists_congr (fun a => ?_)
    change AffineCoverClosure.Holds enlarged a ↔ AffineCoverClosure.Holds q a
    exact ⟨fun h => ⟨h.1,fun d used => h.2 d (inside used)⟩,fun h => ⟨h.1,safe a h⟩⟩
  have same := (AffineCoverGrouped.Saturation.run_exact found).trans
    (sameSAT.trans (AffineCoverGrouped.Saturation.run_exact prior).symm)
  rwa [Bool.eq_iff_iff.mpr same] at found

theorem keeps_learned_subfamily {q : Query} {extra : Denials} (listed : extra ⊆ learn q)
    {bit : Bool} (hit : AffineCoverGrouped.Saturation.run (q.1,q.2 ++ extra) = some bit) :
    runLearned q = some bit := by
  have grows : q.2 ++ extra ⊆ q.2 ++ learn q := fun d hd => by
    rcases List.mem_append.mp hd with orig | recorded
    · exact List.mem_append_left _ orig
    · exact List.mem_append_right _ (listed recorded)
  have harmless : SoundExtension (q.1,q.2 ++ extra) (q.2 ++ learn q) := by
    intro a on d shown
    have model : AffineCoverClosure.Holds q a := ⟨on.1,fun r used => on.2 r (List.mem_append_left _ used)⟩
    rcases List.mem_append.mp shown with old | charged
    · exact model.2 d old
    · exact learn_sound q a model d charged
  exact saturation_keeps_sound_extension grows harmless hit

theorem runLearned_correct (q : Query) : Correct (runLearned q) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  exact (AffineCoverGrouped.Saturation.run_exact hit).trans (exists_congr (augment_exact q))

theorem continue_correct (q : Query) : Correct (continueWith q) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  cases old : AffineCoverTwoCuts.fallback q with
  | none => exact runLearned_correct q bit (by simpa [continueWith,old] using hit)
  | some b => exact fallback_correct q bit (by simpa [continueWith,old] using hit)

theorem run_correct (q : Query) : Correct (run q) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  exact (continue_correct _ bit hit).trans (exists_congr (AffineCoverGrouped.Saturation.close_exact q))

theorem run_keeps_prior {q : Query} {bit : Bool} (old : AffineCoverTwoCuts.run q = some bit) : run q = some bit :=
  by simp [run,continueWith,show AffineCoverTwoCuts.fallback (AffineCoverGrouped.Saturation.close q) = some bit from old]

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning

