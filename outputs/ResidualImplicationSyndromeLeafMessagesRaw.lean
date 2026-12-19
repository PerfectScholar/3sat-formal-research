import ResidualImplicationSyndromeLeafMessagesNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin CanonicalResidual.PhaseJoin.Neighbourhood
open AffineClauseVolume (Query Satisfiable)

set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

def extract (f : CNF Nat) : Query :=
  (AffineAbsorption.prepare (f,[])).1

theorem extract_exact (f : CNF Nat) (a : Nat → Bool) :
    Partition.Holds (extract f) a ↔ f.eval a = true := by
  constructor
  · rintro ⟨model,kept⟩
    exact (AffineAbsorption.retain_exact (MixedAffine.equations f,f) a model).mp kept
  · intro accepted
    have valid := (MixedAffine.detach_exact (MixedAffine.fromCNF f) a).mpr (by simpa using accepted)
    have model : (MixedAffine.equations f).Holds a := by
      simpa [MixedAffine.Valid,MixedAffine.detach,MixedAffine.common,MixedAffine.fromCNF] using valid.1
    exact ⟨model,(AffineAbsorption.retain_exact (MixedAffine.equations f,f) a model).mpr accepted⟩

def decideRaw (k : Nat) (fs : List (CNF Nat)) : Option Bool :=
  decide k (fs.map extract)

theorem decideRaw_exact {k : Nat} {fs : List (CNF Nat)} {out : Bool}
    (found : decideRaw k fs = some out) : out = true ↔ CNF.Satisfiable fs.flatten := by
  rw [decide_exact found]
  apply exists_congr
  intro a
  change Partition.Holds (Partition.pack (fs.map extract)) a ↔ CNF.eval a fs.flatten = true
  rw [Partition.pack_exact]
  simp only [List.forall_mem_map,extract_exact]
  constructor
  · intro accepted
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨f,hf,hc⟩ := List.mem_flatten.mp hc
    exact (CNF.eval_eq_true_iff ..).mp (accepted f hf) c hc
  · intro accepted f hf
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp accepted c (List.mem_flatten.mpr ⟨f,hf,hc⟩)

def decideWith (k : Nat) (f : CNF Nat) (fs : List (CNF Nat)) : Option Bool :=
  if fs.flatten == f then decideRaw k fs else none

theorem decideWith_exact {k : Nat} {f : CNF Nat} {fs : List (CNF Nat)} {out : Bool}
    (found : decideWith k f fs = some out) : out = true ↔ f.Satisfiable := by
  by_cases same : fs.flatten = f
  · rw [← same]
    apply decideRaw_exact (k := k)
    simpa only [decideWith,same,beq_self_eq_true,ite_true] using found
  · simp [decideWith,same] at found

theorem decide_total_of_reports {k : Nat} {qs : List Query}
    (ready : ∀ job ∈ program qs, ∀ pins,
      (report k (attach job.1 (incoming job.1 pins)) (boundary job.1 job.2)).isSome = true) :
    (decide k qs).isSome = true := by
  have step (jobs : List Job) (st : Status) (live : st.isSome = true)
      (all : ∀ job ∈ jobs, ∀ pins,
        (report k (attach job.1 (incoming job.1 pins)) (boundary job.1 job.2)).isSome = true) :
      (jobs.foldl (advance k) st).isSome = true := by
    induction jobs generalizing st with
    | nil => exact live
    | cons job jobs ih =>
      apply ih _ ?_ (fun j hj => all j (List.mem_cons_of_mem _ hj))
      obtain ⟨⟨b,ps⟩,rfl⟩ := Option.isSome_iff_exists.mp live
      cases b
      · rfl
      · obtain ⟨msg,returned⟩ := Option.isSome_iff_exists.mp (all job List.mem_cons_self ps)
        simp [advance,dispatch,returned]
  have settled := step (program qs) (some (true,[])) rfl ready
  obtain ⟨msg,found⟩ := Option.isSome_iff_exists.mp settled
  simp [decide,finish,run,found]

private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev O := encOption encBool

theorem extract_poly : ComputableInPolyTime extract C S :=
  MixedAffine.equations_poly.prod
    (AffineAbsorption.retain_poly.comp (MixedAffine.equations_poly.prod id'))

theorem decideRaw_poly (k : Nat) : ComputableInPolyTime (decideRaw k) Cs O :=
  (decide_poly k).comp (map extract_poly)

theorem decideWith_poly (k : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × List (CNF Nat) => decideWith k p.1 p.2) (encPair C Cs) O :=
  (beq ((flatten BatchBinary.encRow).comp (snd C Cs)) (fst C Cs)).ite'
    ((decideRaw_poly k).comp (snd C Cs)) (const none)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages
