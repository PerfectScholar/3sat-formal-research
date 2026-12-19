import ResidualSplitPathBranchAgreementClosure

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (atSeed hop seed_catalogued seed_hit catalogue_closed)
open PhaseJoin.Cofactor.Blocks (Closed mem_active)
open AutarkyWidth (Autarky)
open PinSummary.ExteriorScope.GuardImplicationTable (vertices_size vertices_mem)

theorem roster_length (vs : Names) : (roster vs).length = 3 * vs.length := by
  induction vs with
  | nil => simp [roster]
  | cons v vs ih =>
    simp only [roster,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

theorem table_count (f : CNF Nat) (s : Facts) :
    (table (SeedBoundary.setup f) s).length ≤ 2 * f.numVars := by
  have bound := List.length_filter_le (l := (SeedBoundary.setup f).1.2)
    (fun l => (f.filter (SeedAutarky.trigger (chosen s))).any (·.contains l))
  simpa only [table,options,List.length_map,SeedBoundary.setup,SeedAutarky.setup,vertices_size,Nat.two_mul] using bound

theorem agreement_component_erased {f : CNF Nat} {scope : Names} {p : Lit} {a : Nat → Bool}
    (live : scope ⊆ f.distinctVars) (inside : p.1 ∈ scope) (sign : a p.1 = p.2)
    (width : BinaryBody f scope)
    (pays : ∀ r ∈ localRows f scope, ∃ l ∈ r, l.1 ∈ scope ∧ a l.1 = l.2)
    (boundary : ∀ r ∈ localRows f scope, ∀ l ∈ r, l.1 ∉ scope →
      l.1 ∈ exposed (SeedBoundary.setup f) (close (SeedBoundary.setup f) p)) :
    ∀ w, Relation.ReflTransGen (hop (f,scope)) p.1 w → w ∈ erasedNames f := by
  let ctx := SeedBoundary.setup f
  let facts := close ctx p
  let keep := SeedBoundary.keep f.distinctVars (exposed ctx facts)
  let b := atSeed (f,keep) p.1
  have valid : Autarky f scope.toFinset a := by
    intro r hr touched
    obtain ⟨l,hl,h⟩ := touched
    obtain ⟨q,hq,inScope,yes⟩ := pays r (mem_local.mpr ⟨hr,l,hl,List.mem_toFinset.mp h⟩)
    exact ⟨q,hq,List.mem_toFinset.mpr inScope,yes⟩
  have known := close_sound width valid inside sign
  have coherent : impossible facts = false := impossible_false known
  have memKeep {v : Nat} : v ∈ keep ↔ v ∈ f.distinctVars ∧ v ∉ exposed ctx facts := by simp [keep,SeedBoundary.keep]
  have allowed : scope ⊆ keep := fun v h => memKeep.mpr ⟨live h,fun bad => exposed_safe width known bad h⟩
  have closed : Closed (f,keep) scope := by
    intro r hr l hl h
    by_contra off
    exact (memKeep.mp h).2 (boundary r hr l hl off)
  have active : p.1 ∈ PhaseJoin.Cofactor.Blocks.active (f,keep) :=
    mem_active.mpr ⟨live inside,allowed inside⟩
  have block := seed_catalogued active
  have covered {w : Nat} (path : Relation.ReflTransGen (hop (f,scope)) p.1 w) : w ∈ b := by
    induction path with
    | refl => exact seed_hit active
    | tail _ arc ih =>
      obtain ⟨permit,r,hr,⟨left,hl⟩,⟨right,hh⟩⟩ := arc
      exact catalogue_closed block r (mem_local.mpr ⟨hr,(_,left),hl,ih⟩)
        (_,right) hh (allowed (mem_active.mp permit).2)
  have good : passes f b = true := mask_seed_certificate live allowed closed width ⟨a,pays⟩ inside
  have value : component ctx p = b := by
    change (if impossible facts then [] else b) = b
    rw [coherent]
    rfl
  have root : p ∈ ctx.1.2 := (vertices_mem f p).mpr (CNF.mem_distinctVars.mp (live inside))
  have present : b ∈ regions f := List.mem_dedup.mpr (List.mem_map.mpr ⟨p,root,value⟩)
  exact fun w hw => List.mem_flatten.mpr ⟨b,List.mem_filter.mpr ⟨present,good⟩,covered hw⟩

theorem rejects_after_agreement_erasure {name : SplitRetag.SplitName ↪ Nat}
    {source seed noise raw : CNF Nat} {scope : Names}
    (core : SplitAlign.Scrambled seed (source.to3CNF.relabel name))
    (whole : raw.Perm (seed ++ noise)) (gone : scope ⊆ erasedNames raw)
    (coreSafe : ∀ r ∈ seed, ∀ l ∈ r, l.1 ∉ erasedNames raw)
    (interference : ∀ i : Nat, ∀ r, source[i]? = some r → ∀ j < r.length - 3, ∀ bit : Bool,
      ∀ s ∈ noise, (name (.inr (i,j)),bit) ∈ s → ∃ l ∈ s, l.1 ∈ scope)
    (separated : SplitRetag.Separated source)
    (refuted : ParityCatalog.attempt (source.relabel (name ∘ Sum.inl)) = some false) :
    attempt raw = some false := by
  have hit := split_rejects_after_erasing_names core whole gone coreSafe interference separated refuted
  exact attempt_of_erased_reject (SeedFeedback.attempt_extends (SeedBoundary.attempt_extends (PairBoundary.attempt_extends
    (BinaryAutarky.attempt_extends (ComponentPeel.attempt_extends (Subsumption.attempt_extends hit))))))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement
