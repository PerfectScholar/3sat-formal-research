import ResidualSplitPathSeedFeedbackClosure

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local outsideRows)
open TwoTerminal.SignedIncidence.Components (atSeed hop seed_catalogued seed_hit catalogue_closed)
open PhaseJoin.Cofactor.Blocks (Closed mem_active)
open AutarkyWidth (Autarky)
open SeedAutarky (Marks markNames Admits)
open PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_mem)

theorem excluded_disjoint {f : CNF Nat} {seen : Marks} {scope : Names} {a : Nat → Bool}
    (width : BinaryBody f scope) (h : Admits seen scope.toFinset a) :
    ∀ v ∈ outside (SeedBoundary.setup f) seen, v ∉ scope := by
  intro v used inside
  have marks : markNames seen ⊆ scope := by
    intro n hn
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hn
    exact List.mem_toFinset.mp (h l hl).1
  obtain ⟨x,hx,y,hy,test⟩ := SeedBoundary.excluded_exact.mp used
  exact PairBoundary.excluded_third width (marks hx) (marks hy) test inside

theorem grow_admits {f : CNF Nat} {scope : Names} {a : Nat → Bool} {seen : Marks}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (known : Admits seen scope.toFinset a) :
    Admits (grow (SeedBoundary.setup f) seen) scope.toFinset a := by
  intro q hq
  obtain ⟨_,old | ⟨r,hr,h⟩⟩ := grow_mem.mp hq
  · exact known q old
  · obtain ⟨_,fires,available⟩ := forced_exact.mp h
    obtain ⟨l,hl,opp⟩ := SeedAutarky.trigger_exact.mp fires
    obtain ⟨p,hp,touched,yes⟩ := valid r hr ⟨l,hl,(known l.negate opp).1⟩
    rcases available p hp with (rfl | neg) | out
    · exact ⟨touched,yes⟩
    · have falseValue := (known p.negate neg).2
      rcases p with ⟨v,b⟩
      cases b <;> simp_all [Std.Sat.Literal.negate]
    · exact (excluded_disjoint width known p.1 out (List.mem_toFinset.mp touched)).elim

theorem close_admits {f : CNF Nat} {scope : Names} {a : Nat → Bool} {p : Lit}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (seed : p.1 ∈ scope) (sign : a p.1 = p.2) :
    Admits (close (SeedBoundary.setup f) p) scope.toFinset a := by
  let ctx := SeedBoundary.setup f
  have each (n : Nat) : Admits ((grow ctx)^[n] (initial ctx p)) scope.toFinset a := by
    induction n with
    | zero =>
      intro l hl
      have equal := beq_iff_eq.mp (List.mem_filter.mp hl).2
      exact equal.symm ▸ ⟨List.mem_toFinset.mpr seed,sign⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact grow_admits width valid ih
  exact each _

theorem tested_mask_keeps_witness {f : CNF Nat} {scope : Names} {p : Lit} {a : Nat → Bool}
    (live : scope ⊆ f.distinctVars) (seed : p.1 ∈ scope) (sign : a p.1 = p.2)
    (width : BinaryBody f scope)
    (pays : ∀ r ∈ localRows f scope, ∃ l ∈ r, l.1 ∈ scope ∧ a l.1 = l.2) :
    impossible (SeedBoundary.setup f) (close (SeedBoundary.setup f) p) = false ∧
      scope ⊆ SeedBoundary.mask f.distinctVars (PairBoundary.index f)
        (markNames (close (SeedBoundary.setup f) p)) := by
  let ctx := SeedBoundary.setup f
  let seen := close ctx p
  have valid : Autarky f scope.toFinset a := by
    intro r hr touched
    obtain ⟨l,hl,h⟩ := touched
    obtain ⟨q,hq,inScope,yes⟩ := pays r (mem_local.mpr ⟨hr,l,hl,List.mem_toFinset.mp h⟩)
    exact ⟨q,hq,List.mem_toFinset.mpr inScope,yes⟩
  have known := close_admits width valid seed sign
  have conflict : SeedAutarky.clash seen = false := by
    apply Bool.eq_false_of_not_eq_true
    intro bad
    obtain ⟨l,here,other⟩ := SeedAutarky.clash_exact.mp bad
    have p := (known l here).2
    have q := (known l.negate other).2
    rcases l with ⟨v,b⟩
    cases b <;> simp_all [Std.Sat.Literal.negate]
  have overlap : (markNames seen).any (outside ctx seen).contains = false := by
    apply Bool.eq_false_of_not_eq_true
    intro bad
    obtain ⟨v,hv,inOut⟩ := List.any_eq_true.mp bad
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact excluded_disjoint width known l.1 (List.contains_iff_mem.mp inOut)
      (List.mem_toFinset.mp (known l hl).1)
  refine ⟨?_,fun v hv => SeedBoundary.mem_mask.mpr
    ⟨live hv,fun out => excluded_disjoint width known v out hv⟩⟩
  change (SeedAutarky.clash seen || (markNames seen).any (outside ctx seen).contains) = false
  rw [conflict,overlap]
  rfl

theorem feedback_component_erased {f : CNF Nat} {scope : Names} {p : Lit} {a : Nat → Bool}
    (live : scope ⊆ f.distinctVars) (inside : p.1 ∈ scope) (sign : a p.1 = p.2)
    (width : BinaryBody f scope)
    (pays : ∀ r ∈ localRows f scope, ∃ l ∈ r, l.1 ∈ scope ∧ a l.1 = l.2)
    (boundary : ∀ r ∈ localRows f scope, ∀ l ∈ r, l.1 ∉ scope →
      l.1 ∈ outside (SeedBoundary.setup f) (close (SeedBoundary.setup f) p)) :
    ∀ w, Relation.ReflTransGen (hop (f,scope)) p.1 w → w ∈ erasedNames f := by
  let ctx := SeedBoundary.setup f
  let seen := close ctx p
  let keep := SeedBoundary.mask f.distinctVars (PairBoundary.index f) (markNames seen)
  let b := atSeed (f,keep) p.1
  have ⟨coherent,allowed⟩ := tested_mask_keeps_witness live inside sign width pays
  have closed : Closed (f,keep) scope := by
    intro r hr l hl h
    by_contra away
    exact (SeedBoundary.mem_mask.mp h).2 (boundary r hr l hl away)
  have active : p.1 ∈ PhaseJoin.Cofactor.Blocks.active (f,keep) :=
    mem_active.mpr ⟨live inside,allowed inside⟩
  have known := seed_catalogued active
  have covered {w : Nat} (path : Relation.ReflTransGen (hop (f,scope)) p.1 w) : w ∈ b := by
    induction path with
    | refl => exact seed_hit active
    | tail _ arc ih =>
      obtain ⟨permit,r,hr,⟨left,hl⟩,⟨right,hh⟩⟩ := arc
      exact catalogue_closed known r (mem_local.mpr ⟨hr,(_,left),hl,ih⟩)
        (_,right) hh (allowed (mem_active.mp permit).2)
  have good : passes f b = true := mask_seed_certificate live allowed closed width ⟨a,pays⟩ inside
  have value : component ctx p = b := by
    change (if impossible ctx seen then [] else b) = b
    rw [show impossible ctx seen = false from coherent]
    rfl
  have root : p ∈ ctx.1.2 := (vertices_mem f p).mpr (CNF.mem_distinctVars.mp (live inside))
  have present : b ∈ regions f := List.mem_dedup.mpr (List.mem_map.mpr ⟨p,root,value⟩)
  exact fun w hw => List.mem_flatten.mpr ⟨b,List.mem_filter.mpr ⟨present,good⟩,covered hw⟩

theorem rejects_after_feedback_erasure {name : SplitRetag.SplitName ↪ Nat}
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
  exact attempt_of_erased_reject (SeedBoundary.attempt_extends (PairBoundary.attempt_extends
    (BinaryAutarky.attempt_extends (ComponentPeel.attempt_extends (Subsumption.attempt_extends hit)))))

theorem erase_eq_essential_core {noise core : CNF Nat}
    (unsat : ¬ (noise ++ core).Satisfiable) (distinct : core.Nodup)
    (critical : ∀ r ∈ core, CNF.Satisfiable ((noise ++ core).filter (· != r)))
    (noiseErased : outsideRows noise (erasedNames (noise ++ core)) = []) :
    erase (noise ++ core) = core := by
  have sub : (erase (noise ++ core)).Sublist core := by
    change ((noise ++ core).filter fun r => !TwoTerminal.touches (erasedNames (noise ++ core)) r).Sublist core
    rw [List.filter_append]
    change (outsideRows noise (erasedNames (noise ++ core)) ++ _).Sublist core
    rw [noiseErased,List.nil_append]
    exact List.filter_sublist
  have retains : core ⊆ erase (noise ++ core) := by
    intro r hr
    by_contra lost
    obtain ⟨a,model⟩ := critical r hr
    have stays : (erase (noise ++ core)).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro s hs
      have h := (erase_sublist (noise ++ core)).subset hs
      have differs : s ≠ r := fun eq => lost (eq ▸ hs)
      exact (CNF.eval_eq_true_iff ..).mp model s (List.mem_filter.mpr ⟨h,bne_iff_ne.mpr differs⟩)
    exact unsat ((erase_sat (noise ++ core)).mp ⟨a,stays⟩)
  exact sub.eq_of_length (Nat.le_antisymm sub.length_le (distinct.length_le_of_subset retains))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback
