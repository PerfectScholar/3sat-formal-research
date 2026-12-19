import ResidualSplitPathSeedBoundary

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedBoundary

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (atSeed hop seed_catalogued seed_hit catalogue_closed)
open PhaseJoin.Cofactor.Blocks (Closed mem_active)
open PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_mem)

def edge (f : CNF Nat) (p q : Lit) : Prop := [p.negate,q] ∈ f

theorem trace_follows_binary {f : CNF Nat} {root p q : Lit}
    (known : p ∈ SeedAutarky.trace f root) (h : edge f p q) :
    q ∈ SeedAutarky.trace f root := by
  let s := SeedAutarky.trace f root
  have flip : p.negate.negate = p := by rcases p with ⟨v,b⟩; cases b <;> rfl
  have live : q ∈ vertices f :=
    (vertices_mem f q).mpr (CNF.mem_vars.mpr ⟨_,h,q.2,List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have fires : SeedAutarky.trigger s [p.negate,q] = true :=
    SeedAutarky.trigger_exact.mpr ⟨p.negate,List.mem_cons_self,flip.symm ▸ known⟩
  have derivation : SeedAutarky.picks s q [p.negate,q] = true := by
    apply SeedAutarky.picks_exact.mpr
    refine ⟨List.mem_cons_of_mem _ List.mem_cons_self,fires,?_⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact .inr (flip.symm ▸ known)
    · exact .inl rfl
  rw [← SeedAutarky.trace_fixed f root]
  exact SeedAutarky.grow_mem.mpr ⟨live,.inr ⟨_,h,derivation⟩⟩

theorem trace_follows_paths {f : CNF Nat} {root q : Lit} (live : root.1 ∈ f.vars)
    (route : Relation.ReflTransGen (edge f) root q) : q ∈ SeedAutarky.trace f root := by
  induction route with
  | refl => exact SeedAutarky.seed_in_trace live
  | tail _ last prev => exact trace_follows_binary prev last

theorem paths_exclude_third {f : CNF Nat} {p l r : Lit} {w : Nat}
    (live : p.1 ∈ f.vars) (left : Relation.ReflTransGen (edge f) p l)
    (right : Relation.ReflTransGen (edge f) p r)
    (third : PairBoundary.containsThird (PairBoundary.index f) (l.1,r.1) w = true) :
    w ∈ excluded (PairBoundary.index f) (SeedAutarky.markNames (SeedAutarky.trace f p)) :=
  excluded_exact.mpr ⟨l.1,List.mem_map_of_mem (trace_follows_paths live left),
    r.1,List.mem_map_of_mem (trace_follows_paths live right),third⟩

theorem trace_mask_keeps_witness {f : CNF Nat} {scope : Names} {p : Lit} {a : Nat → Bool}
    (live : scope ⊆ f.distinctVars) (inside : p.1 ∈ scope) (sign : a p.1 = p.2)
    (width : BinaryBody f scope)
    (pays : ∀ r ∈ localRows f scope, ∃ l ∈ r, l.1 ∈ scope ∧ a l.1 = l.2) :
    SeedAutarky.clash (SeedAutarky.trace f p) = false ∧
      scope ⊆ mask f.distinctVars (PairBoundary.index f) (SeedAutarky.markNames (SeedAutarky.trace f p)) := by
  have safe : Autarky f scope.toFinset a := by
    intro r hr touched
    obtain ⟨l,hl,h⟩ := touched
    obtain ⟨w,hw,inScope,yes⟩ := pays r (mem_local.mpr ⟨hr,l,hl,List.mem_toFinset.mp h⟩)
    exact ⟨w,hw,List.mem_toFinset.mpr inScope,yes⟩
  have seed := List.mem_toFinset.mpr inside
  have coherent : SeedAutarky.clash (SeedAutarky.trace f p) = false :=
    Bool.eq_false_of_not_eq_true (fun h => SeedAutarky.clash_excludes h safe seed sign)
  refine ⟨coherent,fun v hv => mem_mask.mpr ⟨live hv,?_⟩⟩
  have admitted := SeedAutarky.trace_admits safe seed sign
  have forced : SeedAutarky.markNames (SeedAutarky.trace f p) ⊆ scope := by
    intro n hn
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hn
    exact List.mem_toFinset.mp (admitted l hl).1
  intro rejected
  obtain ⟨u,hu,w,hw,test⟩ := excluded_exact.mp rejected
  exact PairBoundary.excluded_third width (forced hu) (forced hw) test hv

theorem traced_component_erased {f : CNF Nat} {scope : Names} {p : Lit} {a : Nat → Bool}
    (live : scope ⊆ f.distinctVars) (inside : p.1 ∈ scope) (sign : a p.1 = p.2)
    (width : BinaryBody f scope)
    (pays : ∀ r ∈ localRows f scope, ∃ l ∈ r, l.1 ∈ scope ∧ a l.1 = l.2)
    (boundary : ∀ r ∈ localRows f scope, ∀ l ∈ r, l.1 ∉ scope →
      l.1 ∈ excluded (PairBoundary.index f) (SeedAutarky.markNames (SeedAutarky.trace f p))) :
    ∀ w, Relation.ReflTransGen (hop (f,scope)) p.1 w → w ∈ erasedNames f := by
  let keepNames := mask f.distinctVars (PairBoundary.index f) (SeedAutarky.markNames (SeedAutarky.trace f p))
  let b := atSeed (f,keepNames) p.1
  have ⟨coherent,allowed⟩ := trace_mask_keeps_witness live inside sign width pays
  have closed : Closed (f,keepNames) scope := by
    intro r hr l hl h
    by_contra away
    exact (mem_mask.mp h).2 (boundary r hr l hl away)
  have active : p.1 ∈ PhaseJoin.Cofactor.Blocks.active (f,keepNames) :=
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
  have value : component (setup f) p = b := by
    change (if SeedAutarky.clash (SeedAutarky.trace f p) then [] else b) = b
    rw [coherent]
    rfl
  have root : p ∈ (setup f).1.2 := (vertices_mem f p).mpr (CNF.mem_distinctVars.mp (live inside))
  have present : b ∈ regions f := List.mem_dedup.mpr (List.mem_map.mpr ⟨p,root,value⟩)
  exact fun w hw => List.mem_flatten.mpr ⟨b,List.mem_filter.mpr ⟨present,good⟩,covered hw⟩

theorem rejects_after_seed_erasure {name : SplitRetag.SplitName ↪ Nat}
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
  exact attempt_of_erased_reject (PairBoundary.attempt_extends (BinaryAutarky.attempt_extends
    (ComponentPeel.attempt_extends (Subsumption.attempt_extends hit))))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedBoundary
