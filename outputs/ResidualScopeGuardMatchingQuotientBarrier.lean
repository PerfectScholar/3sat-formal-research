import ResidualScopeGuardMatchingQuotientEntry

/-! On the canonical #445 token pairs all distinct source literals survive. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient

open Cslib.Logic.PL
open GuardAnchorSelector (Pair)
open GuardAnchorChain (Lit)
open GuardAnchorChoice (node node_injective)
open SignedPropagationSubstitution (tautology)

def twins (ns : List Nat) : List Pair := ns.map fun v => (node v false,node v true)

def tokenNames (r : Clause Nat) : List Nat := r.map fun l => node l.1 l.2

def canonical (f : CNF Nat) : Board := (twins f.distinctVars,f.map tokenNames)

def carry (l : Lit) : Lit := (node l.1 true,l.2)

private theorem mapped_aliases (ns : List Nat) :
    (aliases (twins ns)).map Prod.fst = ns.flatMap (fun v => [node v false,node v true]) := by
  induction ns with
  | nil => rfl
  | cons v ns ih => simp [twins,aliases] at ih ⊢; exact ih

theorem twins_valid {ns : List Nat} (nodup : ns.Nodup) : Valid (twins ns) := by
  rw [Valid,mapped_aliases,List.nodup_flatMap]
  refine ⟨fun u _ => ?_,nodup.imp ?_⟩
  · have apart : node u false ≠ node u true := fun eq => Bool.false_ne_true (node_injective eq).2
    simp [apart]
  · intro u v different
    apply List.disjoint_left.mpr
    intro x left right
    have locate (i : Nat) (mem : x ∈ [node i false,node i true]) : ∃ b, x = node i b := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      exact mem.elim (fun eq => ⟨false,eq⟩) (fun eq => ⟨true,eq⟩)
    obtain ⟨a,ha⟩ := locate u left
    obtain ⟨b,hb⟩ := locate v right
    exact different (node_injective (ha.symm.trans hb)).1

theorem canonical_raw {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) :
    raw (canonical f).1 (tokenNames r) = r.map (fun l => some (carry l)) := by
  unfold raw tokenNames
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  have v : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  have chosen : (node l.1 false,node l.1 true) ∈ twins f.distinctVars := List.mem_map_of_mem v
  have sound := twins_valid (CNF.nodup_distinctVars f)
  obtain ⟨x,b⟩ := l
  cases b
  · exact lookup_mem sound (aliases_mem.mpr ⟨node x false,node x true,chosen,Or.inl rfl⟩)
  · exact lookup_mem sound (aliases_mem.mpr ⟨node x false,node x true,chosen,Or.inr rfl⟩)

private theorem carry_short {r : Clause Nat} (disjoint : (r.map Prod.fst).Nodup) :
    tautology (r.map carry) = false ∧ (r.map carry).Nodup := by
  have injective : Function.Injective (node · true) := fun _ _ eq => (node_injective eq).1
  have names : ((r.map carry).map Prod.fst).Nodup := by
    simpa [carry,List.map_map,Function.comp_def] using disjoint.map injective
  refine ⟨Bool.eq_false_iff.mpr ?_,names.of_map Prod.fst⟩
  intro found
  obtain ⟨l,hl,opposite⟩ := List.any_eq_true.mp found
  have twice := List.contains_iff_mem.mp opposite
  have eq := List.inj_on_of_nodup_map names hl twice (show l.1 = (PropagationRepair.opposite l).1 from rfl)
  have bit := congrArg Prod.snd eq
  change l.2 = !l.2 at bit
  cases h : l.2 <;> simp [h] at bit

theorem recovers_source {f : CNF Nat} (distinct : ∀ r ∈ f, (r.map Prod.fst).Nodup) :
    compile (canonical f) = f.map (List.map carry) := by
  have words (r : Clause Nat) (hr : r ∈ f) : unpack (raw (canonical f).1 (tokenNames r)) = r.map carry := by
    rw [canonical_raw hr]
    simp [unpack,List.map_map,Function.comp_def]
  have carried (t : RawRow) (seen : t ∈ (canonical f).2.map (raw (canonical f).1)) : keep t = true := by
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp seen
    have native : r ∈ f.map tokenNames := used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp native
    have present : (raw (canonical f).1 (tokenNames c)).all Option.isSome = true := by
      rw [canonical_raw hc]
      simp
    simp [keep,present,words c hc,(carry_short (distinct c hc)).1]
  unfold compile simplify
  rw [List.filter_eq_self.mpr carried]
  change (List.map (List.dedup ∘ unpack) ((f.map tokenNames).map (raw (canonical f).1))) = _
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r hr
  rw [words r hr,List.dedup_eq_self.mpr (carry_short (distinct r hr)).2]

theorem exact_three_survives {f : CNF Nat} (width : f.IsExactThreeDistinct) (live : f ≠ []) :
    finishBinary (compile (canonical f)) = none := by
  rw [recovers_source fun r hr => (width r hr).2]
  unfold finishBinary
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil f live
  have blocked : ((f.map (List.map carry)).all GuardFactor.short) = false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    have ready := List.all_eq_true.mp pass _ (List.mem_map_of_mem hr)
    simp [GuardFactor.short,(width r hr).1] at ready
  simp [blocked]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient
