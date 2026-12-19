import ResidualConditionalPartitionProfileGate

/-! A fixed crossed chart with Hall deficiency one can remove its guarded
equalities while retaining an arbitrary normalized formula in both phases. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AlternatingCycleParity (guardEq)
open SignedPropagationSubstitution (rewrite tautology signedValue)

set_option maxRecDepth 9000
set_option maxHeartbeats 2500000

def exterior (v : Nat) : Nat := v + 5

def liveRows (f : CNF Nat) : CNF Nat := f.filter (fun r => !tautology r)

def shell (f : CNF Nat) : CNF Nat := deficientRaw.2 ++ f.relabel exterior

def compile (f : CNF Nat) : Residual :=
  tidyPair (completedImages bottleneck (Rectangular.shared bottleneck) (shell f))

theorem exterior_injective : Function.Injective exterior := by
  intro u v h
  dsimp [exterior] at h
  omega

theorem liveRows_sat (f : CNF Nat) : (liveRows f).Satisfiable ↔ f.Satisfiable := by
  apply exists_congr
  intro a
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro accepted r original
    cases h : tautology r
    · exact accepted r (List.mem_filter.mpr ⟨original,by simp [h]⟩)
    · exact SignedPropagationSubstitution.tautology_true r a h
  · intro accepted r included
    exact accepted r (List.mem_filter.mp included).1

private theorem names_small (v : Nat) (h : v ∈ names bottleneck) : v ≤ 4 := by
  change v ∈ ((([(1,1,false),(2,2,false),(3,3,false),(4,3,false)] ++
    [(1,1,false),(2,1,false),(3,2,false),(4,3,false)] : List Cell).map Prod.fst).filter
      (fun w => w != 0)) at h
  have inside := (List.mem_filter.mp h).1
  simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at inside
  omega

private theorem external_rename {ks : Keys} (keep : ks ⊆ names bottleneck) (b : Bool)
    (l : Literal Nat) : SignedPropagationSubstitution.rename (substAt bottleneck ks b) (exterior l.1,l.2) = (exterior l.1,l.2) := by
  have out : exterior l.1 ∉ names bottleneck := by
    intro h
    have := names_small _ h
    unfold exterior at this
    omega
  have own := chosen_outside keep b out
  simp [SignedPropagationSubstitution.rename,substAt,own,signedValue]

private theorem external_restrict (f : CNF Nat) (b : Bool) :
    (f.relabel exterior).restrict bottleneck.1 b = f.relabel exterior := by
  apply CNF.restrict_eq_self_of_notMem_vars
  rw [CNF.vars_relabel]
  intro h
  obtain ⟨v,_,hv⟩ := List.mem_map.mp h
  change v + 5 = 0 at hv
  omega

private theorem relabel_taut (r : Clause Nat) : tautology (r.relabel exterior) = tautology r := by
  apply Bool.eq_iff_iff.mpr
  simp only [tautology,List.any_eq_true,List.contains_iff_mem,Clause.relabel,List.mem_map]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,m,hm,opposed⟩
    refine ⟨l,hl,?_⟩
    have namesEq : m.1 = l.1 := exterior_injective (congrArg Prod.fst opposed)
    have signs : m.2 = !l.2 := congrArg Prod.snd opposed
    exact (show m = PropagationRepair.opposite l from Prod.ext namesEq signs) ▸ hm
  · rintro ⟨l,hl,hm⟩
    exact ⟨(exterior l.1,l.2),⟨l,hl,rfl⟩,PropagationRepair.opposite l,hm,rfl⟩

private theorem external_image (f : CNF Nat) {ks : Keys} (keep : ks ⊆ names bottleneck)
    (b : Bool) : image bottleneck ks b (f.relabel exterior) = (liveRows f).relabel exterior := by
  rw [image,external_restrict]
  have mapped : (f.relabel exterior).map (fun r => r.map (SignedPropagationSubstitution.rename (substAt bottleneck ks b))) =
      f.relabel exterior := by
    change (f.map (Clause.relabel exterior)).map _ = f.map (Clause.relabel exterior)
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    change ((r.map (fun l => (exterior l.1,l.2))).map _) = r.map (fun l => (exterior l.1,l.2))
    rw [List.map_map]
    exact List.map_congr_left (fun l _ => external_rename keep b l)
  rw [rewrite,mapped]
  exact by
    change (f.map (Clause.relabel exterior)).filter _ = (f.filter _).map (Clause.relabel exterior)
    rw [List.filter_map]
    simp only [Function.comp_def,relabel_taut]

private theorem fixed_base (b : Bool) (v : Nat) (away : v ≠ 0) :
    base (atPhase bottleneck b) v = false := by
  have no : (v == 0) = false := beq_false_of_ne away
  cases b <;> simp [bottleneck,atPhase,base,signal,lookup,no] <;> split <;> simp_all <;> grind

private theorem fixed_literal {ks : Keys} (kept : ks ⊆ names bottleneck) (b : Bool)
    (v : Nat) (away : v ≠ 0) (sign : Bool) :
    imageLiteral bottleneck ks b (v,sign) = (chosen bottleneck ks b v,sign) := by
  have chosenOff : chosen bottleneck ks b v ≠ 0 := by
    unfold chosen
    change (if v == 0 then v else (locate bottleneck ks b v).getD v) ≠ 0
    rw [ite_eq_right (by simp [away])]
    cases hit : locate bottleneck ks b v with
    | none => exact away
    | some w =>
      have used : w ∈ ks := List.mem_of_find?_eq_some hit
      have m := List.mem_filter.mp (kept used)
      change w ≠ 0
      simpa only [bottleneck,bne_iff_ne] using m.2
  change (_,signedValue sign (base (atPhase bottleneck b) v ^^
    base (atPhase bottleneck b) (chosen bottleneck ks b v))) = _
  rw [fixed_base b _ away,fixed_base b _ chosenOff]
  rfl

private theorem fixed_image {ks : Keys} {b : Bool}
    (ok : PhaseKeys bottleneck b ks) : image bottleneck ks b deficientRaw.2 = [] := by
  cases b
  · have same := (chosen_eq_iff_block_eq ok (u := 3) (v := 4) (by decide) (by decide)).mpr rfl
    change ([[imageLiteral bottleneck ks false (3,false),imageLiteral bottleneck ks false (4,true)],
      [imageLiteral bottleneck ks false (4,false),imageLiteral bottleneck ks false (3,true)]].filter
      (fun r => !tautology r)) = []
    simp only [fixed_literal ok.1 false 3 (by decide), fixed_literal ok.1 false 4 (by decide),← same]
    simp [tautology,PropagationRepair.opposite]
  · have same := (chosen_eq_iff_block_eq ok (u := 1) (v := 2) (by decide) (by decide)).mpr rfl
    change ([[imageLiteral bottleneck ks true (1,false),imageLiteral bottleneck ks true (2,true)],
      [imageLiteral bottleneck ks true (2,false),imageLiteral bottleneck ks true (1,true)]].filter
      (fun r => !tautology r)) = []
    simp only [fixed_literal ok.1 true 1 (by decide), fixed_literal ok.1 true 2 (by decide),← same]
    simp [tautology,PropagationRepair.opposite]

private theorem image_append (s : Switch) (ks : Keys) (b : Bool) (f g : CNF Nat) :
    image s ks b (f ++ g) = image s ks b f ++ image s ks b g := by
  simp [image,CNF.restrict,rewrite,List.filter_append,List.map_append]

theorem phase_range (f : CNF Nat) {ks : Keys} {b : Bool} (ok : PhaseKeys bottleneck b ks) :
    tidy (image bottleneck ks b (shell f)) = tidy ((liveRows f).relabel exterior) := by
  rw [shell,image_append,fixed_image ok,external_image f ok.1,List.nil_append]

theorem compile_range (f : CNF Nat) :
    compile f = (tidy ((liveRows f).relabel exterior),tidy ((liveRows f).relabel exterior)) := by
  exact Prod.ext (phase_range f (finish_valid (Rectangular.shared_partial bottleneck) false))
    (phase_range f (finish_valid (Rectangular.shared_partial bottleneck) true))

theorem compile_sat (f : CNF Nat) : Satisfiable (compile f) ↔ f.Satisfiable := by
  rw [compile_range,Satisfiable,or_self,tidy_sat,CNF.satisfiable_relabel exterior_injective,liveRows_sat]

theorem shell_sat (f : CNF Nat) : (shell f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    have accepted := (Bool.and_eq_true_iff.mp (by simpa only [shell,CNF.eval_append] using model)).2
    exact ⟨a ∘ exterior,by simpa only [CNF.eval_relabel] using accepted⟩
  · rintro ⟨a,model⟩
    let extension (v : Nat) : Bool := if v < 5 then false else a (v-5)
    refine ⟨extension,?_⟩
    have carried : (f.relabel exterior).eval extension = true := by
      rw [CNF.eval_relabel]
      have eq : extension ∘ exterior = a := by
        funext v
        simp [extension,exterior]
      simpa only [eq] using model
    have fixed : deficientRaw.2.eval extension = true := by
      have holds (v : Nat) (below : v < 5) : extension v = false := ite_eq_left below
      simp [deficientRaw,guardEq,CNF.eval_cons,Clause.eval_cons,Literal.eval,
        holds 0 (by decide),holds 1 (by decide),holds 2 (by decide),
        holds 3 (by decide),holds 4 (by decide)]
    rw [shell,CNF.eval_append,fixed,carried]
    rfl

theorem shell_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ shell f,r.length ≤ 3 := by
  intro r present
  rcases List.mem_append.mp present with fixed | carried
  · change r ∈ (guardEq true (3,4) ++ guardEq false (1,2)) at fixed
    simp only [guardEq,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at fixed
    rcases fixed with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨r,used,rfl⟩ := List.mem_map.mp carried
    simpa only [Clause.length_relabel] using width r used

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range
