import ResidualWidePairSupport
import ResidualSemanticSupportChoiceMatchingCapacityPrepare
import ResidualPhaseChoiceMatchingRelaxation

/-! Keep one signed-literal relation through path deletion, then allocate row
choices using a checked capacity plan or a one-sided matching relaxation. -/
namespace CanonicalResidual.WidePairSupport.Capacity

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.SemanticSupport.ChoiceMatching (at_zip read_zip)
open ImplicationCover (base base_width)
open TwoClauseConsequences (wideRows compatible_from_model)
open TwoWideBinaryClosure.Cached (Lit Family letters matrix pairs pair_mem compatible_exact letters_mem)
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

abbrev Alloc := CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity.Selects

def liveRows (wide : CNF Nat) (g : Family) : CNF Nat :=
  wide.map fun r => r.filter fun l => g.contains (l,l)

def compat (g : Family) (a b : ChoicePair.Choice) : Bool :=
  g.contains (a.2,b.2) && g.contains (b.2,a.2)

theorem compat_symm (g : Family) (a b : ChoicePair.Choice) : compat g a b = compat g b a := by
  simp [compat,Bool.and_comm]

theorem liveRows_mem {wide : CNF Nat} {g : Family} {i : Nat} (hi : i < (liveRows wide g).length)
    {l : Lit} : l ∈ (liveRows wide g)[i] ↔
      l ∈ wide[i]'(by simpa [liveRows] using hi) ∧ (l,l) ∈ g := by
  simp [liveRows]

theorem seed_compat {f : CNF Nat} (alive : (prepare f).1 = false) {l r : Lit}
    (edge : (l,r) ∈ (prepare f).2.2) :
    ProjectedPins.Shared.compatible (GuardImplicationTable.build (base f)) l r = true := by
  have h : (GuardImplicationTable.build (base f)).1 = false := alive
  rw [prepare,h,ite_eq_right Bool.false_ne_true] at edge
  obtain ⟨hl,hr,hit⟩ := pair_mem.mp edge
  rwa [compatible_exact hl hr] at hit

theorem model_seed {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (prepare f).1 = false ∧ Covers (prepare f).2.1.2 a (prepare f).2.2 := by
  have binary : (base f).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  have alive : (GuardImplicationTable.build (base f)).1 = false :=
    Bool.eq_false_iff.mpr fun dead =>
      (GuardImplicationTable.conflict_exact (base_width f)).mp dead ⟨a,binary⟩
  refine ⟨alive,?_⟩
  intro l hl r hr al ar
  change (l,r) ∈ if (GuardImplicationTable.build (base f)).1 then [] else
    pairs (matrix (GuardImplicationTable.build (base f)) (letters (wideRows f)))
      (letters (wideRows f)) (letters (wideRows f))
  rw [alive,ite_eq_right Bool.false_ne_true]
  apply pair_mem.mpr
  refine ⟨hl,hr,?_⟩
  change TwoWideBinaryClosure.Cached.compatible
    (matrix (GuardImplicationTable.build (base f)) (letters (wideRows f))) l r = true
  rw [compatible_exact (show l ∈ letters (wideRows f) from hl) (show r ∈ letters (wideRows f) from hr)]
  exact compatible_from_model (base_width f) binary al ar

/-- True-pair coverage is sufficient to lift any model, while edge containment in
the binary seed is sufficient to restore a common model from a row selection. -/
theorem allocation_exact {f : CNF Nat} {g : Family} (alive : (prepare f).1 = false)
    (sub : g ⊆ (prepare f).2.2)
    (covers : ∀ a,f.eval a = true → Covers (letters (wideRows f)) a g) :
    Alloc (compat g) (liveRows (wideRows f) g) ↔ f.Satisfiable := by
  classical
  let wide := wideRows f
  let rows := liveRows wide g
  have size : rows.length = wide.length := by simp [rows,liveRows]
  constructor
  · rintro ⟨pick,offers,cross⟩
    let pins := (List.finRange rows.length).map fun i => pick i.val
    have pin_member (l : Lit) (hl : l ∈ pins) : ∃ i : Fin rows.length, pick i.val = l := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
      exact ⟨i,rfl⟩
    have allPairs : (ProjectedPins.Shared.check (GuardImplicationTable.build (base f)) pins) = true := by
      have nonempty : (GuardImplicationTable.build (base f)).1 = false := alive
      refine Bool.and_eq_true_iff.mpr ⟨by simp [nonempty],List.all_eq_true.mpr ?_⟩
      intro l hl
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨i,rfl⟩ := pin_member l hl
      obtain ⟨j,rfl⟩ := pin_member r hr
      apply seed_compat alive
      apply sub
      by_cases same : i = j
      · subst j
        exact (liveRows_mem i.isLt |>.mp (offers i)).2
      · exact List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp (cross i j same)).1)
    rw [ProjectedPins.Shared.pairwise_extend (base_width f),ProjectedPins.viable_exact (base_width f)] at allPairs
    obtain ⟨a,binary,kept⟩ := allPairs
    have wideTrue : wide.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
      let j : Fin rows.length := ⟨i,size.symm ▸ hi⟩
      have live := (liveRows_mem j.isLt |>.mp (offers j)).1
      have sees : pick j.val ∈ pins := List.mem_map_of_mem (by simp : j ∈ List.finRange rows.length)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨pick j.val,live,kept _ sees⟩
    exact ⟨a,(partition_eval f a) ▸ (CNF.eval_append ..).trans (Bool.and_eq_true_iff.mpr ⟨binary,wideTrue⟩)⟩
  · rintro ⟨a,model⟩
    have yes : wide.eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
    have choose (i : Fin rows.length) : ∃ l ∈ rows[i.val],a l.1 = l.2 := by
      have bound : i.val < wide.length := size ▸ i.isLt
      have hit := (CNF.eval_eq_true_iff ..).mp yes wide[i.val] (List.getElem_mem bound)
      obtain ⟨l,used,truth⟩ := (Clause.eval_eq_true_iff ..).mp hit
      have scope : l ∈ letters (wideRows f) := letters_mem.mpr ⟨wide[i.val],List.getElem_mem bound,used⟩
      exact ⟨l,(liveRows_mem i.isLt).mpr ⟨used,covers a model l scope l scope truth truth⟩,truth⟩
    let pick (i : Nat) : Lit := if h : i < rows.length then Classical.choose (choose ⟨i,h⟩) else (0,false)
    have picked (i : Fin rows.length) : pick i.val ∈ rows[i.val] ∧ a (pick i.val).1 = (pick i.val).2 := by
      simpa only [pick,dite_eq_left i.isLt] using Classical.choose_spec (choose i)
    have scope (i : Fin rows.length) : pick i.val ∈ letters (wideRows f) := by
      have bound : i.val < wide.length := size ▸ i.isLt
      exact letters_mem.mpr ⟨wide[i.val],List.getElem_mem bound,(liveRows_mem i.isLt |>.mp (picked i).1).1⟩
    refine ⟨pick,fun i => (picked i).1,fun i j _ => ?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr
      (covers a model _ (scope i) _ (scope j) (picked i).2 (picked j).2),
      List.contains_iff_mem.mpr (covers a model _ (scope j) _ (scope i) (picked j).2 (picked i).2)⟩

def withEdges (g : Family) (pool : List ChoicePair.Choice) : ChoicePair.Relation :=
  pool.flatMap fun a => (pool.filter (compat g a)).map (a,·)

def lift (g : Family) (rows : CNF Nat) : ChoicePair.State :=
  let ds := rows.zipIdx
  (ds,withEdges g (ChoicePair.options ds))

theorem mem_withEdges {g : Family} {pool : List ChoicePair.Choice} {a b : ChoicePair.Choice} :
    (a,b) ∈ withEdges g pool ↔ a ∈ pool ∧ b ∈ pool ∧ compat g a b = true := by
  simp only [withEdges,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,hy,rfl,rfl⟩
    exact ⟨hx,hy.1,hy.2⟩
  · rintro ⟨ha,hb,yes⟩
    exact ⟨a,ha,b,⟨hb,yes⟩,rfl,rfl⟩

theorem lift_unique (g : Family) (rows : CNF Nat) : ChoicePair.Unique (lift g rows) := by
  change (rows.zipIdx.map Prod.snd).Nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' _

theorem allocation_model {g : Family} {rows : CNF Nat} (h : Alloc (compat g) rows) :
    ChoicePair.Model (lift g rows) := by
  obtain ⟨pick,offers,cross⟩ := h
  refine ⟨pick,?_,?_⟩
  · intro d hd
    obtain ⟨hi,eq⟩ := read_zip hd
    exact eq ▸ offers ⟨d.2,hi⟩
  · intro d hd e he different
    obtain ⟨hi,eqD⟩ := read_zip hd
    obtain ⟨hj,eqE⟩ := read_zip he
    have apart : (⟨d.2,hi⟩ : Fin rows.length) ≠ ⟨e.2,hj⟩ := fun eq => different (congrArg Fin.val eq)
    let a := ChoicePair.offer d (pick d.2)
    let b := ChoicePair.offer e (pick e.2)
    have ha : a ∈ ChoicePair.options rows.zipIdx := ChoicePair.offer_mem hd (eqD ▸ offers ⟨d.2,hi⟩)
    have hb : b ∈ ChoicePair.options rows.zipIdx := ChoicePair.offer_mem he (eqE ▸ offers ⟨e.2,hj⟩)
    have yes : compat g a b = true := cross ⟨d.2,hi⟩ ⟨e.2,hj⟩ apart
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (mem_withEdges.mpr ⟨ha,hb,yes⟩),
      List.contains_iff_mem.mpr (mem_withEdges.mpr ⟨hb,ha,(compat_symm g a b).symm ▸ yes⟩)⟩

abbrev allocation := SemanticSupport.ChoiceMatching.Relations.Capacity.run
abbrev relaxation := ChoicePair.MatchingRelaxation.refutes

def tryAlloc (wide : CNF Nat) (g : Family) : Option Bool :=
  let rows := liveRows wide g
  (allocation (compat g) rows).orElse fun _ => if relaxation (lift g rows) then some false else none

theorem tryAlloc_exact {wide : CNF Nat} {g : Family} {b : Bool} (hit : tryAlloc wide g = some b) :
    b = true ↔ Alloc (compat g) (liveRows wide g) := by
  cases result : allocation (compat g) (liveRows wide g) with
  | none =>
    by_cases rejected : relaxation (lift g (liveRows wide g)) = true
    · have eq : false = b := by simpa [tryAlloc,result,rejected] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun existsPick =>
        (ChoicePair.MatchingRelaxation.refutes_sound (lift_unique ..) rejected) (allocation_model existsPick))
    · simp [tryAlloc,result,rejected] at hit
  | some x =>
    have eq : x = b := by simpa [tryAlloc,result] using hit
    exact SemanticSupport.ChoiceMatching.Relations.Capacity.run_exact (compat_symm g)
      (result.trans (congrArg some eq))

def inspect (f : CNF Nat) : Option Bool :=
  let p := prepare f
  if p.1 then some false else
    let g := close p.2.1 p.2.2
    if misses p.2.1.1 g then some false else tryAlloc p.2.1.1 g

theorem inspect_rejects {f : CNF Nat} (old : rejects f = true) : inspect f = some false := by
  unfold rejects at old
  rcases Bool.or_eq_true_iff.mp old with dead | missing
  · simp [inspect,dead]
  · cases dead : (prepare f).1 <;> simp [inspect,dead,missing]

theorem inspect_exact {f : CNF Nat} {b : Bool} (hit : inspect f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases alive : (prepare f).1 = false
  · let p := prepare f
    by_cases missing : misses p.2.1.1 (close p.2.1 p.2.2) = true
    · have old : rejects f = true := Bool.or_eq_true_iff.mpr (.inr missing)
      have eq := Option.some.inj ((inspect_rejects old).symm.trans hit)
      subst b
      exact iff_of_false Bool.false_ne_true (rejects_sound old)
    have chosen : tryAlloc p.2.1.1 (close p.2.1 p.2.2) = some b := by
      simpa [inspect,alive,show ¬ misses (prepare f).2.1.1 (close (prepare f).2.1 (prepare f).2.2) = true from missing]
        using hit
    refine (tryAlloc_exact chosen).trans (allocation_exact alive (close_sublist _ _).subset ?_)
    intro a model
    have h := model_seed model
    have wide : (wideRows f).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
    exact close_covers (p := p.2.1) (seed := p.2.2)
      (fun r hr l hl => letters_mem.mpr ⟨r,hr,hl⟩) wide h.2
  · have dead : (prepare f).1 = true := Bool.eq_true_of_not_eq_false alive
    have eq : false = b := Option.some.inj (by simpa [inspect,dead] using hit)
    subst b
    exact iff_of_false Bool.false_ne_true (fun ⟨_,model⟩ => alive (model_seed model).1)

def afterInspect (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (TwoWideBinaryClosure.Cached.decideCNF k cap (enrich f)).orElse fun _ =>
    TwoWideBinaryClosure.Cached.decideCNF k cap f

theorem afterInspect_eq {k cap : Nat} {f : CNF Nat} (openCase : inspect f = none) :
    afterInspect k cap f = WidePairSupport.decideCNF k cap f := by
  have live : rejects f = false := Bool.eq_false_iff.mpr fun old => by
    rw [inspect_rejects old] at openCase
    contradiction
  simp [afterInspect,WidePairSupport.decideCNF,WidePairSupport.attempt,live]

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (inspect f).orElse fun _ => afterInspect k cap f

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : inspect f with
  | none => exact WidePairSupport.decideCNF_exact (by simpa [decideCNF,h,afterInspect_eq h] using hit)
  | some x =>
    have eq : x = b := by simpa [decideCNF,h] using hit
    exact inspect_exact (h.trans (congrArg some eq))

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (prior : WidePairSupport.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases h : inspect f with
  | none => simpa [decideCNF,h,afterInspect_eq h] using prior
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((inspect_exact h).trans (WidePairSupport.decideCNF_exact prior).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.WidePairSupport.Capacity
