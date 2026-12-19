import ResidualSemanticSupportPairConnected
import ResidualContextualBinaryFixedHardness
import ResidualUniqueAutarky

/-! Exact duplicate removal repairs a syntactic failure of signed-pair projection.
    A distinct-support padded image remains a fixed point even after duplicate removal. -/
namespace CanonicalResidual.SemanticSupport.PairComponents.Barrier

open Cslib Cslib.Logic.PL Cslib.Complexity DistinctSupports
open ContextualBinaryPivot.Padding (address address_inj attach block template)

theorem dedup_sat (f : CNF Nat) : CNF.Satisfiable f.dedup ↔ f.Satisfiable := by
  simp only [CNF.Satisfiable,AutarkyProfile.dedup_eval]

def normalizedProject (f : CNF Nat) : CNF Nat := project f.dedup

theorem normalizedProject_exact (f : CNF Nat) (a : Nat → Bool) :
    (normalizedProject f).eval a = true ↔
      ∃ w : Nat → Bool, (∀ v, v ∉ frozen f.dedup → w v = a v) ∧ f.eval w = true := by
  simpa only [normalizedProject,AutarkyProfile.dedup_eval] using project_exact f.dedup a

theorem normalizedProject_doubled (f : CNF Nat) : normalizedProject (f ++ f) = normalizedProject f := by
  rw [normalizedProject,normalizedProject,(List.Subset.refl f).dedup_append_right]

private theorem template_rows : ∀ i : Fin 7,
    ∃ r ∈ template, ∃ s ∈ template,
      r ≠ s ∧ (i,false) ∈ r ∧ (i,false) ∈ s ∧ (i,true) ∉ r ∧ (i,true) ∉ s := by
  have check : ∀ i : Fin 7, (template.any fun r => template.any fun s =>
    decide (r ≠ s ∧ (i,false) ∈ r ∧ (i,false) ∈ s ∧ (i,true) ∉ r ∧ (i,true) ∉ s)) = true :=
    by decide +kernel
  intro i
  obtain ⟨r,hr,yes⟩ := List.any_eq_true.mp (check i)
  obtain ⟨s,hs,good⟩ := List.any_eq_true.mp yes
  exact ⟨r,hr,s,hs,of_decide_eq_true good⟩

private theorem relabel_literal {i : Fin 7} {v : Nat} {r : Clause (Fin 7)} {b : Bool} :
    (address v i,b) ∈ r.relabel (address v) ↔ (i,b) ∈ r := by
  simp only [Clause.relabel,List.mem_map]
  constructor
  · rintro ⟨⟨j,s⟩,hr,eq⟩
    change (address v j,s) = (address v i,b) at eq
    obtain ⟨hj,hs⟩ := Prod.mk.inj eq
    obtain rfl := (address_inj hj).2
    subst s
    exact hr
  · exact fun hr => ⟨(i,b),hr,rfl⟩

private theorem signed_address_inj (v : Nat) :
    Function.Injective (fun l : Literal (Fin 7) => (address v l.1,l.2)) := by
  rintro ⟨i,s⟩ ⟨j,b⟩ eq
  obtain ⟨first,second⟩ := Prod.mk.inj eq
  exact Prod.ext (address_inj first).2 second

private theorem two_le_length {A : Type} {xs : List A} {r s : A}
    (hr : r ∈ xs) (hs : s ∈ xs) (separate : r ≠ s) : 2 ≤ xs.length := by
  cases xs with
  | nil => simp at hr
  | cons x xs =>
    cases xs with
    | nil => simp_all
    | cons y ys => simp

private theorem protecting_rows {f : CNF Nat} {w : Nat} (hw : w ∈ CNF.vars (attach f).dedup) :
    ∃ r ∈ (attach f).dedup, ∃ s ∈ (attach f).dedup,
      r ≠ s ∧ (w,false) ∈ r ∧ (w,false) ∈ s ∧ (w,true) ∉ r ∧ (w,true) ∉ s := by
  have old : w ∈ (attach f).vars := by
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hw
    exact CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,b,hl⟩
  obtain ⟨v,hv,i,rfl⟩ := ContextualBinaryPivot.Padding.vars_address old
  obtain ⟨r,hr,s,hs,ne,rn,sn,rp,sp⟩ := template_rows i
  have stay (a : Clause (Fin 7)) (ha : a ∈ template) : a.relabel (address v) ∈ (attach f).dedup :=
    List.mem_dedup.mpr (ContextualBinaryPivot.Padding.attached_block hv (List.mem_map_of_mem ha))
  have sep : r.relabel (address v) ≠ s.relabel (address v) := by
    intro eq
    apply ne
    exact (List.map_inj_right (signed_address_inj v)).mp eq
  exact ⟨_,stay r hr,_,stay s hs,sep,relabel_literal.mpr rn,relabel_literal.mpr sn,
    fun h => rp (relabel_literal.mp h),fun h => sp (relabel_literal.mp h)⟩

theorem padded_count {f : CNF Nat} {v : Nat} (used : v ∈ CNF.vars (attach f).dedup) :
    2 ≤ SinglePairPivot.rowCount (attach f).dedup (v,false) := by
  obtain ⟨r,hr,s,hs,ne,rn,sn,_,_⟩ := protecting_rows used
  rw [SinglePairPivot.rowCount,List.countP_eq_length_filter]
  exact two_le_length
    (List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr rn⟩)
    (List.mem_filter.mpr ⟨hs,List.contains_iff_mem.mpr sn⟩) ne

theorem padded_phase {f : CNF Nat} {v : Nat} (used : v ∈ CNF.vars (attach f).dedup) :
    2 ≤ (BoundedPivot.phase ((attach f).dedup,v) true).length := by
  obtain ⟨r,hr,s,hs,ne,rn,sn,rp,sp⟩ := protecting_rows used
  rw [BoundedPivot.phase,CNF.restrict,List.length_map]
  change 2 ≤ ((((attach f).dedup.filter (PairProjection.touches (v,v))).filter
    fun c => decide ((v,true) ∉ c))).length
  exact two_le_length
    (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hr,(SinglePairPivot.touches_iff _ _).mpr (.inl rn)⟩,
      decide_eq_true rp⟩)
    (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hs,(SinglePairPivot.touches_iff _ _).mpr (.inl sn)⟩,
      decide_eq_true sp⟩) ne

theorem padded_frozen (f : CNF Nat) : frozen (attach f).dedup = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro v hv yes
  have few := beq_iff_eq.mp ((Bool.and_eq_true_iff.mp yes).1)
  have many := padded_count (CNF.mem_distinctVars.mp hv)
  omega

theorem padded_project (f : CNF Nat) : project (attach f).dedup = (attach f).dedup := by
  rw [project,padded_frozen]
  rfl

theorem padded_pick (f : CNF Nat) : SinglePairPivot.pick (attach f).dedup = none := by
  apply List.find?_eq_none.mpr
  intro v hv yes
  have few := (SinglePairPivot.eligible_iff _).mp yes true
  have many := padded_phase hv
  omega

theorem padded_prepare (f : CNF Nat) : SinglePairPivot.prepare (attach f).dedup = (attach f).dedup := by
  have fixed : SinglePairPivot.reduce (attach f).dedup = (attach f).dedup := by
    simp [SinglePairPivot.reduce,padded_pick]
  rw [SinglePairPivot.prepare,Function.iterate_fixed fixed]

private def erasePivot {V : Type} [DecidableEq V] (v : V) (r : Clause V) : Clause V :=
  r.filter fun l => decide (l.1 ≠ v)

private theorem template_wide (i : Fin 7) :
    ∃ r ∈ template, ∃ s ∈ template, (i,true) ∈ r ∧ (i,false) ∉ r ∧
      (i,false) ∈ s ∧ (i,true) ∉ s ∧ ((erasePivot i r ++ erasePivot i s).dedup).length = 4 := by
  have check : ∀ j : Fin 7, (template.any fun r => template.any fun s =>
    decide ((j,true) ∈ r ∧ (j,false) ∉ r ∧ (j,false) ∈ s ∧ (j,true) ∉ s ∧
      ((erasePivot j r ++ erasePivot j s).dedup).length = 4)) = true := by decide +kernel
  obtain ⟨r,hr,yes⟩ := List.any_eq_true.mp (check i)
  obtain ⟨s,hs,good⟩ := List.any_eq_true.mp yes
  exact ⟨r,hr,s,hs,of_decide_eq_true good⟩

private theorem phase_row {f : CNF Nat} {v : Nat} {r : Clause Nat} {b : Bool}
    (seen : r ∈ f) (opposite : (v,!b) ∈ r) (missing : (v,b) ∉ r) :
    erasePivot v r ∈ BoundedPivot.phase (f,v) b := by
  rw [BoundedPivot.phase,CNF.restrict]
  apply List.mem_map.mpr
  refine ⟨r,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨seen,
    (SinglePairPivot.touches_iff v r).mpr (by cases b <;> simp_all)⟩,decide_eq_true missing⟩,?_⟩
  apply List.filter_congr
  rintro ⟨w,s⟩ hit
  by_cases eq : w = v
  · subst w
    have sign : s = !b := by cases s <;> cases b <;> simp_all
    simp [sign]
  · simp [eq]

private theorem erase_relabel (v : Nat) (i : Fin 7) (r : Clause (Fin 7)) :
    erasePivot (address v i) (r.relabel (address v)) = (erasePivot i r).relabel (address v) := by
  unfold erasePivot Clause.relabel
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro l _
  have same : address v l.1 = address v i ↔ l.1 = i :=
    ⟨fun eq => (address_inj eq).2,congrArg (address v)⟩
  simp [same]

theorem padded_wide {f : CNF Nat} {v : Nat} (used : v ∈ CNF.vars (attach f).dedup) :
    ∃ r ∈ BoundedPivot.summary ((attach f).dedup,v), r.length = 4 := by
  have old : v ∈ (attach f).vars := by
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
    exact CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,b,hl⟩
  obtain ⟨owner,haveOwner,i,rfl⟩ := ContextualBinaryPivot.Padding.vars_address old
  obtain ⟨r,hr,s,hs,rp,rn,sn,sp,width⟩ := template_wide i
  have stay (a : Clause (Fin 7)) (ha : a ∈ template) : a.relabel (address owner) ∈ (attach f).dedup :=
    List.mem_dedup.mpr (ContextualBinaryPivot.Padding.attached_block haveOwner (List.mem_map_of_mem ha))
  let left := (erasePivot i r).relabel (address owner)
  let right := (erasePivot i s).relabel (address owner)
  have leftMem : left ∈ BoundedPivot.phase ((attach f).dedup,address owner i) false := by
    have good := phase_row (b := false) (stay r hr) (relabel_literal.mpr rp)
      (fun h => rn (relabel_literal.mp h))
    simpa only [left,erase_relabel] using good
  have rightMem : right ∈ BoundedPivot.phase ((attach f).dedup,address owner i) true := by
    have good := phase_row (b := true) (stay s hs) (relabel_literal.mpr sn)
      (fun h => sp (relabel_literal.mp h))
    simpa only [right,erase_relabel] using good
  refine ⟨(left ++ right).dedup, List.mem_map_of_mem (List.mem_flatMap.mpr
    ⟨left,leftMem,List.mem_map_of_mem rightMem⟩),?_⟩
  let send (l : Literal (Fin 7)) : Literal Nat := (address owner l.1,l.2)
  change (((erasePivot i r).map send ++ (erasePivot i s).map send).dedup).length = 4
  rw [← List.map_append,List.dedup_map_of_injective (signed_address_inj owner),List.length_map,width]

theorem padded_bounded_pick (f : CNF Nat) : BoundedPivot.pick (attach f).dedup = none := by
  apply List.find?_eq_none.mpr
  intro v hv accepted
  obtain ⟨r,inSummary,width⟩ := padded_wide hv
  unfold BoundedPivot.admissible at accepted
  split at accepted
  · have cap := of_decide_eq_true (List.all_eq_true.mp accepted r inSummary)
    omega
  · contradiction

theorem padded_exact (f : CNF Nat) (a : Nat → Bool) : f.eval a = true ↔
    ∃ b : Nat → Bool, (∀ v, b (ContextualBinaryPivot.Padding.center v) = a v) ∧
      CNF.eval b (attach f).dedup = true := by
  simpa only [AutarkyProfile.dedup_eval] using ContextualBinaryPivot.Padding.attach_exact f a

theorem padded_shape {f : CNF Nat} (shape : DistinctThree f) : DistinctThree (attach f).dedup := by
  have h := ContextualBinaryPivot.Padding.attach_distinct shape
  simpa only [DistinctThree,List.mem_dedup] using h

open Turing.MultiTapeTM ComputableInPolyTime

theorem normalizedProject_poly : ComputableInPolyTime normalizedProject encCNF encCNF :=
  project_poly.comp AutarkyProfile.uniqueRows_poly

def reduce (f : CNF Nat) : CNF Nat := (ContextualBinaryPivot.Padding.reduce f).dedup

theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  AutarkyProfile.uniqueRows_poly.comp ContextualBinaryPivot.Padding.reduce_poly

def Promise (f : CNF Nat) : Prop :=
  DistinctThree f ∧ f.Nodup ∧ frozen f = [] ∧ SinglePairPivot.pick f = none ∧ BoundedPivot.pick f = none

theorem reduce_promised (f : CNF Nat) : Promise (reduce f) :=
  ⟨padded_shape (SupportBlindReduction.reduceThreeSAT_shape f),List.nodup_dedup _,
    padded_frozen _,padded_pick _,padded_bounded_pick _⟩

theorem reduce_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ (reduce f).Satisfiable :=
  (ContextualBinaryPivot.Padding.reduce_exact f).trans (dedup_sat _).symm

def FixedSAT : Set (CNF Nat) := {f | Promise f ∧ f.Satisfiable}

theorem fixedSAT_hard : NPHard encCNF FixedSAT := by
  apply ThreeSAT_npHard.trans ⟨reduce,reduce_poly,?_⟩
  intro f
  change f ∈ ThreeSAT ↔ Promise (reduce f) ∧ (reduce f).Satisfiable
  rw [and_iff_right (reduce_promised f)]
  exact reduce_exact f

theorem P_eq_NP_of_fixed_decider (check : CNF Nat → Bool)
    (poly : ComputableInPolyTime check encCNF encBool)
    (correct : ∀ f, Promise f → (check f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (check ∘ reduce) (poly.comp reduce_poly)
    (fun f => (correct _ (reduce_promised f)).trans (reduce_exact f).symm) enc

def attempt (f : CNF Nat) : Option Bool := solve f.dedup

theorem attempt_sound {f : CNF Nat} {b : Bool} (h : attempt f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_sound h).trans (dedup_sat f)

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  solve_poly.comp AutarkyProfile.uniqueRows_poly

def solveWithDedup (f : CNF Nat) : Option Bool :=
  (solve f).orElse (fun _ => attempt f)

theorem solveWithDedup_sound {f : CNF Nat} {b : Bool} (h : solveWithDedup f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h₁ : solve f with
  | none => exact attempt_sound (by simpa [solveWithDedup,h₁] using h)
  | some a => exact solve_sound (h₁.trans (by simpa [solveWithDedup,h₁] using h))

theorem solveWithDedup_poly : ComputableInPolyTime solveWithDedup encCNF (encOption encBool) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) solve_poly attempt_poly
    ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq fun f => by cases h : solve f <;> simp [solveWithDedup,h]

theorem solveWithDedup_preserves {f : CNF Nat} {b : Bool} (found : solve f = some b) :
    solveWithDedup f = some b := by simp [solveWithDedup,found]

private def fork : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(100,true)],[(1,false)],[(2,false)]]

theorem duplicate_control :
    project (fork ++ fork) = fork ++ fork ∧ normalizedProject (fork ++ fork) = [[(100,true)]] ∧
      solve (fork ++ fork) = none ∧ solveWithDedup (fork ++ fork) = some true := by decide

private def rephaseBlock (offset : Nat) : CNF Nat :=
  ContextualBinaryPivot.signCycle.map fun r =>
    r.map fun l => (offset+l.1, if l.1 == 1 || l.1 == 3 then !l.2 else l.2)

def pairedBlocks : CNF Nat := rephaseBlock 0 ++ rephaseBlock 7

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 20000 in
theorem distinct_control :
    pairedBlocks.Nodup ∧ project pairedBlocks = pairedBlocks ∧
      SinglePairPivot.pick pairedBlocks = none ∧ BoundedPivot.pick pairedBlocks = none ∧
      pairedBlocks.eval (fun v => v == 1 || v == 3 || v == 8 || v == 10) = true ∧
      solveWithDedup pairedBlocks = none := by decide +kernel

end CanonicalResidual.SemanticSupport.PairComponents.Barrier
