import ResidualAffineBoundaryPartialSolver
import ResidualAffinePhaseMaskSeparatorNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCoverSolver

/-! Join all ordinary components through a single relative affine bridge. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PinSummary.ExteriorScope.GuardComponents (Block splitComponents components_cover components_separate outsideNames)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options (words words_exact words_count)

set_option maxHeartbeats 1100000

abbrev Blocks := List (CNF Nat)
abbrev Word := List Bool
abbrev Pool := List Word

def tagRows (f : CNF Nat) : Block := f.map fun r => (r,r)

def parts (f : CNF Nat) : Blocks := (splitComponents (tagRows f)).map (List.map Prod.fst)

theorem parts_cover (f : CNF Nat) : (parts f).flatten.Perm f := by
  have fold (bs : List Block) : (bs.map (List.map Prod.fst)).flatten = bs.flatten.map Prod.fst := by
    induction bs with
    | nil => rfl
    | cons head tail ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  unfold parts
  rw [fold]
  have source : (tagRows f).map Prod.fst = f := by simp [tagRows,List.map_map,Function.comp_def]
  exact ((components_cover (tagRows f)).map Prod.fst).trans (List.Perm.of_eq source)

private theorem names_outside {f : CNF Nat} {b : Block} (used : b ∈ splitComponents (tagRows f)) :
    CNF.vars (b.map Prod.fst) = CanonicalResidual.PinSummary.ExteriorScope.GuardComponents.outsideNames b := by
  simp only [CNF.vars,CanonicalResidual.PinSummary.ExteriorScope.GuardComponents.outsideNames,
    List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r mem
  have inSource := (components_cover (tagRows f)).mem_iff.mp (List.mem_flatten.mpr ⟨b,used,mem⟩)
  obtain ⟨original,_,rfl⟩ := List.mem_map.mp inSource
  rfl

def Apart (bs : Blocks) : Prop := bs.Pairwise fun f g => List.Disjoint f.vars g.vars

theorem parts_apart (f : CNF Nat) : Apart (parts f) := by
  apply List.pairwise_map.mpr
  apply (components_separate (tagRows f)).imp_of_mem
  intro l r hl hr apart
  rw [names_outside hl,names_outside hr]
  exact apart

def scope (bs : Blocks) : List Nat := bs.flatMap CNF.vars

theorem scope_source (f : CNF Nat) {v : Nat} (used : v ∈ f.vars) : v ∈ scope (parts f) := by
  obtain ⟨r,mem,b,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨part,found,inPart⟩ := List.mem_flatten.mp ((parts_cover f).mem_iff.mpr mem)
  exact List.mem_flatMap.mpr ⟨part,found,CNF.mem_vars.mpr ⟨r,inPart,b,lit⟩⟩

def projectBoards (F : Equations) (bs : Blocks) : List State :=
  bs.map fun f => (Separator.leftBoard F f.vars,f)

def mergeBoards (ps : List State) : Equations := ps.flatMap Prod.fst

def bridge (F : Equations) (ps : List State) : Equations := AffineRelativeBasis.select (mergeBoards ps) F

theorem bridge_minimal {F alternative : Equations} (bs : Blocks) (live : XORSAT.Satisfiable F)
    (exactness : AffineRelativeBasis.Presents (mergeBoards (projectBoards F bs)) F alternative) :
    (bridge F (projectBoards F bs)).length ≤ alternative.length := by
  obtain ⟨a,model⟩ := live
  have localFit : (mergeBoards (projectBoards F bs)).Holds a := by
    intro e member
    obtain ⟨p,inPlan,chosen⟩ := List.mem_flatMap.mp member
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp inPlan
    exact ((AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,model⟩) e chosen
  exact AffineRelativeBasis.select_minimal _ _ _ ⟨a,(holds_append ..).mpr ⟨model,localFit⟩⟩ exactness

def addWord (u v : Word) : Word := List.zipWith (· + ·) u v

def zero (rows : Equations) : Word := rows.map fun _ => false

def target (rows : Equations) : Word := rows.map AffineEquation.rhs

def signature (rows : Equations) (ns : List Nat) (a : Assignment) : Word := Separator.signature ns rows a

theorem signature_length (rows : Equations) (ns : List Nat) (a : Assignment) :
    (signature rows ns a).length = rows.length := List.length_map ..

theorem addWord_length {u v : Word} {n : Nat} (hu : u.length = n) (hv : v.length = n) :
    (addWord u v).length = n := by simp [addWord,hu,hv]

private theorem parity_splice (vs left right : List Nat) (a b : Assignment)
    (apart : List.Disjoint left right) :
    (((vs.filter (left ++ right).contains).map (fun v => if v ∈ left then a v else b v)).sum : Bool) =
      ((vs.filter left.contains).map a).sum + ((vs.filter right.contains).map b).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases seen : v ∈ left
    · have absent : v ∉ right := fun hr => (List.disjoint_left.mp apart) seen hr
      simp [seen,absent,ih,add_assoc]
    · by_cases other : v ∈ right
      · simp [seen,other,ih]
        ac_rfl
      · simp [seen,other,ih]

theorem signature_splice (rows : Equations) (left right : List Nat) (a b : Assignment)
    (apart : List.Disjoint left right) :
    signature rows (left ++ right) (fun v => if v ∈ left then a v else b v) =
      addWord (signature rows left a) (signature rows right b) := by
  induction rows with
  | nil => rfl
  | cons r tail ih =>
    exact congrArg₂ List.cons (parity_splice r.vars left right a b apart) ih

theorem signature_congr (rows : Equations) (ns : List Nat) {a b : Assignment} (same : ∀ v ∈ ns,a v = b v) :
    signature rows ns a = signature rows ns b := by
  apply List.map_congr_left
  intro e _
  congr 1
  exact List.map_congr_left fun v used => same v (List.contains_iff_mem.mp (List.mem_filter.mp used).2)

theorem signature_full {rows : Equations} {ns : List Nat} (within : Support.Local ns rows) (a : Assignment) :
    signature rows ns a = target rows ↔ rows.Holds a := by
  induction rows with
  | nil => simp [signature,Separator.signature,target,AffineSystem.Holds]
  | cons r tail ih =>
    have keep : Separator.leftVars ns r = r.vars :=
      List.filter_eq_self.mpr fun v hv => List.contains_iff_mem.mpr (within r List.mem_cons_self hv)
    have tailScope : Support.Local ns tail := fun e he => within e (List.mem_cons_of_mem _ he)
    simp only [signature,Separator.signature,target,List.map_cons,List.cons.injEq,keep,
      AffineSystem.Holds,List.forall_mem_cons,AffineEquation.Holds] at ih ⊢
    exact and_congr Iff.rfl (ih tailScope)

def Local (rows : Equations) (p : State) (w : Word) : Prop :=
  ∃ a, AffineUnitPropagation.Holds p a ∧ signature rows p.2.vars a = w

def Reach (rows : Equations) (allowed : State → Word → Prop) : List State → Word → Prop
  | [], w => w = zero rows
  | p :: ps, w => ∃ u v, allowed p u ∧ Reach rows allowed ps v ∧ w = addWord u v

def StateScope (ps : List State) : Prop := ∀ p ∈ ps, Support.Local p.2.vars p.1

def JointFit (ps : List State) (a : Assignment) : Prop := ∀ p ∈ ps, AffineUnitPropagation.Holds p a

theorem local_reach (rows : Equations) (ps : List State)
    (within : StateScope ps) (apart : Apart (ps.map Prod.snd)) (w : Word) :
    Reach rows (Local rows) ps w ↔ ∃ a, JointFit ps a ∧ signature rows (scope (ps.map Prod.snd)) a = w := by
  induction ps generalizing w with
  | nil =>
    have sig0 (a : Assignment) : signature rows (scope ([] : Blocks)) a = zero rows := by
      have empty (v : List Nat) : v.filter ([].contains) = [] := List.filter_eq_nil_iff.mpr (by simp)
      simp only [signature,Separator.signature,Separator.leftVars,scope,List.flatMap_nil,empty,List.map_nil,
        List.sum_nil,Bool.zero_eq_false,zero]
    constructor
    · intro eq
      exact ⟨fun _ => false,fun _ mem => (List.not_mem_nil mem).elim,(sig0 _).trans eq.symm⟩
    · rintro ⟨a,_,eq⟩
      exact eq.symm.trans (sig0 a)
  | cons p ps ih =>
    have head : Support.Local p.2.vars p.1 := within p List.mem_cons_self
    have tailScope : StateScope ps := fun f hf => within f (List.mem_cons_of_mem _ hf)
    have separate := List.pairwise_cons.mp apart
    have disjoint : List.Disjoint p.2.vars (scope (ps.map Prod.snd)) := by
      apply List.disjoint_left.mpr
      intro v onHead inTail
      obtain ⟨f,hf,used⟩ := List.mem_flatMap.mp inTail
      exact (List.disjoint_left.mp (separate.1 f hf)) onHead used
    constructor
    · rintro ⟨u,v,⟨a,ha,sa⟩,rest,rfl⟩
      obtain ⟨b,hb,sb⟩ := (ih tailScope separate.2 v).mp rest
      let model (x : Nat) := if x ∈ p.2.vars then a x else b x
      have transfer {s : State} {x y : Assignment} (scope : Support.Local s.2.vars s.1)
          (same : ∀ v ∈ s.2.vars,x v = y v) : AffineUnitPropagation.Holds s x ↔ AffineUnitPropagation.Holds s y := by
        exact and_congr (Support.holds_agree scope same) (by rw [CNF.eval_congr same])
      refine ⟨model,?_,?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | later
        · exact (transfer head (fun _ used => (ite_eq_left used).symm)).mp ha
        · have apartF := List.disjoint_left.mp (separate.1 f.2 (List.mem_map_of_mem later))
          exact (transfer (tailScope f later) (fun _ used => (ite_eq_right (fun h => apartF h used)).symm)).mp (hb f later)
      · rw [← sa,← sb]
        exact signature_splice rows p.2.vars (scope (ps.map Prod.snd)) a b disjoint
    · rintro ⟨a,all,eq⟩
      let u := signature rows p.2.vars a
      let v := signature rows (scope (ps.map Prod.snd)) a
      refine ⟨u,v,⟨a,all p List.mem_cons_self,rfl⟩,(ih tailScope separate.2 v).mpr
        ⟨a,fun f mem => all f (List.mem_cons_of_mem _ mem),rfl⟩,?_⟩
      have splice := signature_splice rows p.2.vars (scope (ps.map Prod.snd)) a a disjoint
      have same : (fun x => if x ∈ p.2.vars then a x else a x) = a := by funext x; split_ifs <;> rfl
      rw [same] at splice
      exact eq.symm.trans splice

def bridgeNamesCovered (F : Equations) (bs : Blocks) : Prop := Support.Local (scope bs) F

theorem bridge_reach {F : Equations} {bs : Blocks} (apart : Apart bs) (covered : bridgeNamesCovered F bs) :
    let ps := projectBoards F bs
    let rs := bridge F ps
    Reach rs (Local rs) ps (target rs) ↔ Satisfiable (F,bs.flatten) := by
  let ps := projectBoards F bs
  let rs := bridge F ps
  have names : ps.map Prod.snd = bs := by simp [ps,projectBoards,List.map_map,Function.comp_def]
  have within : StateScope ps := by
    intro p hp
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hp
    exact fun _ he _ hv => Separator.leftBoard_support he hv
  have relative : Support.Local (scope bs) rs := by
    intro e he
    have sub : rs.Sublist F.reverse := AffineRelativeBasis.select_sublist ..
    exact covered e (List.mem_reverse.mp (sub.subset he))
  have localFit (a : Assignment) : JointFit ps a ↔ (mergeBoards ps).Holds a ∧ CNF.eval a bs.flatten = true := by
    simp only [JointFit,AffineUnitPropagation.Holds,mergeBoards,AffineSystem.Holds,List.forall_mem_flatMap]
    simp only [ps,projectBoards,List.forall_mem_map,List.flatten_eq_flatMap,CNF.eval_flatMap_eq_true_iff,id_eq]
    constructor
    · exact fun all => ⟨fun f hf => (all f hf).1,fun f hf => (all f hf).2⟩
    · exact fun ⟨a,b⟩ f hf => ⟨a f hf,b f hf⟩
  change Reach rs (Local rs) ps (target rs) ↔ _
  rw [local_reach rs ps within (by simpa only [names] using apart)]
  constructor
  · rintro ⟨a,localModel,sig⟩
    have models := (localFit a).mp localModel
    have equation : rs.Holds a := (signature_full relative a).mp (names ▸ sig)
    exact ⟨a,(AffineRelativeBasis.select_exact _ _ a models.1).mp equation,models.2⟩
  · rintro ⟨a,full,body⟩
    have base : (mergeBoards ps).Holds a := by
      intro e mem
      obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp mem
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hp
      exact ((AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,full⟩) e he
    have sig := (signature_full relative a).mpr ((AffineRelativeBasis.select_exact _ _ a base).mpr full)
    exact ⟨a,(localFit a).mpr ⟨base,body⟩,names.symm ▸ sig⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
