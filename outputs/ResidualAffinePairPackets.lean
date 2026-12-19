import ResidualCoveredPairClosure
import ResidualAffineBoundaryCoverNative
import ResidualAffineRelativeBasisNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffinePairPackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open GuardComponents (Block Query components_separate glue_exteriors)
open PrivatePivotBinaryInterface (blocks raw raw_eval inside_kept raw_blocks_eval binary)
open TwoNameComponentQuotient (Names exterior)
open BinaryComponentInterface (inside)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover
  (Four phases Members ScopedBinary Represents)

set_option maxHeartbeats 2550000
set_option maxRecDepth 15500

abbrev Ends := Nat × Nat
abbrev Sheet := Four × Names

abbrev affineCheck := PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.check

def ends (b : Block) : Option Ends :=
  match exterior b with
  | [v] => some (v,v)
  | [v,w] => some (v,w)
  | _ => none

theorem ends_exact {b : Block} {p : Ends} (hit : ends b = some p) :
    p.1 ∈ exterior b ∧ p.2 ∈ exterior b ∧ ∀ v ∈ exterior b,v = p.1 ∨ v = p.2 := by
  unfold ends at hit
  split at hit
  · rename_i v list
    obtain rfl := (Option.some.inj hit).symm
    simp [list]
  · rename_i v w list
    obtain rfl := (Option.some.inj hit).symm
    simp [list]
  · contradiction

def cell (f : CNF Nat) (p : Ends) (x y : Bool) : CNF Nat :=
  (f.restrict p.1 x).restrict p.2 y

def four (b : Block) (p : Ends) : Four :=
  ((cell (raw b) p false false,cell (raw b) p false true),
    (cell (raw b) p true false,cell (raw b) p true true))

theorem four_exact (b : Block) (p : Ends) (a : Nat → Bool) :
    Members (phases (four b p)) a ↔ CoveredPairProjection.Projected (raw b,p) a := by
  have arrays : Members (phases (four b p)) a ↔ ∃ s t : Bool, (cell (raw b) p s t).eval a = true := by
    simp only [Members,phases,four,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨f,rfl | rfl | rfl | rfl,yes⟩
      · exact ⟨false,false,yes⟩
      · exact ⟨false,true,yes⟩
      · exact ⟨true,false,yes⟩
      · exact ⟨true,true,yes⟩
    · rintro ⟨s,t,yes⟩
      refine ⟨cell (raw b) p s t,?_,yes⟩
      cases s <;> cases t <;> simp
  rw [arrays]
  simp only [cell,CNF.eval_restrict,CoveredPairProjection.Projected]
  constructor
  · rintro ⟨s,t,yes⟩
    exact ⟨_,fun v l r => by rw [Function.update_of_ne l,Function.update_of_ne r],yes⟩
  · rintro ⟨w,agrees,yes⟩
    refine ⟨w p.1,w p.2,?_⟩
    have same : Function.update (Function.update a p.2 (w p.2)) p.1 (w p.1) = w := by
      funext v
      by_cases left : v = p.1
      · subst v
        simp
      by_cases right : v = p.2
      · subst v
        simp [Function.update_of_ne left]
      simp [Function.update_of_ne left,Function.update_of_ne right,(agrees v left right).symm]
    simpa only [same] using yes

theorem raw_vars {b : Block} {v : Nat} (h : v ∈ (raw b).vars) :
    v ∈ inside b ∨ v ∈ exterior b := by
  obtain ⟨c,hc,s,hl⟩ := CNF.mem_vars.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  rcases List.mem_append.mp hl with left | right
  · exact Or.inl (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem left⟩))
  · exact Or.inr (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem right⟩))

private theorem cell_vars {f : CNF Nat} {p : Ends} {s t : Bool} {v : Nat}
    (used : v ∈ (cell f p s t).vars) : v ∈ f.vars ∧ v ≠ p.1 ∧ v ≠ p.2 := by
  obtain ⟨r,hr,k,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨mid,hm,_,out⟩ := CNF.mem_restrict.mp hr
  obtain ⟨old,ho,_,before⟩ := CNF.mem_restrict.mp hm
  have inMid : (v,k) ∈ mid := by rw [← out] at hl; exact (List.mem_filter.mp hl).1
  have inOld : (v,k) ∈ old := by
    have seen := inMid
    rw [← before] at seen
    exact (List.mem_filter.mp seen).1
  refine ⟨CNF.mem_vars.mpr ⟨old,ho,k,inOld⟩,?_,?_⟩
  · intro eq
    have h : v ∈ (f.restrict p.1 s).vars := CNF.mem_vars.mpr ⟨mid,hm,k,inMid⟩
    rw [eq] at h
    exact CNF.notMem_vars_restrict f p.1 s h
  · intro eq
    rw [eq] at used
    exact CNF.notMem_vars_restrict (f.restrict p.1 s) p.2 t used

private theorem four_cell {b : Block} {p : Ends} {f : CNF Nat}
    (used : f ∈ phases (four b p)) : ∃ x y : Bool, f = cell (raw b) p x y := by
  simp only [phases,four,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact ⟨false,false,rfl⟩
  · exact ⟨false,true,rfl⟩
  · exact ⟨true,false,rfl⟩
  · exact ⟨true,true,rfl⟩

theorem four_scope {b : Block} {p : Ends} {f : CNF Nat}
    (hit : ends b = some p) (used : f ∈ phases (four b p)) : f.vars ⊆ inside b := by
  intro v hv
  obtain ⟨s,t,rfl⟩ := four_cell used
  obtain ⟨old,left,right⟩ := cell_vars hv
  exact (raw_vars old).resolve_right (fun hl => ((ends_exact hit).2.2 v hl).elim left right)

theorem ends_outside {q : Query} {b : Block} (hb : b ∈ blocks q) {v : Nat}
    (found : v ∈ exterior b) : v ∉ q.2 := by
  obtain ⟨r,hr,known⟩ := List.mem_flatMap.mp (List.mem_dedup.mp found)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp known
  obtain ⟨c,hc,rfl⟩ := PrivatePivotBinaryInterface.origin hb hr
  simpa [List.contains_iff_mem] using (List.mem_filter.mp hl).2

theorem report_relation {q : Query} {b : Block} {p : Ends} (hb : b ∈ blocks q)
    (hit : ends b = some p) (x : Nat → Bool) :
    Members (phases (four b p)) x ↔ ∃ a, GuardComponents.accepts b x a := by
  rw [four_exact]
  obtain ⟨left,right,cover⟩ := ends_exact hit
  have leftOff := ends_outside hb left
  have rightOff := ends_outside hb right
  constructor
  · rintro ⟨w,agrees,model⟩
    refine ⟨w,(raw_eval hb x w).mp ?_⟩
    have same : (raw b).eval (blend q.2 x w) = (raw b).eval w := by
      apply CNF.eval_congr
      intro v _
      by_cases pinned : v ∈ q.2
      · have eq := agrees v (fun h => leftOff (h ▸ pinned)) (fun h => rightOff (h ▸ pinned))
        simp [blend,pinned,eq]
      · simp [blend,pinned]
    exact same.trans model
  · rintro ⟨a,model⟩
    let w (v : Nat) := if v = p.1 ∨ v = p.2 then a v else x v
    refine ⟨w,fun v h k => by simp [w,h,k],?_⟩
    have same : (raw b).eval w = (raw b).eval (blend q.2 x a) := by
      apply CNF.eval_congr
      intro v hv
      rcases raw_vars hv with inner | outer
      · have pinned := inside_kept hb inner
        have no : ¬ (v = p.1 ∨ v = p.2) := by rintro (h | h) <;> subst v <;> contradiction
        simp [w,blend,pinned,no]
      · simp [w,blend,ends_outside hb outer,cover v outer]
    exact same.trans ((raw_eval hb x a).mpr model)

def narrow (s : Sheet) : Bool := SemanticJointPivot.allBinary (phases s.1)

def prune (s : Sheet) : List (CNF Nat) := JointPivot.prune (phases s.1)

def ordinary (s : Sheet) : Option (CNF Nat) :=
  (CoveredPairProjection.absorber (prune s)).orElse (fun _ => JointPhaseHull.checked (prune s))

def recognize (s : Sheet) : Option State :=
  if narrow s then
    ((ordinary s).map ([],·)).orElse (fun _ => (affineCheck s).map (·,[])) else none

def Models (s : State) (x : Nat → Bool) : Prop := s.1.Holds x ∧ s.2.eval x = true

theorem ordinary_exact {s : Sheet} {g : CNF Nat} (built : ordinary s = some g) :
    (∀ r ∈ g,r.length ≤ 2) ∧ ∀ x,(g.eval x = true ↔ Members (phases s.1) x) := by
  have reduction x := JointPivot.prune_eval (phases s.1) x
  cases hit : CoveredPairProjection.absorber (prune s) with
  | none =>
    have found : JointPhaseHull.checked (prune s) = some g := by simpa [ordinary,hit] using built
    exact ⟨fun r hr => JointPhaseHull.hull_binary r ((JointPhaseHull.checked_sublist found).subset hr),
      fun x => (JointPhaseHull.checked_exact found x).trans (reduction x)⟩
  | some h =>
    have eq : h = g := by simpa [ordinary,hit] using built
    subst g
    obtain ⟨_,thin,exact_⟩ := CoveredPairProjection.absorber_exact hit
    exact ⟨thin,fun x => (exact_ x).trans (reduction x)⟩

theorem recognize_exact {s : Sheet} {g : State} (inside : ∀ f ∈ phases s.1,f.vars ⊆ s.2)
    (built : recognize s = some g) :
    (∀ r ∈ g.2,r.length ≤ 2) ∧ ∀ x,Models g x ↔ Members (phases s.1) x := by
  unfold recognize at built
  split at built
  · rename_i ready
    cases hit : ordinary s with
    | some f =>
      have eq : (([],f) : State) = g := by simpa [hit] using built
      subst g
      obtain ⟨width,exact_⟩ := ordinary_exact hit
      exact ⟨width,fun x => by simpa [Models,AffineSystem.Holds] using exact_ x⟩
    | none =>
      have result : (affineCheck s).map (fun F => ((F,[]) : State)) = some g := by
        simpa [hit] using built
      obtain ⟨F,hF,rfl⟩ := Option.map_eq_some_iff.mp result
      have shape : ScopedBinary s.2 (phases s.1) := fun f hf => ⟨inside f hf,fun r hr =>
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ready f hf) r hr)⟩
      exact ⟨by simp,fun x => by simpa [Models] using (PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.check_exact shape hF).2 x⟩
  · contradiction

theorem recognizes_affine {s : Sheet} (shape : ScopedBinary s.2 (phases s.1))
    {H : XORSAT.System} (valid : Represents s.2 (phases s.1) H) : (recognize s).isSome = true := by
  have ready : narrow s = true := List.all_eq_true.mpr
    (fun f hf => List.all_eq_true.mpr (fun r hr => decide_eq_true ((shape f hf).2 r hr)))
  have checked := (PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.check_complete shape).mpr ⟨H,valid⟩
  cases h : ordinary s with
  | some g => simp [recognize,ready,h]
  | none => simp [recognize,ready,h,checked]

theorem recognizes_affine_only {s : Sheet} (shape : ScopedBinary s.2 (phases s.1))
    {H : XORSAT.System} (valid : Represents s.2 (phases s.1) H)
    (obstruction : ¬ ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧
      ∀ x,g.eval x = true ↔ Members (phases s.1) x) :
    ∃ F,recognize s = some (F,[]) := by
  have ready : narrow s = true := List.all_eq_true.mpr
    (fun f hf => List.all_eq_true.mpr (fun r hr => decide_eq_true ((shape f hf).2 r hr)))
  have h := (PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.check_complete shape).mpr ⟨H,valid⟩
  obtain ⟨F,found⟩ := Option.isSome_iff_exists.mp h
  cases row : ordinary s with
  | none => exact ⟨F,by simp [recognize,ready,row,found]⟩
  | some g => exact (obstruction ⟨g,ordinary_exact row⟩).elim

def report (b : Block) : Option State :=
  if binary b then some ([],raw b)
  else (ends b).bind (fun p => recognize (four b p,inside b))

theorem report_ready_affine {b : Block} {p : Ends} (hit : ends b = some p)
    (thin : ∀ f ∈ phases (four b p),∀ r ∈ f,r.length ≤ 2)
    {H : XORSAT.System} (valid : Represents (inside b) (phases (four b p)) H) :
    (report b).isSome = true := by
  have shape : ScopedBinary (inside b) (phases (four b p)) := fun g hg => ⟨four_scope hit hg,thin g hg⟩
  have yes := recognizes_affine (s := (four b p,inside b)) shape valid
  cases flat : binary b <;> simp [report,flat,hit,yes]

theorem report_exact {q : Query} {b : Block} {g : State}
    (hb : b ∈ blocks q) (built : report b = some g) :
    (∀ r ∈ g.2,r.length ≤ 2) ∧
    (∀ x,Models g x → ∃ a,GuardComponents.accepts b x a) ∧
    (∀ x a,GuardComponents.accepts b x a → Models g (blend q.2 x a)) := by
  unfold report at built
  split at built
  · rename_i width
    obtain rfl := (Option.some.inj built).symm
    refine ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp width r hr),?_,?_⟩
    · intro x model
      have same : blend q.2 x x = x := by funext v; simp [blend]
      exact ⟨x,(raw_eval hb x x).mp (same.symm ▸ model.2)⟩
    · exact fun x a fact => ⟨by simp [AffineSystem.Holds],(raw_eval hb x a).mpr fact⟩
  · obtain ⟨p,hp,observed⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨width,exact_⟩ := recognize_exact (fun _ h => four_scope hp h) observed
    refine ⟨width,fun x model => (report_relation hb hp x).mp ((exact_ x).mp model),?_⟩
    intro x a model
    obtain ⟨f,seen,yes⟩ := (report_relation hb hp x).mpr ⟨a,model⟩
    have same : f.eval (blend q.2 x a) = f.eval x := CNF.eval_congr (fun v live => by
      have := inside_kept hb (four_scope hp seen live)
      simp [blend,this])
    exact (exact_ _).mpr ⟨f,seen,same.trans yes⟩

def merge (rs : List (Option State)) : Option State :=
  if rs.all Option.isSome then
    let jobs := rs.map (·.getD ([],[]))
    some ((jobs.flatMap Prod.fst).dedup,(jobs.flatMap Prod.snd).dedup)
  else none

def prepare (q : Query) : Option State := merge ((blocks q).map report)

theorem prepare_ready {q : Query} (all : ∀ b ∈ blocks q,(report b).isSome = true) :
    (prepare q).isSome = true := by
  have yes : ((blocks q).map report).all Option.isSome = true := by
    simpa only [List.all_eq_true,List.forall_mem_map] using all
  simp [prepare,merge,yes]

theorem merge_exact {q : Query} {g : State} {summarize : Block → Option State}
    (built : merge ((blocks q).map summarize) = some g)
    (sound : ∀ b ∈ blocks q,∀ p : State,summarize b = some p →
      (∀ r ∈ p.2,r.length ≤ 2) ∧
      (∀ x,Models p x → ∃ a,GuardComponents.accepts b x a) ∧
      (∀ x a,GuardComponents.accepts b x a → Models p (blend q.2 x a))) :
    (∀ r ∈ g.2,r.length ≤ 2) ∧ (Satisfiable g ↔ q.1.Satisfiable) := by
  unfold merge at built
  split at built
  · rename_i accepted
    obtain rfl := (Option.some.inj built).symm
    let project (b : Block) : State := (summarize b).getD ([],[])
    have each (b : Block) (used : b ∈ blocks q) : summarize b = some (project b) := by
      have known := List.all_eq_true.mp accepted (summarize b) (List.mem_map_of_mem used)
      cases h : summarize b with
      | none => simp [h] at known
      | some f => simp [project,h]
    have wide (r : Clause Nat) (hr : r ∈ ((blocks q).map project |>.flatMap Prod.snd).dedup) :
        r.length ≤ 2 := by
      obtain ⟨b,used,row⟩ := List.mem_flatMap.mp
        (by simpa only [List.flatMap_map] using List.mem_dedup.mp hr)
      exact (sound b used _ (each b used)).1 r row
    simp only [List.map_map,Function.comp_def]
    refine ⟨wide,?_⟩
    change (∃ a : Nat → Bool,Models (((blocks q).map project |>.flatMap Prod.fst).dedup,
      ((blocks q).map project |>.flatMap Prod.snd).dedup) a) ↔ _
    have combine (a : Nat → Bool) :
        Models (((blocks q).map project |>.flatMap Prod.fst).dedup,
          ((blocks q).map project |>.flatMap Prod.snd).dedup) a ↔
          ∀ b ∈ blocks q,Models (project b) a := by
      simp only [Models,AffineSystem.Holds,CNF.eval_eq_true_iff,List.mem_dedup,
        List.flatMap_map,List.forall_mem_flatMap]
      exact ⟨fun ⟨core,rows⟩ b used => ⟨core b used,rows b used⟩,
        fun all => ⟨fun b used => (all b used).1,fun b used => (all b used).2⟩⟩
    constructor
    · rintro ⟨a,model⟩
      have all := (combine a).mp model
      obtain ⟨w,coherent⟩ := (glue_exteriors (blocks q) a (components_separate _)).mpr
        (fun b hb => (sound b hb _ (each b hb)).2.1 a (all b hb))
      exact ⟨blend q.2 a w,(raw_blocks_eval q a w).mpr coherent⟩
    · rintro ⟨a,model⟩
      have same : blend q.2 a a = a := by funext v; simp [blend]
      have all := (raw_blocks_eval q a a).mp (same.symm ▸ model)
      exact ⟨a,(combine a).mpr (fun b hb => same ▸ (sound b hb _ (each b hb)).2.2 a a (all b hb))⟩
  · contradiction

theorem prepare_exact {q : Query} {g : State} (built : prepare q = some g) :
    (∀ r ∈ g.2,r.length ≤ 2) ∧ (Satisfiable g ↔ q.1.Satisfiable) :=
  merge_exact built (fun _ h _ got => report_exact h got)

theorem prepare_affine {q : Query} (all : ∀ b ∈ blocks q,∃ F,report b = some (F,[])) :
    ∃ F,prepare q = some (F,[]) := by
  have seen := prepare_ready (q := q) (fun b hb => by obtain ⟨F,h⟩ := all b hb; simp [h])
  obtain ⟨s,h⟩ := Option.isSome_iff_exists.mp seen
  refine ⟨s.1,?_⟩
  have none : s.2 = [] := by
    unfold prepare merge at h
    split at h
    · have eq := congrArg Prod.snd (Option.some.inj h)
      have empty : (((blocks q).map report).map (fun e => e.getD ([],[])) |>.flatMap Prod.snd) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        rw [List.flatMap_map,List.flatMap_map] at hr
        obtain ⟨b,hb,member⟩ := List.mem_flatMap.mp hr
        obtain ⟨F,found⟩ := all b hb
        simp [found] at member
      change (((blocks q).map report).map (fun e => e.getD ([],[])) |>.flatMap Prod.snd).dedup = s.2 at eq
      rw [empty] at eq
      exact eq.symm
    · contradiction
  simpa [← none] using h

def finish (s : State) : Option Bool :=
  if s.2.isEmpty then some (XORSAT.solve s.1) else AffineRelativeBasis.solveRank 2 s

theorem finish_exact {s : State} {b : Bool} (got : finish s = some b) :
    b = true ↔ Satisfiable s := by
  cases h : s.2.isEmpty with
  | false => exact AffineRelativeBasis.solveRank_exact (by simpa [finish,h] using got)
  | true =>
    have empty := List.isEmpty_iff.mp h
    have eq : XORSAT.solve s.1 = b := by simpa [finish,h] using got
    rw [← eq,XORSAT.solve_eq_true_iff]
    simp [Satisfiable,XORSAT.Satisfiable,empty]

theorem finish_small_presentation {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    {H : XORSAT.System} (small : H.length ≤ 2)
    (same : ∀ a : Nat → Bool,H.Holds a ↔ s.1.Holds a) : (finish s).isSome = true := by
  cases empty : s.2.isEmpty with
  | true => simp [finish,empty]
  | false =>
    let hidden := AffineAbsorption.hidden (s,[])
    have repr : AffineRelativeBasis.Presents (AffineFrameConsequences.hull s.2)
        (AffineRelativeBasis.project s).1 (AffineRows.project H hidden) := by
      intro a _
      change (AffineRows.project H hidden).Holds a ↔ (AffineRows.project s.1 hidden).Holds a
      rw [AffineRows.project_exact,AffineRows.project_exact]
      exact exists_congr (fun x => and_congr_right (fun _ => same x))
    have tight := (AffineRows.project_length H hidden).trans small
    simpa [finish,empty] using (AffineRelativeBasis.solveRank_domain 2 s).mpr
      ⟨thin,Or.inr ⟨_,tight,repr⟩⟩

def decideCut (q : Query) : Option Bool := (prepare q).bind finish

theorem decide_cut_exact {q : Query} {b : Bool} (hit : decideCut q = some b) :
    b = true ↔ q.1.Satisfiable := by
  obtain ⟨s,h,hb⟩ := Option.bind_eq_some_iff.mp hit
  exact (finish_exact hb).trans (prepare_exact h).2

theorem decide_cut_affine_ready {q : Query}
    (all : ∀ b ∈ blocks q,∃ F,report b = some (F,[])) : (decideCut q).isSome = true := by
  obtain ⟨F,built⟩ := prepare_affine all
  simp [decideCut,built,finish]

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse (fun _ => CoveredPairClosure.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact CoveredPairClosure.solve_with_exact (by simpa [solveWith,h] using hit)
  | some c =>
    obtain ⟨_,s,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same : c = b := by simpa [solveWith,h] using hit
    exact same ▸ decide_cut_exact ans

theorem solve_with_admits {cap : Nat} {f : CNF Nat} {s : Names} {b : Bool}
    (used : s ∈ CoveredPairClosure.candidates f) (got : decideCut (f,s) = some b) :
    solveWith cap f = some b := by
  cases h : locate f with
  | none =>
    have bad := (List.findSome?_eq_none_iff.mp h) s used
    rw [got] at bad
    contradiction
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((decide_cut_exact ans).trans (decide_cut_exact got).symm)
    simp [solveWith,h,same]

theorem extends_pairs {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : CoveredPairClosure.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((decide_cut_exact ans).trans (CoveredPairClosure.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.AffinePairPackets
