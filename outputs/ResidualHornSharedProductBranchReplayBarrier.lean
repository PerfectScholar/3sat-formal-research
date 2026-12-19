import ResidualHornSharedProductBranchReplayNative

/-! Characterize zero-first replay on positive bipartite binary clauses. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open SharedJoinHardness (Frames)
open AffineClauseLearning (pin)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf (holds_cons)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins read pin_agree twist twist_holds)

local notation "pinRows" => AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.pins

set_option maxHeartbeats 2100000
set_option maxRecDepth 19000

abbrev Edges := List (Nat × Nat)

def Adj (es : Edges) (u v : Nat) : Prop := (u,v) ∈ es ∨ (v,u) ∈ es

def Cover (es : Edges) (a : Assignment) : Prop := ∀ e ∈ es,a e.1 = true ∨ a e.2 = true

def Bipartite (es : Edges) (color : Assignment) : Prop := ∀ e ∈ es,color e.1 ≠ color e.2

def cnf (es : Edges) : CNF Nat := es.map fun e => [(e.1,true),(e.2,true)]

def frame (es : Edges) : Frames := (cnf es,[])

theorem cnf_exact (es : Edges) (a : Assignment) : (cnf es).eval a = true ↔ Cover es a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro on e he
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using on _ (List.mem_map_of_mem he : _ ∈ cnf es)
  · intro on r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using on e he

theorem frame_thin (es : Edges) : Thin (frame es).1 := by
  intro r hr
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  exact Nat.le_refl 2

theorem left_named {es : Edges} {e : Nat × Nat} (haveEdge : e ∈ es) : e.1 ∈ coordinateNames (frame es) := by
  have row : [(e.1,true),(e.2,true)] ∈ (frame es).1 := List.mem_map_of_mem haveEdge
  exact ordinary_names (l := (e.1,true)) row (by simp)

theorem right_named {es : Edges} {e : Nat × Nat} (haveEdge : e ∈ es) : e.2 ∈ coordinateNames (frame es) := by
  have row : [(e.1,true),(e.2,true)] ∈ (frame es).1 := List.mem_map_of_mem haveEdge
  exact ordinary_names (l := (e.2,true)) row (by simp)

def off (ps : Pins) (v : Nat) : Bool := ps.contains (v,false)

def forced (es : Edges) (ps : Pins) (v : Nat) : Bool :=
  ps.contains (v,true) || es.any fun e => (e.1 == v && off ps e.2) || (e.2 == v && off ps e.1)

def Coherent (es : Edges) (ps : Pins) : Prop := ∀ v, off ps v = true → forced es ps v = false

def Keeps (es : Edges) (ps : Pins) (F : Equations) : Prop :=
  ∀ a, Cover es a → (∀ l ∈ ps,a l.1 = l.2) → F.Holds (moments a)

theorem forced_exact (es : Edges) (ps : Pins) (v : Nat) :
    forced es ps v = true ↔ (v,true) ∈ ps ∨ ∃ u, (u,false) ∈ ps ∧ Adj es v u := by
  unfold forced off Adj
  simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  apply or_congr_right
  constructor
  · rintro ⟨⟨x,y⟩,here,left | right⟩
    · obtain ⟨rfl,h⟩ := left
      exact ⟨y,h,.inl here⟩
    · obtain ⟨rfl,h⟩ := right
      exact ⟨x,h,.inr here⟩
  · rintro ⟨u,h,left | right⟩
    · exact ⟨(v,u),left,.inl ⟨rfl,h⟩⟩
    · exact ⟨(u,v),right,.inr ⟨rfl,h⟩⟩

theorem coherent_on {es : Edges} {ps : Pins} (ok : Coherent es ps) {v : Nat} (hot : forced es ps v = true) :
    off ps v = false := Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true ((ok v h).symm.trans hot))

def allFree (ps : Pins) : Assignment := fun v => !off ps v

private def colored (es : Edges) (ps : Pins) (color : Assignment) (b : Bool) : Assignment :=
  fun v => !off ps v && (forced es ps v || (color v == b))

theorem request {es : Edges} {ps : Pins} {a : Assignment}
    (zero : ∀ v,off ps v = true → a v = false) (one : ∀ v,forced es ps v = true → a v = true) :
    ∀ l ∈ ps,a l.1 = l.2 := by
  rintro ⟨v,b⟩; intro here
  cases b
  · exact zero v (List.contains_iff_mem.mpr here)
  · exact one v ((forced_exact ..).mpr (.inl here))

private theorem opposite_not_off {es : Edges} {ps : Pins} (ok : Coherent es ps)
    (u v : Nat) (edge : Adj es v u) (cold : off ps u = true) : forced es ps v = true ∧ off ps v = false := by
  have hot := (forced_exact es ps v).mpr (.inr ⟨u,List.contains_iff_mem.mp cold,edge⟩)
  exact ⟨hot,coherent_on ok hot⟩

theorem allFree_cover {es : Edges} {ps : Pins} (ok : Coherent es ps) : Cover es (allFree ps) := by
  intro e he
  cases h : off ps e.1
  · exact .inl (by simp [allFree,h])
  · exact .inr (by simp [allFree,(opposite_not_off ok e.1 e.2 (.inr he) h).2])

private theorem colored_cover {es : Edges} {ps : Pins} {color : Assignment}
    (ok : Coherent es ps) (proper : Bipartite es color) (b : Bool) : Cover es (colored es ps color b) := by
  intro e he
  by_cases x : off ps e.1 = true
  · obtain ⟨hot,available⟩ := opposite_not_off ok e.1 e.2 (.inr he) x
    exact .inr (by simp [colored,hot,available])
  by_cases y : off ps e.2 = true
  · obtain ⟨hot,available⟩ := opposite_not_off ok e.2 e.1 (.inl he) y
    exact .inl (by simp [colored,hot,available])
  have different := proper e he
  have x₀ := Bool.eq_false_iff.mpr x
  have y₀ := Bool.eq_false_iff.mpr y
  cases b <;> cases hc : color e.1 <;> cases hd : color e.2 <;> simp_all [colored]

/-- The affine board contains the pointwise forced projection even if no genuine cover extends it. -/
theorem forced_projection {es : Edges} {ps : Pins} {F : Equations} {color : Assignment}
    (ok : Coherent es ps) (proper : Bipartite es color) (keeps : Keeps es ps F) :
    ∃ z, F.Holds z ∧ readback z = forced es ps := by
  have on : F.Holds (moments (allFree ps)) := keeps _ (allFree_cover ok)
    (request (es := es) (fun v h => by simp [allFree,h]) (fun v h => by simp [allFree,coherent_on ok h]))
  have each (b : Bool) : F.Holds (moments (colored es ps color b)) := keeps _ (colored_cover ok proper b)
    (request (es := es) (fun v h => by simp [colored,h]) (fun v h => by simp [colored,coherent_on ok h,h]))
  refine ⟨twist (moments (allFree ps)) (moments (colored es ps color false)) (moments (colored es ps color true)),
    twist_holds on (each false) (each true),?_⟩
  funext v
  change (moments (allFree ps) (single v) + moments (colored es ps color false) (single v) +
    moments (colored es ps color true) (single v) : Bool) = forced es ps v
  simp only [moments_single]
  by_cases dead : off ps v = true
  · simp [colored,allFree,dead,ok v dead,Bool.add_eq_xor]
  · have available := Bool.eq_false_iff.mpr dead
    cases h : forced es ps v <;> cases bit : color v <;> simp [colored,allFree,available,h,bit,Bool.add_eq_xor]

private theorem recover_minimum {test : Pins → Bool} {R : Assignment → Prop} (exactTest : SharedAffine.PinTest test R)
    {a : Assignment} (on : R a) (ns : Names)
    (least : ∀ v ∈ ns,a v = true → ∀ z,R z → z v = true) :
    ∀ v ∈ ns,read (SharedAffine.recover test ns) v = a v := by
  have pinned (ps : Pins) (keep : (pinRows ps).Holds a) (v : Nat) (used : v ∈ ns) :
      SharedAffine.choose test ps v = (v,a v) :: ps := by
    cases h : a v with
    | false =>
      have pass := (exactTest ((v,false)::ps)).mpr ⟨a,on,(holds_cons ..).mpr
        ⟨(AffineClauseVolume.pin_holds a (v,false)).mpr h,keep⟩⟩
      simp [SharedAffine.choose,pass]
    | true =>
      have no : test ((v,false)::ps) = false := Bool.eq_false_iff.mpr fun pass => by
        obtain ⟨z,zOn,zPin⟩ := (exactTest _).mp pass
        have pinChecked := zPin (pin (v,false)) List.mem_cons_self
        have zZero := (AffineClauseVolume.pin_holds z (v,false)).mp pinChecked
        exact Bool.false_ne_true (zZero.symm.trans (least v used h z zOn))
      simp [SharedAffine.choose,no]
  have loop (todo : Names) (ps : Pins) (keep : (pinRows ps).Holds a) (scope : todo ⊆ ns) :
      (pinRows (todo.foldl (SharedAffine.choose test) ps)).Holds a ∧
        (todo.foldl (SharedAffine.choose test) ps).map Prod.fst = todo.reverse ++ ps.map Prod.fst := by
    induction todo generalizing ps with
    | nil => exact ⟨keep,by simp⟩
    | cons v rest ih =>
      have extended : (pinRows ((v,a v)::ps)).Holds a := (holds_cons ..).mpr
        ⟨(AffineClauseVolume.pin_holds a (v,a v)).mpr rfl,keep⟩
      obtain ⟨fit,shape⟩ := ih _ extended (fun _ hv => scope (List.mem_cons_of_mem _ hv))
      simp only [List.foldl_cons,pinned ps keep v (scope (by simp)),List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ⟨fit,shape⟩
  have empty : AffineSystem.Holds ([] : Equations) a := by simp [AffineSystem.Holds]
  obtain ⟨fit,shape⟩ := loop ns [] empty (fun _ h => h)
  intro v hv
  exact pin_agree fit (by rw [shape]; simpa using hv)

theorem replay_projection {es : Edges} {ps : Pins} {F : Equations} {color : Assignment}
    (ok : Coherent es ps) (proper : Bipartite es color) (keeps : Keeps es ps F) (ns : Names)
    (must : ∀ z,F.Holds z → ∀ v,forced es ps v = true → readback z v = true) :
    XORSAT.solve F = true ∧ ∀ v ∈ ns,projection (sample ns F) v = forced es ps v := by
  obtain ⟨z,on,h⟩ := forced_projection ok proper keeps
  have first := (XORSAT.solve_eq_true_iff F).mpr ⟨z,on⟩
  have readMin (w : Nat) (used : w ∈ ns.map single) (hw : z w = true) : ∀ q,F.Holds q → q w = true := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    intro q fit
    exact must q fit v ((congrFun h v).symm.trans hw)
  refine ⟨first,fun v hv => ?_⟩
  exact (recover_minimum (SharedAffine.askAffine_test F) on (ns.map single) readMin _
    (List.mem_map_of_mem hv)).trans (congrFun h v)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier
