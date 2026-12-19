import ResidualCNFParityEliminationConditionalHullPairNative
import ResidualCNFParityEliminationConditionalHullFixedPoint

/-! When each Boolean-compatible slice has a compatible affine witness, pair feedback adds no information. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Stability

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.AffineFrameConsequences (hull hull_iff)
open CanonicalResidual.AffineRelativeBasis (holds_append)
open ConditionalHull.Controls (replace single_flip_certificate)

set_option maxHeartbeats 2850000
set_option maxRecDepth 10200

def LiveSlices (s : State) : Prop :=
  ∀ q ∈ queries s, (withPair s.2 q).Satisfiable → XORSAT.Satisfiable (slice s q)

theorem binary_fixed {s : State} (live : LiveSlices s) (a : Potential) :
    (enrich s).2.eval a = s.2.eval a := by
  apply Bool.eq_iff_iff.mpr
  change (learn s ++ s.2).eval a = true ↔ s.2.eval a = true
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.right,fun model => ⟨?_,model⟩⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨u,v,queried,rejected,rfl⟩ := learn_mem.mp used
  apply (deny_exact _ _).mpr
  intro fit
  have phase : (withPair s.2 (u,v)).Satisfiable :=
    ⟨a,(withPair_exact _ _ _).mpr ⟨fit.1,fit.2,model⟩⟩
  exact (rejects_exact _ _).mp rejected (live (u,v) queried phase)

theorem enrich_scope (s : State) (v : Nat) : v ∈ (enrich s).2.vars ↔ v ∈ s.2.vars := by
  constructor
  · intro hit
    obtain ⟨r,used,sign,bit⟩ := CNF.mem_vars.mp hit
    rcases List.mem_append.mp used with new | old
    · obtain ⟨x,y,query,_,rfl⟩ := learn_mem.mp new
      obtain ⟨xs,ys,_⟩ := queries_mem.mp query
      have equal : v = x.1 ∨ v = y.1 := by
        rcases List.mem_cons.mp bit with h | h
        · exact Or.inl (Prod.mk.inj h).1
        · exact Or.inr (Prod.mk.inj (List.mem_singleton.mp h)).1
      rcases equal with rfl | rfl <;> assumption
    · exact CNF.mem_vars.mpr ⟨r,old,sign,bit⟩
  · intro hit
    obtain ⟨r,used,sign,bit⟩ := CNF.mem_vars.mp hit
    exact CNF.mem_vars.mpr ⟨r,List.mem_append_right _ used,sign,bit⟩

structure Same (s t : State) : Prop where
  board : s.1 = t.1
  scope : ∀ v, v ∈ s.2.vars ↔ v ∈ t.2.vars
  frame : ∀ a, s.2.eval a = t.2.eval a

theorem same_trans {s t u : State} (first : Same s t) (second : Same t u) : Same s u :=
  ⟨first.board.trans second.board,fun _ => (first.scope _).trans (second.scope _),
    fun _ => (first.frame _).trans (second.frame _)⟩

theorem same_enrich {s : State} (live : LiveSlices s) : Same s (enrich s) :=
  ⟨rfl,fun v => (enrich_scope s v).symm,fun a => (binary_fixed live a).symm⟩

private theorem withUnit_scope {f : CNF Nat} {u : Literal Nat} {v : Nat} :
    v ∈ (withUnit f u).vars ↔ v = u.1 ∨ v ∈ f.vars := by
  simp [withUnit,CNF.vars]

private theorem withPair_scope {f : CNF Nat} {q : Query} {v : Nat} :
    v ∈ (withPair f q).vars ↔ v = q.1.1 ∨ v = q.2.1 ∨ v ∈ f.vars := by
  simp only [withPair,withUnit_scope]

theorem hull_congr {f g : CNF Nat} (widthF : ∀ r ∈ f,r.length ≤ 2) (widthG : ∀ r ∈ g,r.length ≤ 2)
    (scope : ∀ v, v ∈ f.vars ↔ v ∈ g.vars) (models : ∀ a, f.eval a = true ↔ g.eval a = true)
    (a : Potential) : (hull f).Holds a ↔ (hull g).Holds a := by
  have mem (r : CanonicalResidual.PhaseJoin.AffineRows.Eqn) : r ∈ hull f ↔ r ∈ hull g := by
    rw [hull_iff widthF,hull_iff widthG]
    exact and_congr_right' (and_congr
      ⟨fun h v hv => (scope v).mp (h hv),fun h v hv => (scope v).mpr (h hv)⟩
      ⟨fun h w yes => h w ((models w).mpr yes),fun h w yes => h w ((models w).mp yes)⟩)
  exact ⟨fun h r used => h r ((mem r).mpr used),fun h r used => h r ((mem r).mp used)⟩

theorem transfer_live {s t : State} (same : Same s t)
    (widthS : ∀ r ∈ s.2,r.length ≤ 2) (widthT : ∀ r ∈ t.2,r.length ≤ 2)
    (live : LiveSlices s) : LiveSlices t := by
  rintro ⟨u,v⟩ queried ⟨a,model⟩
  obtain ⟨whereU,whereV,lt⟩ := queries_mem.mp queried
  have matched : (u,v) ∈ queries s :=
    queries_mem.mpr ⟨(same.scope _).mpr whereU,(same.scope _).mpr whereV,lt⟩
  have semantics (w : Potential) :
      (withPair s.2 (u,v)).eval w = true ↔ (withPair t.2 (u,v)).eval w = true := by
    simp only [withPair_exact,same.frame w]
  obtain ⟨b,found⟩ := live (u,v) matched ⟨a,(semantics a).mpr model⟩
  obtain ⟨board,tags⟩ := (holds_append _ _ _).mp found
  have hscope (j : Nat) : j ∈ (withPair s.2 (u,v)).vars ↔ j ∈ (withPair t.2 (u,v)).vars := by
    simp only [withPair_scope,same.scope j]
  exact ⟨b,(holds_append _ _ _).mpr ⟨same.board ▸ board,
    (hull_congr (withPair_width widthS _) (withPair_width widthT _) hscope semantics b).mp tags⟩⟩

def repeats : Nat → State → State
  | 0,s => s
  | n+1,s => repeats n (enrich s)

theorem every_round_fixed {s : State} (width : ∀ r ∈ s.2,r.length ≤ 2)
    (live : LiveSlices s) (n : Nat) : Same s (repeats n s) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,fun _ => Iff.rfl,fun _ => rfl⟩
  | succ n ih =>
    have next := same_enrich live
    have nextWidth := enrich_width width
    exact same_trans next (ih nextWidth (transfer_live next width nextWidth live))

def cutLabels (p : Potential) (v : Nat) : Bool := edgeBit p (v/2).unpair

theorem cutLabels_key (p : Potential) (e : Edge) :
    cutLabels p (Fundamental.key e) = edgeBit p e := by
  have half (v : Nat) : port v / 2 = v := by unfold port; omega
  simp [cutLabels,Fundamental.key,half,edgeId]

theorem realized_slice_live {f : ParityCNF} (shape : Shape f) (q : Query) (p center : Potential)
    (baseline : (withPair (labelFrame f) q).eval center = true)
    (flips : ∀ v ∈ (withPair (labelFrame f) q).vars,
      cutLabels p v ≠ center v → (withPair (labelFrame f) q).eval (replace center (cutLabels p) v) = true) :
    XORSAT.Satisfiable (slice (Fundamental.prepare f) q) := by
  have cycles := (Fundamental.build_exact (supportEdges_nodup f) _).mpr
    ⟨p,fun e _ => (cutLabels_key p e).symm⟩
  exact ⟨cutLabels p,(holds_append _ _ _).mpr ⟨cycles,
    single_flip_certificate (withPair_width (frame_width shape) q) baseline flips⟩⟩

theorem forest_slice_live {f : ParityCNF} (shape : Shape f) (q : Query) (fixed : List Edge)
    (forest : Forest fixed) (center : Potential)
    (baseline : (withPair (labelFrame f) q).eval center = true)
    (flips : ∀ p, Realizes fixed (center ∘ Fundamental.key) p →
      ∀ v ∈ (withPair (labelFrame f) q).vars,
        cutLabels p v ≠ center v → (withPair (labelFrame f) q).eval (replace center (cutLabels p) v) = true) :
    XORSAT.Satisfiable (slice (Fundamental.prepare f) q) := by
  obtain ⟨p,real⟩ := forest_realizes forest (center ∘ Fundamental.key)
  exact realized_slice_live shape q p center baseline (flips p real)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Stability
