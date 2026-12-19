import ResidualAffineObservationRankPrivateGroupOverlapTight
import ResidualAffineObservationRankPrivateGroupOverlapNative

/-! The obstruction at exact denial mass one is an affine exterior board
    with a family of projected affine regions to avoid. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable deny deny_exact Apart)
open AffineClauseVolume.BoundedOverlap (pairs pairs_all)
open AffineRelativeBasis (holds_append)
open PrivateGroupMass (locked locked_exact directions bill)

set_option maxHeartbeats 2400000
set_option maxRecDepth 14500

def hidden (F : Equations) (outside : List Nat) : List Nat :=
  (XORSAT.labels F).filter (fun v => !outside.contains v)

theorem mem_hidden {F : Equations} {outside : List Nat} {v : Nat} :
    v ∈ hidden F outside ↔ v ∈ XORSAT.labels F ∧ v ∉ outside := by simp [hidden]

def image (F : Equations) (outside : List Nat) : Equations := AffineRows.project F (hidden F outside)

theorem image_exact (F : Equations) (outside : List Nat) (a : Assignment) :
    (image F outside).Holds a ↔
      ∃ b : Assignment, F.Holds b ∧ ∀ v ∈ outside, b v = a v := by
  rw [image,AffineRows.project_exact]
  constructor
  · rintro ⟨b,agree,base⟩
    exact ⟨b,base,fun v hv => agree v (fun h => (mem_hidden.mp h).2 hv)⟩
  · rintro ⟨b,base,agree⟩
    let patch : Assignment := fun v => if v ∈ XORSAT.labels F then b v else a v
    refine ⟨patch,?_,?_⟩
    · intro v hv
      by_cases shown : v ∈ XORSAT.labels F
      · have inScope : v ∈ outside := by
          by_contra no
          exact hv (mem_hidden.mpr ⟨shown,no⟩)
        simpa [patch,shown] using agree v inScope
      · simp [patch,shown]
    · intro e he
      have same : e.vars.map patch = e.vars.map b := List.map_congr_left fun v hv =>
        ite_eq_left (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
      change (e.vars.map patch).sum = e.rhs
      rw [same]
      exact base e he

theorem image_support (F : Equations) (outside : List Nat) :
    ∀ e ∈ image F outside, e.vars ⊆ outside := by
  intro e he v hv
  have named := ((AffineRows.project_board F (hidden F outside)) e he).subset hv
  by_contra no
  exact AffineRows.project_omits F (hidden F outside) (mem_hidden.mpr ⟨named,no⟩) e he hv

theorem image_extensional (F : Equations) (outside : List Nat) {a b : Assignment}
    (same : ∀ v ∈ outside, a v = b v) :
    (image F outside).Holds a ↔ (image F outside).Holds b := by
  simp only [image_exact]
  exact exists_congr fun d => and_congr_right fun _ =>
    forall₂_congr fun v hv => by rw [same v hv]

theorem image_denial (F D : Equations) (outside : List Nat) (a : Assignment) :
    (image (D ++ F) outside).Holds a ↔ XORSAT.Satisfiable (D ++ locked F outside a) := by
  rw [image_exact,XORSAT.Satisfiable]
  refine exists_congr fun b => ?_
  simp only [holds_append,locked_exact]
  tauto

private theorem append_eval (a : Assignment) (c d : Clause Nat) :
    (c ++ d).eval a = (c.eval a || d.eval a) := by
  induction c with
  | nil => simp
  | cons l ls ih => simp only [List.cons_append,Clause.eval_cons,ih,Bool.or_assoc]

theorem image_overlap (F : Equations) (outside : List Nat) (c d : Clause Nat) (a : Assignment) :
    ¬ (image (deny (c ++ d) ++ F) outside).Holds a ↔ Apart (locked F outside a) c d := by
  rw [image_denial]
  unfold XORSAT.Satisfiable Apart
  simp only [holds_append,deny_exact,append_eval,Bool.or_eq_false_iff]
  push Not
  constructor
  · exact fun no b hb hc hd => no b ⟨hc,hd⟩ hb
  · exact fun no b h hb => no b hb h.1 h.2

abbrev Problem := Equations × List Equations

def obstruction (F : Equations) (outside : List Nat) (g : CNF Nat) : Problem :=
  ((g.flatMap fun c => image (deny c ++ F) outside) ++ image F outside,
   (pairs g).map fun p => image (deny (p.1 ++ p.2) ++ F) outside)

def Blocks (p : Problem) (a : Assignment) : Prop :=
  p.1.Holds a ∧ ∀ O ∈ p.2, ¬ O.Holds a

def HasBlock (p : Problem) : Prop := ∃ a : Assignment, Blocks p a

theorem obstruction_components (F : Equations) (outside : List Nat) (g : CNF Nat) (a : Assignment) :
    Blocks (obstruction F outside g) a ↔
      (image F outside).Holds a ∧
      (∀ c ∈ g, XORSAT.Satisfiable (deny c ++ locked F outside a)) ∧
      g.Pairwise (Apart (locked F outside a)) := by
  have allFirst :
      AffineSystem.Holds (g.flatMap fun c => image (deny c ++ F) outside) a ↔
        ∀ c ∈ g, XORSAT.Satisfiable (deny c ++ locked F outside a) := by
    constructor
    · intro all c hc
      exact (image_denial ..).mp fun e he => all e (List.mem_flatMap.mpr ⟨c,hc,he⟩)
    · intro alive e he
      obtain ⟨c,hc,hit⟩ := List.mem_flatMap.mp he
      exact (image_denial ..).mpr (alive c hc) e hit
  have allSecond :
      (∀ O ∈ (pairs g).map (fun p => image (deny (p.1 ++ p.2) ++ F) outside), ¬ O.Holds a) ↔
        g.Pairwise (Apart (locked F outside a)) := by
    rw [← pairs_all g]
    constructor
    · intro apart p hp
      exact (image_overlap ..).mp (apart _ (List.mem_map_of_mem hp))
    · intro apart O hO
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hO
      exact (image_overlap ..).mpr (apart p hp)
  simp only [Blocks,obstruction,holds_append,allFirst,allSecond]
  tauto

theorem obstruction_fibre_iff {width : Nat} {F : Equations} {outside : List Nat}
    {g : CNF Nat} {a : Assignment} (ha : F.Holds a) (small : ∀ c ∈ g, c.length ≤ width)
    (tight : bill width (directions F outside) g = 2^width) :
    Blocks (obstruction F outside g) a ↔ ¬ Satisfiable (locked F outside a,g) := by
  rw [obstruction_components,PrivateGroupOverlap.tight_fibre_blocked_iff ha small tight]
  have readout := (image_exact F outside a).mpr ⟨a,ha,fun _ _ => rfl⟩
  simp [readout]

theorem obstruction_extensional (F : Equations) (outside : List Nat) (g : CNF Nat) {a b : Assignment}
    (same : ∀ v ∈ outside, a v = b v) :
    Blocks (obstruction F outside g) a ↔ Blocks (obstruction F outside g) b := by
  have bases :
      (obstruction F outside g).1.Holds a ↔ (obstruction F outside g).1.Holds b := by
    simp only [obstruction,holds_append]
    refine and_congr ?_ (image_extensional F outside same)
    constructor
    · intro h e he
      obtain ⟨c,hc,used⟩ := List.mem_flatMap.mp he
      exact (image_extensional (deny c ++ F) outside same).mp
        (fun r hr => h r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)) e used
    · intro h e he
      obtain ⟨c,hc,used⟩ := List.mem_flatMap.mp he
      exact (image_extensional (deny c ++ F) outside same).mpr
        (fun r hr => h r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)) e used
  unfold Blocks
  refine and_congr bases ?_
  apply forall₂_congr
  intro O used
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  exact not_congr (image_extensional _ outside same)

/-- The obstruction itself has an affine exterior representation. No enumeration
    of exterior readings is used in constructing its board or excluded pieces. -/
theorem obstruction_sat_exact {width : Nat} {F : Equations} {outside : List Nat} {g : CNF Nat}
    (small : ∀ c ∈ g, c.length ≤ width) (tight : bill width (directions F outside) g = 2^width) :
    HasBlock (obstruction F outside g) ↔
      ∃ a : Assignment, F.Holds a ∧ ¬ Satisfiable (locked F outside a,g) := by
  constructor
  · rintro ⟨a,blocked⟩
    obtain ⟨b,hb,same⟩ := (image_exact F outside a).mp ((obstruction_components ..).mp blocked).1
    exact ⟨b,hb,(obstruction_fibre_iff hb small tight).mp
      ((obstruction_extensional F outside g same).mpr blocked)⟩
  · rintro ⟨a,base,blocked⟩
    exact ⟨a,(obstruction_fibre_iff base small tight).mpr blocked⟩

theorem obstruction_rank_bound {F : Equations} {outside : List Nat} {g : CNF Nat}
    (live : XORSAT.Satisfiable (obstruction F outside g).1) :
    rank (obstruction F outside g).1 outside ≤ rank F outside := by
  have read (a : Assignment) (ha : (obstruction F outside g).1.Holds a) :
      ∃ b : Assignment, F.Holds b ∧ ∀ v ∈ outside, b v = a v :=
    (image_exact F outside a).mp ((holds_append ..).mp ha).2
  apply cutBasis_minimal live outside (cutBasis F outside)
  intro a b ha hb agrees v hv
  obtain ⟨x,baseX,fromX⟩ := read a ha
  obtain ⟨y,baseY,fromY⟩ := read b hb
  have basisSame (n : Nat) (hn : n ∈ cutBasis F outside) : x n = y n := by
    have scope := List.mem_dedup.mp ((cutBasis_sublist F outside).subset hn)
    exact (fromX n scope).trans ((agrees n hn).trans (fromY n scope).symm)
  exact (fromX v hv).symm.trans
    ((cutBasis_determines (cut := outside) baseX baseY basisSame v hv).trans (fromY v hv))

theorem obstruction_rank_strict {F : Equations} {outside whole : List Nat} {g : CNF Nat}
    (live : XORSAT.Satisfiable (obstruction F outside g).1) (sub : outside ⊆ whole)
    (privateChange : PrivateDirection.Varies F whole outside) :
    rank (obstruction F outside g).1 outside < rank F whole := by
  have witness := privateChange
  obtain ⟨a,_,ha,_,_,_,_,_⟩ := witness
  exact (obstruction_rank_bound live).trans_lt ((PrivateDirection.varies_iff_rank_lt ⟨a,ha⟩ sub).mp privateChange)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection

