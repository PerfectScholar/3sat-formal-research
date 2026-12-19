import ResidualGuardedParityDelayedSyndromeImage

/-! Replace disjoint factors by their images and assemble witnesses for the original block. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Periods (linear)
open Cslib.Logic.PL Cslib.Complexity

def product (G : Equations) (fs : Body) (base : Nat := 0) : Body :=
  (fs.zipIdx base).map (fun p => factor G p.2 p.1)

theorem product_valid (G : Equations) (fs : Body) (base : Nat) : Valid (product G fs base) := by
  induction fs generalizing base with
  | nil => simp [product,Valid]
  | cons f fs ih =>
    apply valid_cons.mpr
    refine ⟨factor_scoped G base f,?_,ih (base+1)⟩
    intro other used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    intro v here there
    obtain ⟨j,_,left⟩ := names_exact.mp here
    obtain ⟨k,_,right⟩ := names_exact.mp there
    have same := (coordinate_inj (left.trans right.symm)).1
    have later := List.le_snd_of_mem_zipIdx hp
    omega

def describes (G : Equations) (fs : Body) (base : Nat) (w a : Assignment) : Prop :=
  ∀ p ∈ fs.zipIdx base, ∀ q ∈ G.zipIdx, w (coordinate p.2 q.2) = value p.1.1 q.1 a

private theorem value_congr (ns : List Nat) (e : Eqn) {a b : Assignment}
    (agree : ∀ v ∈ ns, a v = b v) : value ns e a = value ns e b := by
  unfold value
  rw [List.map_congr_left (l := restrict ns e) (fun v hv =>
    agree v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2))]

theorem product_models (G : Equations) (fs : Body) (base : Nat) (valid : Valid fs) (w : Assignment) :
    Holds (product G fs base) w ↔ ∃ a, Holds fs a ∧ describes G fs base w a := by
  constructor
  · induction fs generalizing base with
    | nil => intro _; exact ⟨w,by simp [Holds],by simp [describes]⟩
    | cons f fs ih =>
      intro sat
      obtain ⟨well,apart,tailValid⟩ := valid_cons.mp valid
      obtain ⟨headOK,tailOK⟩ := (holds_cons (factor G base f) (product G fs (base+1)) w).mp sat
      obtain ⟨a,hasA,linkA⟩ := (factor_exact G base f w).mp headOK
      obtain ⟨b,hasB,linkB⟩ := ih (base+1) tailValid tailOK
      let c := mix f.1 a b
      have one : ∀ v ∈ f.1, c v = a v := fun v hv => by simp [c,mix,hv]
      have rest (g : Factor) (hg : g ∈ fs) : ∀ v ∈ g.1, c v = b v := by
        intro v hv
        have off : v ∉ f.1 := fun seen => apart g hg seen hv
        simp [c,mix,off]
      refine ⟨c,(holds_cons f fs c).mpr ⟨(local_congr well one).mpr hasA,?_⟩,?_⟩
      · exact fun g hg => (local_congr (tailValid.1 g hg) (rest g hg)).mpr (hasB g hg)
      · intro p hp q hq
        rcases List.mem_cons.mp hp with rfl | tail
        · exact (linkA q hq).trans (value_congr f.1 q.1 one).symm
        · exact (linkB p tail q hq).trans (value_congr _ _ (rest p.1 (List.fst_mem_of_mem_zipIdx tail))).symm
  · rintro ⟨a,sat,links⟩ F used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    exact (factor_exact G p.2 p.1 w).mpr ⟨a,sat p.1 (List.fst_mem_of_mem_zipIdx hp),links p hp⟩

def coordinatesOf (G : Equations) (fs : Body) (a : Assignment) : Assignment := fun name =>
  let (i,j) := Nat.unpair (name/2)
  match fs[i]?,G[j]? with
  | some f,some e => value f.1 e a
  | _,_ => false

theorem coordinates_describe (G : Equations) (fs : Body) (a : Assignment) :
    describes G fs 0 (coordinatesOf G fs a) a := by
  intro p hp q hq
  have pair : coordinate p.2 q.2 / 2 = Nat.pair p.2 q.2 := by unfold coordinate; omega
  simp only [coordinatesOf,pair,Nat.unpair_pair,List.mem_zipIdx_iff_getElem?.mp hp,
    List.mem_zipIdx_iff_getElem?.mp hq]

def guard (G : Equations) (fs : Body) : Equations :=
  G.zipIdx.map (fun q => ⟨fs.zipIdx.map (fun p => coordinate p.2 q.2),q.1.rhs⟩)

theorem guard_length (G : Equations) (fs : Body) : (guard G fs).length = G.length := by
  simp [guard]

private theorem total (G : Equations) (fs : Body) (base : Nat) (valid : Valid fs) (w a : Assignment)
    (links : describes G fs base w a) (q : Eqn × Nat) (hq : q ∈ G.zipIdx) :
    ((fs.zipIdx base).map (fun p => w (coordinate p.2 q.2))).sum = value (support fs) q.1 a := by
  induction fs generalizing base with
  | nil => simp [support,value,restrict,Bool.zero_eq_false]
  | cons f fs ih =>
    obtain ⟨_,apart,tailValid⟩ := valid_cons.mp valid
    have separate (v : Nat) (hv : v ∈ f.1) : v ∉ support fs := by
      intro seen
      obtain ⟨g,hg,inside⟩ := mem_support.mp seen
      exact apart g hg hv inside
    have split : value (support (f::fs)) q.1 a = value f.1 q.1 a + value (support fs) q.1 a := by
      have h := signature_append [q.1] f.1 (support fs) a separate
      simpa only [support,List.flatMap_cons,signature,List.map_cons,List.map_nil,add,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.cons.injEq,and_true] using h
    have tailLinks : describes G fs (base+1) w a := fun p hp => links p (List.mem_cons_of_mem _ hp)
    simp only [List.zipIdx_cons,List.map_cons,List.sum_cons]
    rw [links (f,base) List.mem_cons_self q hq,ih (base+1) tailValid tailLinks,split]

def complete (G : Equations) (fs : Body) : Body := fs++[free G fs]

theorem complete_valid (G : Equations) (fs : Body) (valid : Valid fs) : Valid (complete G fs) := by
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with h | one
    · exact valid.1 f h
    · obtain rfl := List.mem_singleton.mp one
      intro F hF
      obtain rfl := List.mem_singleton.mp hF
      simp [Affine.scope]
  · apply List.pairwise_append.mpr
    refine ⟨valid.2,by simp,?_⟩
    intro f hf g hg v hv hw
    obtain rfl := List.mem_singleton.mp hg
    have off : v ∉ support fs := by simpa using (List.mem_filter.mp hw).2
    exact off (mem_support.mpr ⟨f,hf,hv⟩)

theorem complete_exact (G : Equations) (fs : Body) (a : Assignment) : Holds (complete G fs) a ↔ Holds fs a := by
  rw [complete,holds_append]
  simp [Holds,Local,free,AffineSystem.Holds]

private theorem complete_value {G : Equations} {fs : Body} {e : Eqn} (he : e ∈ G) (a : Assignment) :
    value (support (complete G fs)) e a = linear e.vars a := by
  unfold value restrict linear
  have good : e.vars.filter ((support (complete G fs)).contains ·) = e.vars := by
    apply List.filter_eq_self.mpr
    intro v hv
    apply List.contains_iff_mem.mpr
    by_cases inside : v ∈ support fs
    · obtain ⟨f,hf,seen⟩ := mem_support.mp inside
      exact mem_support.mpr ⟨f,List.mem_append_left _ hf,seen⟩
    · have seen : v ∈ (free G fs).1 := by simp [free,inside,XORSAT.mem_labels.mpr ⟨e,he,hv⟩]
      exact mem_support.mpr ⟨_,List.mem_append_right _ List.mem_cons_self,seen⟩
  rw [good]

theorem guard_linear_coordinates (G : Equations) (fs : Body) (valid : Valid fs)
    (q : Eqn × Nat) (hq : q ∈ G.zipIdx) (a : Assignment) :
    linear ((complete G fs).zipIdx.map (fun p => coordinate p.2 q.2))
      (coordinatesOf G (complete G fs) a) = linear q.1.vars a := by
  unfold linear
  rw [List.map_map]
  exact (total G _ 0 (complete_valid G fs valid) _ a (coordinates_describe G _ a) q hq).trans
    (complete_value (List.fst_mem_of_mem_zipIdx hq) a)

theorem guard_exact (G : Equations) (fs : Body) (valid : Valid fs) (w a : Assignment)
    (links : describes G (complete G fs) 0 w a) : (guard G (complete G fs)).Holds w ↔ G.Holds a := by
  simp only [guard,AffineSystem.Holds,List.forall_mem_map]
  have one (q : Eqn × Nat) (hq : q ∈ G.zipIdx) :
      (⟨(complete G fs).zipIdx.map (fun p => coordinate p.2 q.2),q.1.rhs⟩ : Eqn).Holds w ↔ q.1.Holds a := by
    unfold AffineEquation.Holds
    rw [List.map_map]
    change ((complete G fs).zipIdx.map (fun p => w (coordinate p.2 q.2))).sum = q.1.rhs ↔
      linear q.1.vars a = q.1.rhs
    rw [total G _ 0 (complete_valid G fs valid) w a links q hq,
      complete_value (List.fst_mem_of_mem_zipIdx hq) a]
  constructor
  · intro sat e he
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp he
    have hq : (e,j) ∈ G.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hj,eq])
    exact (one _ hq).mp (sat _ hq)
  · intro sat q hq
    exact (one q hq).mpr (sat _ (List.fst_mem_of_mem_zipIdx hq))

def compile (G : Equations) (fs : Body) : Equations × Body :=
  let ls := complete G fs
  (guard G ls,product G ls)

theorem compile_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    (∃ w, Holds (compile G fs).2 w ∧ (compile G fs).1.Holds w) ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  have full := complete_valid G fs valid
  constructor
  · rintro ⟨w,models,shared⟩
    obtain ⟨a,sat,links⟩ := (product_models G _ 0 full w).mp models
    exact ⟨a,(complete_exact G fs a).mp sat,(guard_exact G fs valid w a links).mp shared⟩
  · rintro ⟨a,sat,shared⟩
    let w := coordinatesOf G (complete G fs) a
    have links := coordinates_describe G (complete G fs) a
    exact ⟨w,(product_models G _ 0 full w).mpr ⟨a,(complete_exact G fs a).mpr sat,links⟩,
      (guard_exact G fs valid w a links).mpr shared⟩

theorem compile_valid (G : Equations) (fs : Body) : Valid (compile G fs).2 := product_valid G _ 0

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.product_models
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.compile_exact
