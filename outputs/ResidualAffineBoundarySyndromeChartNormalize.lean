import ResidualAffineBoundarySyndromeChartCoverNative

/-! Put observed violation sets onto shared smaller coordinate lists before combining them. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope words words_complete bit bit_tabulate tabulate shift permits
  permits_iff equation_exact local_annihilator)

local notation "observe" => BinaryTorsoPath.TwoCut.ScopedFlips.restrict
local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1700000

def joint (F : Equations) (s t : Scope) (v w : Observation) : Bool :=
  XORSAT.solve (pins s v ++ pins t w ++ F)

theorem joint_exact (F : Equations) (s t : Scope) (v w : Observation) :
    joint F s t v w = true ↔ ∃ a : Assignment, F.Holds a ∧ observe s a = v ∧ observe t a = w := by
  simp only [joint,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,holds_append,pins_exact]
  exact exists_congr fun _ => by tauto

def hit (b : Bool) (F : Equations) (e : Entry) (t : Scope) (w : Observation) : Bool :=
  words.any fun v => (bit e.2 v == b) && joint F e.1 t v w

theorem hit_exact (b : Bool) (F : Equations) (e : Entry) (t : Scope) (w : Observation) :
    hit b F e t w = true ↔
      ∃ a : Assignment, F.Holds a ∧ observe t a = w ∧ bit e.2 (observe e.1 a) = b := by
  simp only [hit,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,joint_exact]
  constructor
  · rintro ⟨v,_,hb,a,ha,atV,atW⟩
    exact ⟨a,ha,atW,atV.symm ▸ hb⟩
  · rintro ⟨a,ha,atW,hb⟩
    exact ⟨_,words_complete _,hb,a,ha,rfl,atW⟩

def uniform (F : Equations) (e : Entry) (t : Scope) : Bool :=
  words.all fun w => !(hit true F e t w && hit false F e t w)

def Uniform (F : Equations) (e : Entry) (t : Scope) : Prop :=
  ∀ a b : Assignment, F.Holds a → F.Holds b → observe t a = observe t b →
    (BlocksAt e a ↔ BlocksAt e b)

theorem uniform_exact (F : Equations) (e : Entry) (t : Scope) :
    uniform F e t = true ↔ Uniform F e t := by
  simp only [uniform,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro safe a b ha hb same
    have forward {x y : Assignment} (hx : F.Holds x) (hy : F.Holds y)
        (matchBits : observe t x = observe t y) (on : BlocksAt e x) : BlocksAt e y := by
      apply Bool.eq_true_of_not_eq_false
      intro off
      exact safe (observe t x) (words_complete _) (Bool.and_eq_true_iff.mpr
        ⟨(hit_exact ..).mpr ⟨x,hx,rfl,on⟩,(hit_exact ..).mpr ⟨y,hy,matchBits.symm,off⟩⟩)
    exact ⟨forward ha hb same,forward hb ha same.symm⟩
  · intro safe w _ bad
    have both := Bool.and_eq_true_iff.mp bad
    obtain ⟨a,ha,wa,on⟩ := (hit_exact ..).mp both.1
    obtain ⟨b,hb,wb,off⟩ := (hit_exact ..).mp both.2
    have yes := (safe a b ha hb (wa.trans wb.symm)).mp on
    exact Bool.noConfusion (yes.symm.trans off)

theorem own_uniform (F : Equations) (e : Entry) : uniform F e e.1 = true := by
  apply (uniform_exact ..).mpr
  intro a b _ _ same
  simp only [BlocksAt,same]

def singles (s : Scope) : List Scope := [(s.1,s.1,s.1),(s.2.1,s.2.1,s.2.1),(s.2.2,s.2.2,s.2.2)]

def pairs (s : Scope) : List Scope := [(s.1,s.2.1,s.2.1),(s.1,s.2.2,s.2.2),(s.2.1,s.2.2,s.2.2)]

def catalog (p : State) : List Scope :=
  let ss := scopes p
  ((ss.flatMap singles) ++ (ss.flatMap pairs) ++ ss).dedup

def key (F : Equations) (ss : List Scope) (e : Entry) : Scope :=
  (ss.find? (uniform F e)).getD e.1

theorem key_uniform (F : Equations) (ss : List Scope) (e : Entry) : uniform F e (key F ss e) = true := by
  unfold key
  cases h : ss.find? (uniform F e) with
  | none => exact own_uniform F e
  | some s => exact List.find?_some h

theorem source_in_catalog {p : State} {e : Entry} (he : e ∈ retained p) : e.1 ∈ catalog p := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (retained_subset p he)
  exact List.mem_dedup.mpr (List.mem_append_right _ hs)

def reframe (F : Equations) (ss : List Scope) (e : Entry) : Entry :=
  let s := key F ss e
  (s,tabulate (hit true F e s))

theorem reframe_witness (F : Equations) (ss : List Scope) (e : Entry) (w : Observation) :
    bit (reframe F ss e).2 w = true ↔
      ∃ a : Assignment, F.Holds a ∧ observe (reframe F ss e).1 a = w ∧ BlocksAt e a := by
  simp only [reframe,bit_tabulate,hit_exact,BlocksAt]

theorem reframe_exact {F : Equations} {ss : List Scope} {e : Entry} {a : Assignment} (base : F.Holds a) :
    BlocksAt (reframe F ss e) a ↔ BlocksAt e a := by
  change bit (reframe F ss e).2 (observe (reframe F ss e).1 a) = true ↔ _
  rw [reframe_witness]
  constructor
  · rintro ⟨b,hb,same,no⟩
    exact ((uniform_exact F e _).mp (key_uniform F ss e) b a hb base same).mp no
  · exact fun h => ⟨a,base,rfl,h⟩

private theorem observe_translate (s : Scope) (a d : Assignment) :
    observe s (translate a d) = shift (observe s a) (observe s d) := rfl

private theorem shift_twice (w d : Observation) : shift (shift w d) d = w := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨x,y,z⟩ := d
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

def Carries (F : Equations) (d : Assignment) (e g : Entry) : Prop :=
  ∀ a : Assignment, F.Holds a → (BlocksAt e a ↔ BlocksAt g (translate a d))

theorem carries_symm {F : Equations} {d : Assignment} {e g : Entry}
    (kernel : (Adaptive.Orbit.kernel F).Holds d) (move : Carries F d e g) : Carries F d g e := by
  intro a ha
  have yes := move (translate a d) (AffineTriangularPivots.xor_board ha ((kernel_exact ..).mp kernel))
  rw [AffineTriangularPivots.xor_twice] at yes
  exact yes.symm

theorem uniform_carried {F : Equations} {d : Assignment} {e g : Entry}
    (kernel : (Adaptive.Orbit.kernel F).Holds d) (move : Carries F d e g) (t : Scope) :
    uniform F e t = uniform F g t := by
  apply Bool.eq_iff_iff.mpr
  rw [uniform_exact,uniform_exact]
  have share {x y : Entry} (h : Carries F d x y) (u : Uniform F y t) : Uniform F x t := by
    intro a b ha hb same
    have forward {w : Assignment} (hw : F.Holds w) :=
      AffineTriangularPivots.xor_board hw ((kernel_exact ..).mp kernel)
    have agree : observe t (translate a d) = observe t (translate b d) := by
      simp only [observe_translate,same]
    exact (h a ha).trans ((u _ _ (forward ha) (forward hb) agree).trans (h b hb).symm)
  exact ⟨share (carries_symm kernel move),share move⟩

theorem key_carried {F : Equations} {ss : List Scope} {d : Assignment} {e g : Entry}
    (present : e.1 ∈ ss) (kernel : (Adaptive.Orbit.kernel F).Holds d) (move : Carries F d e g) :
    key F ss e = key F ss g := by
  have tests : uniform F e = uniform F g := funext (uniform_carried kernel move)
  unfold key
  rw [← tests]
  cases h : ss.find? (uniform F e) with
  | none => exact ((List.find?_eq_none.mp h) _ present (own_uniform F e)).elim
  | some s => rfl

def normalized (p : State) : List Entry := (retained p).map (reframe p.1 (catalog p))

def groupAt (es : List Entry) (s : Scope) : Entry :=
  (s,tabulate fun w => es.any fun e => (e.1 == s) && bit e.2 w)

def merged (es : List Entry) : List Entry :=
  ((es.map Prod.fst).dedup).map (groupAt es)

theorem groupAt_exact (es : List Entry) (s : Scope) (a : Assignment) :
    BlocksAt (groupAt es s) a ↔ ∃ e ∈ es, e.1 = s ∧ BlocksAt e a := by
  simp only [groupAt,BlocksAt,bit_tabulate,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  exact exists_congr fun e => and_congr_right fun _ => and_congr_right fun eq => by rw [eq]

theorem merge_preserves (es : List Entry) (a : Assignment) :
    BlocksAny (merged es) a ↔ BlocksAny es a := by
  constructor
  · rintro ⟨e,inMerge,denied⟩
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp inMerge
    obtain ⟨g,hg,_,no⟩ := (groupAt_exact ..).mp denied
    exact ⟨g,hg,no⟩
  · rintro ⟨g,hg,no⟩
    exact ⟨groupAt es g.1,List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem hg)),
      (groupAt_exact ..).mpr ⟨g,hg,rfl,no⟩⟩

def observations (p : State) : List Entry := merged (normalized p)

theorem observation_preserves {p : State} {a : Assignment} (base : p.1.Holds a) :
    BlocksAny (observations p) a ↔ BlocksAny (retained p) a := by
  rw [observations,merge_preserves]
  constructor
  · rintro ⟨g,hg,no⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact ⟨e,he,(reframe_exact base).mp no⟩
  · rintro ⟨e,he,no⟩
    exact ⟨_,List.mem_map_of_mem he,(reframe_exact base).mpr no⟩

theorem formula_exact {p : State} {a : Assignment} (base : p.1.Holds a) :
    p.2.eval a = true ↔ (uncovered p).eval a = true ∧ ¬ BlocksAny (observations p) a := by
  rw [observation_preserves base]
  exact Prune.formula_exact base

private theorem realized {p : State} {e : Entry} (he : e ∈ observations p) (w : Observation)
    (yes : bit e.2 w = true) : ∃ a : Assignment, p.1.Holds a ∧ observe e.1 a = w := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp he
  simp only [groupAt,bit_tabulate,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨g,hg,coords,hit⟩ := yes
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,ha,read,_⟩ := (reframe_witness ..).mp hit
  exact ⟨a,ha,coords ▸ read⟩

theorem entry_permits {p : State} {e : Entry} {d : Assignment} (he : e ∈ observations p) :
    permits e.2 (observe e.1 d) = true ↔
      ∀ a : Assignment, p.1.Holds a → (BlocksAt e a ↔ BlocksAt e (translate a d)) := by
  rw [permits_iff]
  constructor
  · intro enabled a _
    unfold BlocksAt
    rw [observe_translate]
    exact iff_of_eq (congrArg (· = true) (enabled (observe e.1 a)))
  · intro stable w
    apply Bool.eq_iff_iff.mpr
    have carry (v : Observation) (h : bit e.2 v = true) :
        bit e.2 (shift v (observe e.1 d)) = true := by
      obtain ⟨a,ha,rfl⟩ := realized he v h
      rw [← observe_translate]
      exact (stable a ha).mp h
    exact ⟨carry w,fun h => shift_twice w (observe e.1 d) ▸ carry _ h⟩

theorem exchanged_groups_preserved {p : State} {d : Assignment} (kernel : (Adaptive.Orbit.kernel p.1).Holds d)
    (permutes : ∀ e ∈ retained p, ∃ g ∈ retained p, Carries p.1 d e g) :
    ∀ e ∈ observations p, Carries p.1 d e e := by
  intro e he
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp he
  have forward (a : Assignment) (ha : p.1.Holds a) (no : BlocksAt (groupAt (normalized p) s) a) :
      BlocksAt (groupAt (normalized p) s) (translate a d) := by
    obtain ⟨e,used,same,denied⟩ := (groupAt_exact ..).mp no
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨t,ht,move⟩ := permutes r hr
    have equal := key_carried (source_in_catalog hr) kernel move
    have hb := AffineTriangularPivots.xor_board ha ((kernel_exact ..).mp kernel)
    exact (groupAt_exact ..).mpr ⟨reframe p.1 (catalog p) t,List.mem_map_of_mem ht,equal.symm.trans same,
      (reframe_exact hb).mpr ((move a ha).mp ((reframe_exact ha).mp denied))⟩
  intro a ha
  have hb := AffineTriangularPivots.xor_board ha ((kernel_exact ..).mp kernel)
  exact ⟨forward a ha,fun h => AffineTriangularPivots.xor_twice a d ▸ forward _ hb h⟩

def directions (p : State) : Equations :=
  Repair.directions (p.1,uncovered p) ++ (observations p).flatMap entryRows

theorem directions_exact (p : State) (d : Assignment) :
    (directions p).Holds d ↔
      (Adaptive.Orbit.kernel p.1).Holds d ∧
      (∀ c ∈ uncovered p, ∀ a : Assignment, p.1.Holds a → c.eval (translate a d) = c.eval a) ∧
      (∀ e ∈ observations p, Carries p.1 d e e) := by
  rw [directions,holds_append,Repair.directions_exact]
  have reads : AffineSystem.Holds ((observations p).flatMap entryRows) d ↔
      ∀ e ∈ observations p, permits e.2 (observe e.1 d) = true := by
    simp only [AffineSystem.Holds,List.forall_mem_flatMap]
    refine forall_congr' fun e => forall_congr' fun _ => ?_
    rw [local_annihilator]
    simp only [entryRows,List.forall_mem_map,equation_exact]
  rw [reads]
  constructor
  · rintro ⟨⟨kernel,free⟩,cert⟩
    exact ⟨kernel,free,fun e he => (entry_permits (d := d) he).mp (cert e he)⟩
  · rintro ⟨kernel,free,cert⟩
    exact ⟨⟨kernel,free⟩,fun e he => (entry_permits (d := d) he).mpr (cert e he)⟩

theorem directions_of_permutation {p : State} {d : Assignment}
    (kernel : (Adaptive.Orbit.kernel p.1).Holds d)
    (outside : ∀ c ∈ uncovered p, ∀ a : Assignment, p.1.Holds a → c.eval (translate a d) = c.eval a)
    (permutes : ∀ e ∈ retained p, ∃ g ∈ retained p, Carries p.1 d e g) :
    (directions p).Holds d :=
  (directions_exact ..).mpr ⟨kernel,outside,exchanged_groups_preserved kernel permutes⟩

theorem directions_extend {p : State} {d : Assignment} (prior : (Prune.directions p).Holds d) :
    (directions p).Holds d := by
  obtain ⟨kernel,free,cert⟩ := (Prune.directions_exact ..).mp prior
  exact directions_of_permutation kernel free (fun e he => ⟨e,he,cert e he⟩)

theorem directions_preserve {p : State} {a d : Assignment} (model : AffineUnitPropagation.Holds p a)
    (cert : (directions p).Holds d) : AffineUnitPropagation.Holds p (translate a d) := by
  obtain ⟨kernel,free,stable⟩ := (directions_exact ..).mp cert
  have moved := AffineTriangularPivots.xor_board model.1 ((kernel_exact ..).mp kernel)
  obtain ⟨outside,clear⟩ := (formula_exact model.1).mp model.2
  refine ⟨moved,(formula_exact moved).mpr ⟨?_,?_⟩⟩
  · exact (CNF.eval_eq_true_iff ..).mpr
      fun c hc => (free c hc a model.1).trans ((CNF.eval_eq_true_iff ..).mp outside c hc)
  · rintro ⟨e,he,bad⟩
    exact clear ⟨e,he,(stable e he a model.1).mpr bad⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize
