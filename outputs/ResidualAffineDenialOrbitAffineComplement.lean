import ResidualAffineDenialOrbitMissingWord
import ResidualAffineDenialOrbitCollectiveCover
import ResidualAffineDenialOrbitPeriodQuotientSolve

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)
open CollectiveCover (Fiber conditioned)
open PeriodQuotient (Good render compress)

set_option maxRecDepth 20000
set_option maxHeartbeats 4700000

def localQuery (p : Fiber × Table) : Query := (conditioned p.1,render (CollectiveCover.restrict p.1 p.2))

def table (q : Query) : Table :=
  let key := chart q.1 q.2
  (key,occupied q.1 key q.2)

def prepare (p : Fiber × Table) : Table := compress (table (localQuery p))

def learn (p : Fiber × Table) : Option Equations := complement (prepare p)

def notes (p : Fiber × List Table) : List (Option Equations) :=
  p.2.map fun t => learn (p.1,t)

def augment (p : Equations × List (Option Equations)) : Equations :=
  p.1 ++ (p.2.filterMap id).flatten

def conclude (p : Equations × List (Option Equations)) : Option Bool :=
  if XORSAT.solve (augment p) then
    if p.2.all Option.isSome then some true else none
  else some false

def run (p : Fiber × List Table) : Option Bool :=
  conclude (conditioned p.1,notes p)

def refutes (p : Fiber × List Table) : Bool := run p == some false

def Survives (p : Fiber × List Table) : Prop :=
  ∃ a : Assignment, (conditioned p.1).Holds a ∧ ∀ t ∈ p.2, signature t.1 a ∉ t.2

theorem local_shape {p : Fiber} {t : Table}
    (size : p.2.length = p.1.2.length) (live : XORSAT.Satisfiable (conditioned p))
    (good : Good t) :
    Good (CollectiveCover.restrict p t) ∧ ∀ w ∈ (CollectiveCover.restrict p t).2,
      XORSAT.Satisfiable (TwoKernels.leftRegion (conditioned p) t.1 w) := by
  have test (w : Word) := CollectiveCover.mem_restrict (w := w) size live good.2
  have sub : (CollectiveCover.restrict p t).2.Sublist t.2 := by
    rw [CollectiveCover.word_filter]
    exact List.filter_sublist
  exact ⟨⟨sub.nodup good.1,fun _ hw => good.2 _ ((test _).mp hw).1⟩,fun _ hw => ((test _).mp hw).2⟩

theorem table_compiles {p : Fiber} {t : Table}
    (size : p.2.length = p.1.2.length) (live : XORSAT.Satisfiable (conditioned p))
    (good : Good t) : Cells.compile (localQuery (p,t)) = some (table (localQuery (p,t))) := by
  let q := localQuery (p,t)
  obtain ⟨shape,reachable⟩ := local_shape size live good
  have noDead : liveDenials q = q.2 := by
    apply List.filter_eq_self.mpr
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    exact (XORSAT.solve_eq_true_iff _).mpr (reachable w hw)
  have homogeneous (d e : Equations) (hd : d ∈ q.2) (he : e ∈ q.2) : TwoKernels.sameKernel q.1 d e := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    apply (CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.parallel_exact ..).mpr
    intro a
    change (zeroRows (q.1 ++ TwoKernels.pinned t.1 w)).Holds a ↔
      (zeroRows (q.1 ++ TwoKernels.pinned t.1 z)).Holds a
    have widthW : w.length = t.1.length := shape.2 w hw
    have widthZ : z.length = t.1.length := shape.2 z hz
    rw [TwoKernels.zero_append,TwoKernels.zero_append,
      TwoKernels.zero_pinned widthW,TwoKernels.zero_pinned widthZ]
  have detectsAll : detects q.1 (chart q.1 q.2) q.2 = true := by
    apply List.all_eq_true.mpr
    intro d hd
    have head : q.2.headD [] ∈ q.2 := by
      cases eq : q.2 with
      | nil => exact (List.ne_nil_of_mem hd eq).elim
      | cons first rest => simp
    exact TwoKernels.sameKernel_trans (TwoKernels.chart_sameKernel q.1 q.2)
      (homogeneous _ d head hd)
  change Cells.compile q = some (table q)
  simp [Cells.compile,noDead,assemble,detectsAll,table]

theorem prepare_models {p : Fiber} {t : Table}
    (size : p.2.length = p.1.2.length) (good : Good t) {a : Assignment}
    (fit : (conditioned p).Holds a) :
    signature (prepare (p,t)).1 a ∈ (prepare (p,t)).2 ↔ signature t.1 a ∈ t.2 := by
  let q := localQuery (p,t)
  have made := table_compiles size ⟨a,fit⟩ good
  obtain ⟨nd,_,wide⟩ := Cells.compile_sparse made
  have cropped := (local_shape size ⟨a,fit⟩ good).1
  exact ((PeriodQuotient.compress_exact (t := table q) ⟨nd,wide⟩ a).trans
    ((Cells.compile_models made fit).trans
      ((PeriodQuotient.render_exact cropped a).trans (CollectiveCover.restricted_event fit size good.2))))

theorem learn_exact {p : Fiber} {t : Table} {R : Equations}
    (size : p.2.length = p.1.2.length) (good : Good t) {a : Assignment}
    (fit : (conditioned p).Holds a) (found : learn (p,t) = some R) :
    R.Holds a ↔ signature t.1 a ∉ t.2 :=
  (complement_exact (PeriodQuotient.compress_good _) found a).trans (not_congr (prepare_models size good fit))

private theorem augment_models {p : Fiber × List Table} (size : p.1.2.length = p.1.1.2.length)
    (shape : ∀ t ∈ p.2,Good t) (a : Assignment) :
    (augment (conditioned p.1,notes p)).Holds a ↔
      (conditioned p.1).Holds a ∧
        ∀ t ∈ p.2, (learn (p.1,t)).isSome = true → signature t.1 a ∉ t.2 := by
  rw [augment,holds_append]
  apply and_congr_right
  intro fit
  simp only [AffineSystem.Holds,List.forall_mem_flatten,List.mem_filterMap,notes,List.mem_map]
  constructor
  · intro all t ht yes
    cases h : learn (p.1,t) with
    | none => simp [h] at yes
    | some R =>
      exact (learn_exact size (shape t ht) fit h).mp
        (all R ⟨some R,⟨t,ht,h⟩,rfl⟩)
  · rintro clear R ⟨out,⟨t,ht,eq⟩,rfl⟩
    exact (learn_exact size (shape t ht) fit eq).mpr (clear t ht (by simp [eq]))

theorem run_exact {p : Fiber × List Table} {b : Bool}
    (size : p.1.2.length = p.1.1.2.length) (shape : ∀ t ∈ p.2,Good t)
    (hit : run p = some b) : b = true ↔ Survives p := by
  unfold run conclude at hit
  split at hit
  · rename_i solved
    split at hit
    · rename_i all
      obtain rfl := (Option.some.inj hit).symm
      refine ⟨fun _ => ?_,fun _ => rfl⟩
      obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff _).mp solved
      obtain ⟨base,clear⟩ := (augment_models size shape a).mp fit
      refine ⟨a,base,fun t ht => clear t ht ?_⟩
      exact List.all_eq_true.mp all _ (List.mem_map_of_mem ht)
    · contradiction
  · rename_i fail
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
    rintro ⟨a,base,clear⟩
    have ok := (augment_models size shape a).mpr ⟨base,fun t ht _ => clear t ht⟩
    exact (fail ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ok⟩)).elim

theorem run_decides {p : Fiber × List Table} (all : ∀ t ∈ p.2,(learn (p.1,t)).isSome = true) :
    ∃ b, run p = some b := by
  have ready : (notes p).all Option.isSome = true := by
    exact List.all_eq_true.mpr (fun _ h => by obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h; exact all t ht)
  simp only [run,conclude,ready,ite_true]
  split <;> exact ⟨_,rfl⟩

theorem run_decides_of_affine {p : Fiber × List Table}
    (all : ∀ t ∈ p.2, AffineOutside (prepare (p.1,t))) : ∃ b, run p = some b := by
  apply run_decides
  intro t ht
  obtain ⟨rows,found⟩ := complement_available (table (localQuery (p.1,t))) (all t ht)
  simp only [learn,prepare,found,Option.isSome_some]

theorem refutes_sound {p : Fiber × List Table}
    (size : p.1.2.length = p.1.1.2.length) (shape : ∀ t ∈ p.2,Good t)
    (yes : refutes p = true) {a : Assignment} (fit : (conditioned p.1).Holds a) :
    ∃ t ∈ p.2, signature t.1 a ∈ t.2 := by
  classical
  by_contra clear
  push Not at clear
  exact Bool.false_ne_true ((run_exact size shape (beq_iff_eq.mp yes)).mpr ⟨a,fit,clear⟩)

#print axioms prepare_models
#print axioms learn_exact
#print axioms run_exact
#print axioms run_decides
#print axioms run_decides_of_affine
#print axioms refutes_sound
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement
