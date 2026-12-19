import ResidualAffineDenialOrbitPairHullSweep

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.SparseHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString (enumList mem_enumList)
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open PeriodQuotient (Good)

set_option maxHeartbeats 5400000
set_option maxRecDepth 24000

def bank (ns : List Nat) (word : Word) : Table :=
  (ns.map fun v => ⟨[v],false⟩,[word])

def patterns : List (List Nat × Word) :=
  [([1,2,3],[true,false,true]),
   ([3,4,5],[false,false,false]),
   ([0,3,5],[true,false,true]),
   ([0,1,5],[false,false,true]),
   ([2,3,5],[true,true,false]),
   ([1,3,4],[true,false,true]),
   ([0,1,3],[true,false,true]),
   ([1,2,5],[true,true,true]),
   ([1,4,5],[false,true,false]),
   ([0,2,4],[false,false,false])]

def fixture : List Table := patterns.map (fun p => bank p.1 p.2)

private def valid (t : Table) : Bool :=
  (decide t.2.Nodup && t.2.all (fun w => w.length == t.1.length)) &&
  ((t.1.length == 3 && charge 3 [] t == 1) && t.1.all (fun e => e.vars.all (· < 6)))

private theorem checked : fixture.all valid = true := by decide +kernel

private theorem shape (t : Table) (ht : t ∈ fixture) :
    Good t ∧ t.1.length = 3 ∧ charge 3 [] t = 1 ∧ ∀ e ∈ t.1, ∀ v ∈ e.vars, v < 6 := by
  have h := List.all_eq_true.mp checked t ht
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1,h.2.1.1,h.2.1.2,h.2.2⟩

private theorem small_total {ts : List Table} (within : ts ⊆ fixture) : total 3 ([],ts) = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have next := ih (fun _ h => within (List.mem_cons_of_mem _ h))
    change charge 3 [] t + total 3 ([],ts) = ts.length + 1
    rw [(shape t (within List.mem_cons_self)).2.2.1, next, Nat.add_comm]

theorem triple_light {ts : List Table} (within : ts ⊆ fixture) (small : ts.length ≤ 3) :
    light 3 ([],ts) = true := by
  unfold light
  rw [small_total within]
  exact decide_eq_true (by omega)

theorem triple_span {ts : List Table} (within : ts ⊆ fixture) (small : ts.length ≤ 3) (G : Equations) :
    (∀ a, Models ([],ts) a → G.Holds a) ↔ ∀ a, G.Holds a := by
  refine (sparse_exact (p := ([],ts)) (cap := 3) ?_ (triple_light within small) G).trans ?_
  · intro t ht
    exact ⟨(shape t (within ht)).1,(shape t (within ht)).2.1.le⟩
  · simp [AffineSystem.Holds]

private def readWord (w : Word) (v : Nat) : Bool := w[v]?.getD false

private def hits (a : Assignment) : Bool :=
  fixture.any fun t => t.2.contains (signature t.1 a)

private theorem finite_cover : (enumList 6).all (fun w => hits (readWord w)) = true := by
  decide +kernel

theorem fixture_unsat : ¬ ∃ a, Models ([],fixture) a := by
  rintro ⟨a,_,survives⟩
  let w := (List.range 6).map a
  have visible : w ∈ enumList 6 := mem_enumList.mpr (by simp [w])
  have observed := List.all_eq_true.mp finite_cover w visible
  obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp observed
  have agrees (v : Nat) (hv : v < 6) : readWord w v = a v := by
    simp [readWord,w,hv]
  have same : signature t.1 (readWord w) = signature t.1 a := by
    unfold signature
    apply List.map_congr_left
    intro e he
    change (e.vars.map (readWord w)).sum = (e.vars.map a).sum
    rw [List.map_congr_left (fun v hv => agrees v ((shape t ht).2.2.2 e he v hv))]
  exact survives t ht (same ▸ (List.contains_iff_mem.mp hit))

private def clause (ns : List Nat) (word : Word) : Clause Nat :=
  List.zipWith (fun v b => (v,!b)) ns word

def raw : CNF Nat := patterns.map (fun p => clause p.1 p.2)

private theorem denied_matches (ns : List Nat) (word : Word) :
    AffineClauseVolume.deny (clause ns word) = TwoKernels.pinned (bank ns word).1 word := by
  induction ns generalizing word with
  | nil => rfl
  | cons v ns ih =>
    cases word with
    | nil => rfl
    | cons b word =>
      change AffineClauseLearning.pin (v,!!b) :: AffineClauseVolume.deny (clause ns word) =
        AffineDenialOrbit.rowWith b ⟨[v],false⟩ :: TwoKernels.pinned (bank ns word).1 word
      rw [ih,Bool.not_not]
      rfl

theorem raw_models (a : Assignment) : raw.eval a = true ↔ Models ([],fixture) a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro on
    refine ⟨by simp [AffineSystem.Holds],?_⟩
    intro t ht hit
    obtain ⟨⟨ns,word⟩,used,rfl⟩ := List.mem_map.mp ht
    have code : signature (bank ns word).1 a = word := List.mem_singleton.mp hit
    have fit : word.length = (bank ns word).1.length := (shape _ ht).1.2 _ (List.mem_singleton_self _)
    have off := (AffineClauseVolume.deny_exact ..).mp
      ((denied_matches ..).symm ▸ (TwoKernels.pinned_exact fit a).mpr code)
    exact Bool.false_ne_true (off.symm.trans (on _ (List.mem_map_of_mem used)))
  · intro on c hc
    obtain ⟨⟨ns,word⟩,used,rfl⟩ := List.mem_map.mp hc
    by_contra no
    have ht : bank ns word ∈ fixture := List.mem_map_of_mem used
    have fit : word.length = (bank ns word).1.length := (shape _ ht).1.2 _ (List.mem_singleton_self _)
    have off := (AffineClauseVolume.deny_exact ..).mpr (Bool.eq_false_iff.mpr no)
    have code := (TwoKernels.pinned_exact fit a).mp ((denied_matches ..) ▸ off)
    exact on.2 _ ht (List.mem_singleton.mpr code)

theorem raw_unsat : ¬ raw.Satisfiable :=
  fun ⟨a,ha⟩ => fixture_unsat ⟨a,(raw_models a).mp ha⟩

theorem raw_width : ∀ c ∈ raw, c.length = 3 := by
  intro c hc
  obtain ⟨⟨ns,word⟩,used,rfl⟩ := List.mem_map.mp hc
  have ht : bank ns word ∈ fixture := List.mem_map_of_mem used
  have fit : word.length = ns.length := by
    simpa [bank] using (shape _ ht).1.2 word (List.mem_singleton_self _)
  have len : ns.length = 3 := by simpa [bank] using (shape _ ht).2.1
  simp [clause,List.length_zipWith,fit,len]

theorem half_threshold :
    total 1 ([],[bank [0] [false]]) = 1 ∧ light 1 ([],[bank [0] [false]]) = false ∧
      ∀ a, Models ([],[bank [0] [false]]) a → a 0 = true := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro a on
  have clear := on.2 (bank [0] [false]) (List.mem_singleton_self _)
  cases bit : a 0 <;> simp [bank,signature,reading,bit] at clear ⊢

def round (F : Equations) : Equations := F ++ PairHull.learned (Feedback.bare F,fixture)

theorem no_pair_progress {F : Equations} (taut : ∀ a, F.Holds a) : ∀ a, (round F).Holds a := by
  have good (t : Table) (ht : t ∈ fixture) := (shape t ht).1
  intro a
  refine (holds_append ..).mpr ⟨taut a,?_⟩
  rw [PairHull.learned_eq (p := (Feedback.bare F,fixture)) good]
  intro e he
  obtain ⟨left,hl,found⟩ := List.mem_flatMap.mp he
  obtain ⟨right,hr,inHull⟩ := List.mem_flatMap.mp found
  let req := PairHull.pairRequest (Feedback.bare F,fixture) left right
  have within : ([left,right] : List Table) ⊆ fixture := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact hl
    · exact hr
  have all := (triple_span within (by simp) (PairHull.hull req)).mp ?_
  · exact all a e inHull
  · intro b model
    apply PairHull.hull_sound (p := req) ⟨good left hl,good right hr⟩ (XORSAT.nodup_labels _)
    exact ⟨by simpa [req,PairHull.pairRequest,Feedback.origin] using taut b,
      model.2 left (by simp),model.2 right (by simp)⟩

theorem repeated_pair_progress (n : Nat) : ∀ a, (round^[n] ([] : Equations)).Holds a := by
  induction n with
  | zero => simp [AffineSystem.Holds]
  | succ n ih => simpa only [Function.iterate_succ_apply'] using no_pair_progress ih

#print axioms triple_span
#print axioms fixture_unsat
#print axioms raw_unsat
#print axioms raw_width
#print axioms half_threshold
#print axioms no_pair_progress
#print axioms repeated_pair_progress

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.SparseHull.Controls
