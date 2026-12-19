import ResidualHornSharedProductCoordinates

/-! Expand binary falsification products on free coordinates and reuse the product closure. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Coordinates

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open SharedJoinHardness (Frames Joint)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Local holds_agree)

set_option maxHeartbeats 2700000
set_option maxRecDepth 19000

abbrev Kernel := Names × Equations

def falsity (t : Chart) (l : Literal Nat) : Form :=
  let f := form t l.1
  (f.1,f.2 + l.2)

private theorem falsity_exact (t : Chart) (l : Literal Nat) (a : Assignment) :
    eval (falsity t l) a = !(l.eval (restore t a)) := by
  change ((form t l.1).1.map a).sum + ((form t l.1).2 + l.2) =
    !((((form t l.1).1.map a).sum + (form t l.1).2) == l.2)
  cases h : ((form t l.1).1.map a).sum <;> cases b : (form t l.1).2 <;> cases l.2 <;> rfl

def cross (xs ys : Names) : Names := xs.flatMap fun u => ys.map (product u)

def linearPart (xs : Names) (b : Bool) : Names := if b then xs.map single else []

def multiply (f g : Form) : Eqn :=
  ⟨cross f.1 g.1 ++ linearPart f.1 g.2 ++ linearPart g.1 f.2,f.2 * g.2⟩

private theorem cross_sum (xs ys : Names) (a : Assignment) :
    ((cross xs ys).map (moments a)).sum = (xs.map a).sum * (ys.map a).sum := by
  induction xs with
  | nil => change 0 = 0 * (ys.map a).sum; exact (zero_mul _).symm
  | cons x xs ih =>
    have read : ((ys.map (product x)).map (moments a)).sum = a x * (ys.map a).sum := by
      rw [List.map_map,← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun y _ => moments_product a x y)
    change (((ys.map (product x)) ++ cross xs ys).map (moments a)).sum =
      (a x + (xs.map a).sum) * (ys.map a).sum
    rw [List.map_append,List.sum_append,read,ih,add_mul]

private theorem linear_sum (xs : Names) (b : Bool) (a : Assignment) :
    ((linearPart xs b).map (moments a)).sum = (xs.map a).sum * b := by
  cases b
  · change 0 = _ * false; exact (mul_zero _).symm
  · change ((xs.map single).map (moments a)).sum = _ * true
    rw [List.map_map]
    have same := List.map_congr_left (l := xs) (fun v _ => moments_single a v)
    change List.map (moments a ∘ single) xs = List.map a xs at same
    rw [same]
    exact (mul_one _).symm

theorem multiply_exact (f g : Form) (a : Assignment) :
    (multiply f g).Holds (moments a) ↔ eval f a * eval g a = false := by
  simp only [multiply,AffineEquation.Holds,List.map_append,List.sum_append,cross_sum,linear_sum,eval]
  cases (f.1.map a).sum <;> cases (g.1.map a).sum <;> cases f.2 <;> cases g.2 <;> decide

def unit (f : Form) : Eqn := ⟨f.1.map single,f.2⟩

private theorem unit_exact (f : Form) (a : Assignment) :
    (unit f).Holds (moments a) ↔ eval f a = false := by
  simp only [unit,AffineEquation.Holds,List.map_map,eval]
  have same := List.map_congr_left (l := f.1) (fun v _ => moments_single a v)
  change List.map (moments a ∘ single) f.1 = List.map a f.1 at same
  rw [same]
  cases (f.1.map a).sum <;> cases f.2 <;> decide

def clause (t : Chart) : Clause Nat → Eqn
  | [] => ⟨[],true⟩
  | [l] => unit (falsity t l)
  | l::r::_ => multiply (falsity t l) (falsity t r)

theorem clause_exact (t : Chart) (a : Assignment) (r : Clause Nat) (short : r.length ≤ 2) :
    (clause t r).Holds (moments a) ↔ r.eval (restore t a) = true := by
  rcases r with _ | ⟨l,_ | ⟨r,tail⟩⟩
  · simp [clause,AffineEquation.Holds,Clause.eval_nil,Bool.zero_eq_false]
  · simp [clause,unit_exact,falsity_exact,Clause.eval_cons,Clause.eval_nil]
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
    subst tail
    simp only [clause,multiply_exact,falsity_exact,Clause.eval_cons,Clause.eval_nil,Bool.or_false]
    cases l.eval (restore t a) <;> cases r.eval (restore t a) <;> decide

private theorem chart_names (p : Plan) (v : Nat) : (form (chart p) v).1 ⊆ p.2 := by
  intro w hw
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
  exact hj

theorem clause_scope (p : Plan) (r : Clause Nat) :
    (clause (chart p) r).vars ⊆ ProductAnchors.momentNames p.2 := by
  rcases r with _ | ⟨l,_ | ⟨r,tail⟩⟩
  · intro _ h; exact (List.not_mem_nil h).elim
  · intro x used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ProductAnchors.single_mem (chart_names p l.1 hv)
  · have xScope : (falsity (chart p) l).1 ⊆ p.2 := chart_names p l.1
    have yScope : (falsity (chart p) r).1 ⊆ p.2 := chart_names p r.1
    have linear {ns : Names} (inNames : ns ⊆ p.2) (b : Bool) :
        linearPart ns b ⊆ ProductAnchors.momentNames p.2 := by
      intro x used
      cases b
      · exact (List.not_mem_nil used).elim
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
        exact ProductAnchors.single_mem (inNames hj)
    intro x used
    rcases List.mem_append.mp used with first | last
    · rcases List.mem_append.mp first with both | middle
      · obtain ⟨u,hu,which⟩ := List.mem_flatMap.mp both
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp which
        exact ProductAnchors.product_mem (xScope hu) (yScope hv)
      · exact linear xScope _ middle
    · exact linear yScope _ last

def expanded (p : Frames) : Equations :=
  let raw := p.1.map (clause (chart (prepare p)))
  AffineRows.normalize (XORSAT.labels raw) raw

theorem expanded_exact {p : Frames} (thin : Thin p.1) (a : Assignment) :
    (expanded p).Holds (moments a) ↔ p.1.eval (restore (chart (prepare p)) a) = true := by
  rw [expanded,AffineRows.normalize_eval,CNF.eval_eq_true_iff]
  simp only [AffineSystem.Holds,List.forall_mem_map]
  exact forall₂_congr fun r hr => clause_exact _ _ _ (thin r hr)

theorem expanded_scope (p : Frames) : Local (ProductAnchors.momentNames (prepare p).2) (expanded p) := by
  intro e he v hv
  have board := AffineRows.normalize_board _ _ e he
  obtain ⟨g,hg,found⟩ := XORSAT.mem_labels.mp (board.subset hv)
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hg
  exact clause_scope (prepare p) r found

def makeKernel (p : Frames) : Kernel :=
  if XORSAT.solve p.2 then ((prepare p).2,expanded p) else ([],[⟨[],true⟩])

theorem kernel_scope (p : Frames) : Local (ProductAnchors.momentNames (makeKernel p).1) (makeKernel p).2 := by
  by_cases live : XORSAT.solve p.2 = true
  · simpa only [makeKernel,live,ite_true] using expanded_scope p
  · simp [makeKernel,live,Local]

def RealModel (k : Kernel) : Prop := ∃ a,k.2.Holds (moments a)

theorem kernel_exact {p : Frames} (thin : Thin p.1) : RealModel (makeKernel p) ↔ Joint p := by
  by_cases live : XORSAT.solve p.2 = true
  · have possible := (XORSAT.solve_eq_true_iff _).mp live
    simp only [makeKernel,live,ite_true,RealModel,Joint]
    constructor
    · rintro ⟨a,on⟩
      obtain ⟨z,fit,reads⟩ := restored_has_model possible a
      have same := CNF.eval_congr (fun v hv => reads v (List.mem_dedup.mpr (List.mem_append_left _ hv)))
      exact ⟨z,same.trans ((expanded_exact thin a).mp on),fit⟩
    · rintro ⟨a,ordinary,affine⟩
      have same := CNF.eval_congr (fun v hv => restore_original affine v (List.mem_dedup.mpr (List.mem_append_left _ hv)))
      exact ⟨a,(expanded_exact thin a).mpr (same.trans ordinary)⟩
  · have impossible : ¬ Joint p := fun ⟨a,_,on⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,on⟩)
    have dead : ¬ RealModel (makeKernel p) := by
      simp [RealModel,makeKernel,live,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]
    exact iff_of_false dead impossible

def job (k : Kernel) : ProductClosure.Job :=
  let ps := ProductClosure.pairs k.1
  (k.2,ps,(ps.flatMap fun uv => ProductClosure.laws uv []).dedup)

theorem job_pair_bound (k : Kernel) : (job k).2.1.length ≤ k.1.length ^ 2 := by
  let outbound (u : Nat) := (k.1.filter fun v => decide (u < v)).map fun v => (u,v)
  have cover (todo : Names) : (todo.flatMap outbound).length ≤ todo.length * k.1.length := by
    induction todo with
    | nil => simp
    | cons u rest ih =>
      have top : (outbound u).length ≤ k.1.length := by simp [outbound,List.length_filter_le]
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm] using
        Nat.add_le_add top ih
  exact (cover k.1).trans_eq (pow_two _).symm

theorem closure_coupled_iff (k : Kernel) (locality : Local (ProductAnchors.momentNames k.1) k.2) :
    RealModel k ↔ ∃ z,(ProductClosure.install (job k) (ProductClosure.finish (job k)).1).Holds z ∧ Coupled k.1 z := by
  constructor
  · rintro ⟨a,on⟩
    refine ⟨moments a,ProductClosure.finish_preserves ⟨on,?_⟩,moments_coupled _ _⟩
    intro uv _
    simp [ProductClosure.genuine,ProductClosure.read,moments_single,moments_product,Bool.mul_eq_and]
  · rintro ⟨z,on,coupled⟩
    have reads (v : Nat) (hv : v ∈ ProductAnchors.momentNames k.1) : z v = moments (readback z) v := by
      rcases List.mem_append.mp hv with singleUsed | productUsed
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp singleUsed
        rw [moments_single]
        rfl
      · obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp productUsed
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        rw [moments_product]
        exact coupled u hu j hj
    exact ⟨readback z,(holds_agree locality reads).mp (ProductClosure.install_base on)⟩

def tryKernel (p : Frames) : Option Bool :=
  if p.1.all binaryCheck then ProductClosure.decideAt (job (makeKernel p)) else none

theorem try_kernel_exact {p : Frames} {b : Bool} (hit : tryKernel p = some b) : b = true ↔ Joint p := by
  by_cases thin : p.1.all binaryCheck = true
  · have short : Thin p.1 := fun c hc => of_decide_eq_true (List.all_eq_true.mp thin c hc)
    let k := makeKernel p
    let F := ProductClosure.install (job k) (ProductClosure.finish (job k)).1
    have exactModels := (kernel_exact short).symm.trans (closure_coupled_iff k (kernel_scope p))
    have answer : (if XORSAT.solve F then if ProductClosure.tight F (job k).2.1 then some true else none
      else some false) = some b := by simpa only [tryKernel,thin,ite_true,ProductClosure.decideAt] using hit
    by_cases live : XORSAT.solve F = true
    · by_cases tight : ProductClosure.tight F (job k).2.1 = true
      · have value : true = b := by simpa only [live,tight,ite_true,Option.some.injEq] using answer
        subst b
        obtain ⟨a,on⟩ := (XORSAT.solve_eq_true_iff F).mp live
        have coupled := ProductClosure.all_products ((ProductClosure.tight_exact ..).mp tight a on)
        exact ⟨fun _ => exactModels.mpr ⟨a,on,coupled⟩,fun _ => rfl⟩
      · simp [live,tight] at answer
    · have value : false = b := by simpa [live] using answer
      subst b
      simp only [Bool.false_eq_true,false_iff]
      intro on
      obtain ⟨a,ha,_⟩ := exactModels.mp on
      exact live ((XORSAT.solve_eq_true_iff F).mpr ⟨a,ha⟩)
  · simp [tryKernel,thin] at hit

def solve (p : Frames) : Option Bool := (tryKernel p).orElse fun _ => AliasQuotient.solve p

theorem solve_exact {p : Frames} {b : Bool} (hit : solve p = some b) : b = true ↔ Joint p := by
  cases first : tryKernel p with
  | none => exact AliasQuotient.solve_exact (by simpa [solve,first] using hit)
  | some v =>
    have eq : v = b := by simpa [solve,first] using hit
    subst b
    exact try_kernel_exact first

theorem solve_extends {p : Frames} {b : Bool} (prior : AliasQuotient.solve p = some b) : solve p = some b := by
  cases first : tryKernel p with
  | none => simp [solve,first,prior]
  | some v =>
    have same := (try_kernel_exact first).trans (AliasQuotient.solve_exact prior).symm
    have eq : v = b := by cases v <;> cases b <;> simp_all
    simp [solve,first,eq]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Coordinates
