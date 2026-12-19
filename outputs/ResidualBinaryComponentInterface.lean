import ResidualTwoNameComponentQuotientNative

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryComponentInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open GuardComponents (Block Query accepts splitRows splitComponents)
open TwoNameComponentQuotient (Names Plan blocks work localPass local_pass_exact local_work_le blocks_exact)
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak
  (least least_spec least_total)

set_option maxHeartbeats 2800000
set_option maxRecDepth 19000

def inside (b : Block) : Names := (b.flatMap (fun r => r.1.map Prod.fst)).dedup

def forbid (names pins : Names) : Clause Nat := names.map (fun v => (v,!(pins.contains v)))

theorem forbid_exact (names pins : Names) (a : Nat → Bool) :
    (forbid names pins).eval a = false ↔ ∀ v ∈ names, a v = pins.contains v := by
  have truth : (forbid names pins).eval a = true ↔ ∃ v ∈ names, a v ≠ pins.contains v := by
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,hl,h⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      refine ⟨v,hv,?_⟩
      change a v = !(pins.contains v) at h
      cases val : pins.contains v <;> simp_all
    · rintro ⟨v,hv,h⟩
      refine ⟨(v,!(pins.contains v)),List.mem_map_of_mem hv,?_⟩
      change a v = !(pins.contains v)
      cases val : pins.contains v <;> simp_all
  constructor
  · intro no v hv
    by_contra rejected
    have yes := truth.mpr ⟨v,hv,rejected⟩
    rw [no] at yes
    contradiction
  · intro all
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨v,hv,off⟩ := truth.mp yes
    exact off (all v hv)

theorem accepts_inside_congr {b : Block} {x y a : Nat → Bool}
    (agree : ∀ v ∈ inside b, x v = y v) : accepts b x a ↔ accepts b y a := by
  have eq (r : GuardComponents.Row) (used : r ∈ b) : r.1.eval x = r.1.eval y := by
    apply Clause.eval_congr
    intro l hl
    exact agree l.1 (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,used,List.mem_map_of_mem hl⟩))
  exact ⟨fun h r hr => (eq r hr) ▸ h r hr,fun h r hr => (eq r hr).symm ▸ h r hr⟩

def projection (cap : Nat) (b : Block) : CNF Nat :=
  let ns := inside b
  ((interior 4 ns).filter (fun pins => !(localPass cap pins b))).map (forbid ns)

theorem projection_rows (cap : Nat) (b : Block) : (projection cap b).length ≤ 4 := by
  unfold projection
  rw [List.length_map]
  apply (List.length_filter_le ..).trans
  rw [interior_count,interiorWidth]
  split <;> simp_all

theorem projection_binary {cap : Nat} {b : Block} (short : (inside b).length ≤ 2) :
    ∀ r ∈ projection cap b,r.length ≤ 2 := by
  intro r hr
  obtain ⟨pins,_,rfl⟩ := List.mem_map.mp hr
  simpa [forbid] using short

theorem projection_exact {cap : Nat} {b : Block} (short : (inside b).length ≤ 2)
    (enough : 2^(TwoNameComponentQuotient.exterior b).length ≤ cap) (x : Nat → Bool) :
    (projection cap b).eval x = true ↔ ∃ a, accepts b x a := by
  constructor
  · intro model
    let pins := (inside b).filter x
    have present : pins ∈ interior 4 (inside b) :=
      interior_exact (Nat.pow_le_pow_right (by decide) short) x
    have agrees : ∀ v ∈ inside b,x v = pins.contains v := by
      intro v hv
      cases eq : x v <;> simp [pins,List.mem_filter,hv,eq]
    have admitted : localPass cap pins b = true := by
      by_contra blocked
      have included : forbid (inside b) pins ∈ projection cap b :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨present,by simp [blocked]⟩)
      have yes := (CNF.eval_eq_true_iff ..).mp model _ included
      rw [(forbid_exact ..).mpr agrees] at yes
      contradiction
    obtain ⟨a,ready⟩ := (local_pass_exact enough pins).mp admitted
    exact ⟨a,(accepts_inside_congr agrees).mpr ready⟩
  · rintro ⟨a,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row used
    obtain ⟨pins,seen,rfl⟩ := List.mem_map.mp used
    apply Bool.eq_true_of_not_eq_false
    intro rejected
    have agrees := (forbid_exact ..).mp rejected
    have admitted := (local_pass_exact enough pins).mpr ⟨a,(accepts_inside_congr agrees).mp model⟩
    have excluded := (List.mem_filter.mp seen).2
    simp [admitted] at excluded

def compatible (bs : List Block) : Bool := bs.all (fun b => decide ((inside b).length ≤ 2))
def compiled (cap : Nat) (bs : List Block) : CNF Nat := bs.flatMap (projection cap)

theorem compiled_binary {cap : Nat} {bs : List Block} (ready : compatible bs = true) :
    ∀ c ∈ compiled cap bs,c.length ≤ 2 := by
  intro c hc
  obtain ⟨b,used,seen⟩ := List.mem_flatMap.mp hc
  have h := of_decide_eq_true (List.all_eq_true.mp ready b used)
  exact projection_binary h c seen

theorem compiled_count (cap : Nat) (bs : List Block) :
    (compiled cap bs).length ≤ 4*bs.length := by
  induction bs with
  | nil => simp [compiled]
  | cons b rest ih =>
    simpa [compiled,List.length_flatMap,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm] using
      Nat.add_le_add (projection_rows cap b) ih

theorem compiled_exact {cap : Nat} {q : Query} (ready : compatible (blocks q) = true)
    (enough : work (blocks q) ≤ cap) (x : Nat → Bool) :
    (compiled cap (blocks q)).eval x = true ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  rw [← blocks_exact q x]
  have local_exact (b : Block) (hb : b ∈ blocks q) :=
    projection_exact (of_decide_eq_true (List.all_eq_true.mp ready b hb)) ((local_work_le hb).trans enough) x
  constructor
  · intro solution b used
    apply (local_exact b used).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp solution c (List.mem_flatMap.mpr ⟨b,used,hc⟩)
  · intro witnesses
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨b,hb,hc⟩ := List.mem_flatMap.mp used
    exact (CNF.eval_eq_true_iff ..).mp ((local_exact b hb).mpr (witnesses b hb)) c hc

theorem compiled_sat {cap : Nat} {q : Query} (ready : compatible (blocks q) = true)
    (enough : work (blocks q) ≤ cap) :
    (compiled cap (blocks q)).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨x,ok⟩
    obtain ⟨a,yes⟩ := (compiled_exact ready enough x).mp ok
    exact ⟨_,yes⟩
  · rintro ⟨x,yes⟩
    have same : blend q.2 x x = x := by funext v; simp [blend]
    exact ⟨x,(compiled_exact ready enough x).mpr ⟨x,by rwa [same]⟩⟩

theorem local_tables_budget {cap : Nat} {bs : List Block} (ready : compatible bs = true)
    (enough : work bs ≤ cap) :
    (bs.map (fun b => (interior 4 (inside b)).length *
      (interior cap (TwoNameComponentQuotient.exterior b)).length)).sum ≤ 4*cap := by
  have each (b : Block) (used : b ∈ bs) :
      (interior 4 (inside b)).length * (interior cap (TwoNameComponentQuotient.exterior b)).length ≤
        4*2^(TwoNameComponentQuotient.exterior b).length := by
    have pin := Nat.pow_le_pow_right (by decide : 0<2) (of_decide_eq_true (List.all_eq_true.mp ready b used))
    have ext := (local_work_le used).trans enough
    simp only [interior_count,interiorWidth,ite_eq_left pin,ite_eq_left ext]
    exact Nat.mul_le_mul_right _ pin
  calc
    _ ≤ (bs.map (fun b => 4*2^(TwoNameComponentQuotient.exterior b).length)).sum :=
      List.sum_le_sum each
    _ = 4*work bs := by
      unfold work
      clear ready enough each
      induction bs with
      | nil => rfl
      | cons b rest ih => simp [ih,Nat.mul_add]
    _ ≤ 4*cap := Nat.mul_le_mul_left _ enough

private theorem scope_of (q : Query) {b : Block} (used : b ∈ blocks q) : inside b ⊆ q.2 := by
  intro v found
  obtain ⟨source,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  obtain ⟨r,hr,inClause⟩ := List.mem_flatMap.mp (List.mem_dedup.mp found)
  obtain ⟨original,here,rfl⟩ := List.mem_map.mp hr
  have fromRows := (GuardComponents.components_cover _).mem_iff.mp
    (List.mem_flatten.mpr ⟨source,hs,here⟩)
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp fromRows
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inClause
  exact List.contains_iff_mem.mp (List.mem_filter.mp hl).2

theorem compatible_two_cut (q : Query) (short : q.2.length ≤ 2) : compatible (blocks q) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  exact decide_eq_true ((List.nodup_dedup _).length_le_of_subset (scope_of q hb) |>.trans short)

def incidence (f : CNF Nat) (v : Nat) : Nat := f.countP (fun r => (r.map Prod.fst).contains v)

def occurrences (f : CNF Nat) : List (Nat × Nat) :=
  f.distinctVars.map (fun v => (v,incidence f v))

def atLevel (counts : List (Nat × Nat)) (level : Nat) : Names :=
  (counts.filter fun p => decide (level ≤ p.2)).map Prod.fst

def highNames (f : CNF Nat) (level : Nat) : Names := atLevel (occurrences f) level

theorem high_names_exact {f : CNF Nat} {level v : Nat} :
    v ∈ highNames f level ↔ v ∈ f.distinctVars ∧ level ≤ incidence f v := by
  simp [highNames,atLevel,occurrences,List.mem_map,List.mem_filter]

def candidates (f : CNF Nat) : List Names :=
  TwoNameComponentQuotient.candidates f ++ ((List.range (f.length+1)).map (highNames f))

theorem high_names_mem (f : CNF Nat) {level : Nat} (within : level ≤ f.length) :
    highNames f level ∈ candidates f :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))

theorem candidate_count (f : CNF Nat) :
    (candidates f).length = 1+f.distinctVars.length+f.distinctVars.length^2 + (f.length+1) := by
  simp [candidates,TwoNameComponentQuotient.candidate_count]

def admit (cap : Nat) (q : Query) : Option Plan :=
  let bs := blocks q
  if compatible bs = true ∧ work bs ≤ cap then some (q.2,bs) else none

def offers (cap : Nat) (f : CNF Nat) : List Plan :=
  (candidates f).flatMap (fun cut => (admit cap (f,cut)).toList)

def locate (cap : Nat) (f : CNF Nat) : Option Plan :=
  least TwoNameComponentQuotient.price (offers cap f)

def replay (cap : Nat) (p : Plan) : Bool := TwoSAT.solve (compiled cap p.2)
def solveWith (cap : Nat) (f : CNF Nat) : Option Bool := (locate cap f).map (replay cap)
def solve (f : CNF Nat) : Option Bool := solveWith (TwoNameComponentQuotient.budget f) f

theorem admit_exact {cap : Nat} {q : Query} {p : Plan} (hit : admit cap q = some p) :
    p = (q.2,blocks q) ∧ compatible (blocks q) = true ∧ work (blocks q) ≤ cap := by
  change (if compatible (blocks q) = true ∧ work (blocks q) ≤ cap then
    some (q.2,blocks q) else none) = some p at hit
  split at hit
  · rename_i fit
    exact ⟨(Option.some.inj hit).symm,fit⟩
  · contradiction

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {answer : Bool} (hit : solveWith cap f = some answer) :
    answer = true ↔ f.Satisfiable := by
  obtain ⟨p,chosen,bit⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨cut,seen,offered⟩ := List.mem_flatMap.mp (least_spec chosen).1
  obtain ⟨rfl,ready,fit⟩ := admit_exact (Option.mem_toList.mp offered)
  have exact_ : replay cap (cut,blocks (f,cut)) = true ↔ (compiled cap (blocks (f,cut))).Satisfiable := by
    rw [replay,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (compiled_binary ready)]
  exact bit ▸ (exact_.trans (compiled_sat ready fit))

theorem solve_with_admits {cap : Nat} {f : CNF Nat} {cut : Names} (fromInput : cut ∈ candidates f)
    (ready : compatible (blocks (f,cut)) = true) (fit : work (blocks (f,cut)) ≤ cap) :
    (solveWith cap f).isSome = true := by
  have offered : (cut,blocks (f,cut)) ∈ offers cap f :=
    List.mem_flatMap.mpr ⟨cut,fromInput,by simp [admit,ready,fit]⟩
  unfold solveWith locate
  rw [Option.isSome_map]
  exact least_total (fun eq => List.not_mem_nil (eq ▸ offered))

theorem extends_two_name {cap : Nat} {f : CNF Nat} (prior : (TwoNameComponentQuotient.solveWith cap f).isSome = true) :
    (solveWith cap f).isSome = true := by
  cases chosen : TwoNameComponentQuotient.locate cap f with
  | none => simp [TwoNameComponentQuotient.solveWith,chosen] at prior
  | some p =>
    obtain ⟨cut,fromInput,_,small,fit⟩ := TwoNameComponentQuotient.locate_spec chosen
    exact solve_with_admits (List.mem_append_left _ fromInput)
      (compatible_two_cut (f,cut) small) fit

theorem extends_two_name_value {cap : Nat} {f : CNF Nat} {b : Bool}
    (prior : TwoNameComponentQuotient.solveWith cap f = some b) : solveWith cap f = some b := by
  have ready := extends_two_name (show (TwoNameComponentQuotient.solveWith cap f).isSome = true by simp [prior])
  cases current : solveWith cap f with
  | none => simp [current] at ready
  | some c =>
    have eq := (solve_with_exact current).trans (TwoNameComponentQuotient.solve_with_exact prior).symm
    simpa using eq

end CanonicalResidual.PinSummary.ExteriorScope.BinaryComponentInterface
