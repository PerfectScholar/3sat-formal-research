import ResidualBinaryComponentInterfaceNative
import ResidualBinaryComponentInterfaceObstruction
import ResidualConsequenceClosureNative

namespace CanonicalResidual.PinSummary.ExteriorScope.CheckedBinaryInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open GuardComponents (Block Query accepts)
open TwoNameComponentQuotient (Names blocks exterior localPass local_pass_exact blocks_exact)
open BinaryComponentInterface (inside forbid forbid_exact accepts_inside_congr majority majority_pairwise_extension)
open ConsequenceClosure (shortWords mem_shortWords)

set_option maxHeartbeats 3200000
set_option maxRecDepth 22500

abbrev Patterns := List Names
abbrev Plan := Names × CNF Nat

def agrees (scope p q : Names) : Bool := scope.all (fun v => p.contains v == q.contains v)

theorem agrees_exact (scope p q : Names) :
    agrees scope p q = true ↔ ∀ v ∈ scope,p.contains v = q.contains v := by
  simp [agrees,List.all_eq_true]

def possible (scope p : Names) (valid : Patterns) : Bool := valid.any (agrees scope p)

theorem possible_exact (scope p : Names) (valid : Patterns) :
    possible scope p valid = true ↔ ∃ q ∈ valid, ∀ v ∈ scope,p.contains v = q.contains v := by
  simp [possible,List.any_eq_true,agrees_exact]

private theorem filter_reads {scope : Names} (a : Nat → Bool) {v : Nat} (hv : v ∈ scope) :
    (scope.filter a).contains v = a v := by
  cases h : a v <;> simp [List.mem_filter,hv,h]

def forbidden (scope : Names) (valid : Patterns) : CNF Nat :=
  ((interior 4 scope).filter fun p => !(possible scope p valid)).map (forbid scope)

def envelope (names : Names) (valid : Patterns) : CNF Nat :=
  (shortWords names 2).flatMap fun sub => forbidden sub valid

def PairwiseFits (names : Names) (valid : Patterns) (x : Nat → Bool) : Prop :=
  ∀ s : Names, s ⊆ names → s.length ≤ 2 →
    ∃ r ∈ valid, ∀ v ∈ s,x v = r.contains v

theorem envelope_binary (names : Names) (valid : Patterns) :
    ∀ c ∈ envelope names valid,c.length ≤ 2 := by
  intro c hc
  obtain ⟨s,used,row⟩ := List.mem_flatMap.mp hc
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp row
  simpa [forbid] using (mem_shortWords.mp used).1

theorem envelope_exact (names : Names) (valid : Patterns) (x : Nat → Bool) :
    (envelope names valid).eval x = true ↔ PairwiseFits names valid x := by
  constructor
  · intro checked s sub short
    let p := s.filter x
    have present : p ∈ interior 4 s := interior_exact (Nat.pow_le_pow_right (by decide) short) x
    have pass : possible s p valid = true := by
      by_contra off
      have clause : forbid s p ∈ envelope names valid := List.mem_flatMap.mpr
        ⟨s,mem_shortWords.mpr ⟨short,sub⟩,List.mem_map_of_mem (List.mem_filter.mpr
          ⟨present,by simp [off]⟩)⟩
      have yes := (CNF.eval_eq_true_iff ..).mp checked _ clause
      rw [(forbid_exact ..).mpr (fun v hv => (filter_reads x hv).symm)] at yes
      contradiction
    obtain ⟨q,hq,agreesOn⟩ := (possible_exact s p valid).mp pass
    exact ⟨q,hq,fun v hv => (filter_reads x hv).symm.trans (agreesOn v hv)⟩
  · intro fit
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨s,hs,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    obtain ⟨short,sub⟩ := mem_shortWords.mp hs
    obtain ⟨q,hq,agreement⟩ := fit s sub short
    apply Bool.eq_true_of_not_eq_false
    intro missed
    have same := (forbid_exact ..).mp missed
    have yes := (possible_exact s p valid).mpr
      ⟨q,hq,fun v hv => (same v hv).symm.trans (agreement v hv)⟩
    have no := (List.mem_filter.mp hp).2
    simp [yes] at no

theorem envelope_scope (names : Names) (valid : Patterns) :
    (envelope names valid).vars ⊆ names := by
  intro v hv
  obtain ⟨c,hc,k,inClause⟩ := CNF.mem_vars.mp hv
  obtain ⟨s,used,row⟩ := List.mem_flatMap.mp hc
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp row
  obtain ⟨name,hs,eq⟩ := List.mem_map.mp inClause
  have sameName : name = v := congrArg Prod.fst eq
  exact (mem_shortWords.mp used).2 (sameName ▸ hs)

def cost (b : Block) : Nat := 2^((inside b).length+(exterior b).length)
def work (bs : List Block) : Nat := (bs.map cost).sum

private theorem enough_inside {b : Block} {cap : Nat} (fits : cost b ≤ cap) :
    2^(inside b).length ≤ cap := (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right _ _)).trans fits

private theorem enough_outside {b : Block} {cap : Nat} (fits : cost b ≤ cap) :
    2^(exterior b).length ≤ cap := (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left _ _)).trans fits

def validRows (cap : Nat) (b : Block) (full : Patterns) : Patterns :=
  full.filter (fun pins => localPass cap pins b)

def Extends (b : Block) (x : Nat → Bool) : Prop := ∃ a, accepts b x a

def Closed (b : Block) : Prop :=
  ∀ x y z, Extends b x → Extends b y → Extends b z →
    Extends b (majority x y z)

theorem valid_exact {cap : Nat} {b : Block} (fits : cost b ≤ cap) (x : Nat → Bool) :
    (∃ r ∈ validRows cap b (interior cap (inside b)),∀ v ∈ inside b,x v = r.contains v) ↔ Extends b x := by
  constructor
  · rintro ⟨r,hr,agree⟩
    obtain ⟨a,model⟩ := (local_pass_exact (enough_outside fits) r).mp (List.mem_filter.mp hr).2
    exact ⟨a,(accepts_inside_congr agree).mpr model⟩
  · rintro ⟨a,model⟩
    let r := (inside b).filter x
    have agree : ∀ v ∈ inside b,x v = r.contains v := fun v hv => (filter_reads x hv).symm
    have yes := (local_pass_exact (enough_outside fits) r).mpr ⟨a,(accepts_inside_congr agree).mp model⟩
    exact ⟨r,List.mem_filter.mpr ⟨interior_exact (enough_inside fits) x,yes⟩,agree⟩

def validate (names : Names) (full valid : Patterns) (projected : CNF Nat) : Bool :=
  full.all (fun p => projected.eval p.contains == possible names p valid)

def checked (cap : Nat) (b : Block) : Option (CNF Nat) :=
  if cost b ≤ cap then
    let full := interior cap (inside b)
    let good := validRows cap b full
    let result := envelope (inside b) good
    if validate (inside b) full good result then some result else none
  else none

theorem checked_spec {cap : Nat} {b : Block} {e : CNF Nat} (hit : checked cap b = some e) :
    cost b ≤ cap ∧ (∀ c ∈ e,c.length ≤ 2) ∧ ∀ x, e.eval x = true ↔ Extends b x := by
  let full := interior cap (inside b)
  let good := validRows cap b full
  let result := envelope (inside b) good
  change (if cost b ≤ cap then
    if validate (inside b) full good result then some result else none else none) = some e at hit
  split at hit
  · rename_i fits
    split at hit
    · rename_i verified
      obtain rfl := (Option.some.inj hit).symm
      refine ⟨fits,envelope_binary _ _,fun x => ?_⟩
      let p := (inside b).filter x
      have proofOfP := beq_iff_eq.mp (List.all_eq_true.mp verified p (interior_exact (enough_inside fits) x))
      have agreesOn : ∀ v ∈ inside b,p.contains v = x v := fun _ hv => filter_reads x hv
      have changes : result.eval p.contains = result.eval x :=
        CNF.eval_congr (fun v hv => agreesOn v (envelope_scope _ _ hv))
      rw [← changes,proofOfP,possible_exact,← valid_exact fits x]
      exact exists_congr (fun r => and_congr_right (fun _ =>
        forall_congr' (fun v => forall_congr' (fun hv => by rw [agreesOn v hv]))))
    · contradiction
  · contradiction

theorem check_complete {cap : Nat} {b : Block} (fits : cost b ≤ cap)
    (recover : ∀ x, (∀ s : Names, s ⊆ inside b → s.length ≤ 2 →
      ∃ y, Extends b y ∧ ∀ v ∈ s,x v = y v) → Extends b x) :
    (checked cap b).isSome = true := by
  let full := interior cap (inside b)
  let good := validRows cap b full
  have verified : validate (inside b) full good (envelope (inside b) good) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    apply beq_iff_eq.mpr
    apply Bool.eq_iff_iff.mpr
    rw [envelope_exact,possible_exact]
    constructor
    · intro all
      have extension : Extends b p.contains := recover _ (by
        intro s sub short
        obtain ⟨r,hr,matchScope⟩ := all s sub short
        exact ⟨r.contains,(valid_exact fits r.contains).mp ⟨r,hr,fun _ _ => rfl⟩,matchScope⟩)
      exact (valid_exact fits p.contains).mpr extension
    · rintro ⟨r,hr,agree⟩ s sub _
      exact ⟨r,hr,fun v hv => agree v (sub hv)⟩
  change (if cost b ≤ cap then
    if validate (inside b) full good (envelope (inside b) good) = true then
      some (envelope (inside b) good) else none else none).isSome = true
  simp only [ite_eq_left fits,ite_eq_left verified,Option.isSome_some]

theorem checked_closed {cap : Nat} {b : Block} :
    (checked cap b).isSome = true ↔ cost b ≤ cap ∧ Closed b := by
  constructor
  · intro success
    cases report : checked cap b with
    | none => simp [report] at success
    | some e =>
      obtain ⟨cost,binary,exact_⟩ := checked_spec report
      exact ⟨cost,fun x y z hx hy hz => (exact_ _).mp (BinaryComponentInterface.binary_cnf_majority binary
        ((exact_ x).mpr hx) ((exact_ y).mpr hy) ((exact_ z).mpr hz))⟩
  · rintro ⟨fits,closed⟩
    apply check_complete fits
    intro x all
    obtain ⟨y,hy,agreesOn⟩ := majority_pairwise_extension (fun ha hb hc => closed _ _ _ ha hb hc) x (inside b) (by
      intro s sub short
      obtain ⟨y,rel,agree⟩ := all s sub short
      exact ⟨y,rel,fun v hv => (agree v hv).symm⟩)
    obtain ⟨a,model⟩ := hy
    exact ⟨a,(accepts_inside_congr agreesOn).mp model⟩

theorem checked_small {cap : Nat} {b : Block} (fits : cost b ≤ cap) (small : (inside b).length ≤ 2) :
    (checked cap b).isSome = true := by
  apply check_complete fits
  intro x all
  obtain ⟨y,⟨a,model⟩,agree⟩ := all (inside b) (List.Subset.refl _) small
  exact ⟨a,(accepts_inside_congr agree).mpr model⟩

theorem table_budget {cap : Nat} {b : Block} (fits : cost b ≤ cap) :
    (interior cap (inside b)).length * (interior cap (exterior b)).length = cost b := by
  rw [interior_count,interior_count,interiorWidth,interiorWidth,
    ite_eq_left (enough_inside fits),ite_eq_left (enough_outside fits),cost,pow_add]

def combine (rs : List (Option (CNF Nat))) : Option (CNF Nat) :=
  if rs.all Option.isSome then some (rs.flatMap (fun e => e.getD [])).dedup else none

private theorem combine_model {cap : Nat} {bs : List Block} {e : CNF Nat}
    (built : combine (bs.map (checked cap)) = some e) :
    (∀ r ∈ e,r.length ≤ 2) ∧ ∀ x,e.eval x = true ↔ ∀ b ∈ bs, Extends b x := by
  by_cases complete : (bs.map (checked cap)).all Option.isSome = true
  · have eq : ((bs.map (checked cap)).flatMap (fun e => e.getD [])).dedup = e := by
      simpa [combine,complete] using built
    have local_result (b : Block) (used : b ∈ bs) : ∃ r, checked cap b = some r := by
      have some_ := List.all_eq_true.mp complete _ (List.mem_map_of_mem used)
      cases h : checked cap b with
      | none => simp [h] at some_
      | some r => exact ⟨r,rfl⟩
    rw [← eq,List.flatMap_map]
    constructor
    · intro r hr
      obtain ⟨b,used,member⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
      obtain ⟨out,done⟩ := local_result b used
      exact (checked_spec done).2.1 r (by simpa [done] using member)
    · intro x
      constructor
      · intro model b used
        obtain ⟨out,done⟩ := local_result b used
        apply ((checked_spec done).2.2 x).mp
        exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
          (CNF.eval_eq_true_iff ..).mp model c (List.mem_dedup.mpr
            (List.mem_flatMap.mpr ⟨b,used,by simpa [done] using hc⟩))
      · intro models
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r hr
        obtain ⟨b,used,member⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
        obtain ⟨out,done⟩ := local_result b used
        exact (CNF.eval_eq_true_iff ..).mp (((checked_spec done).2.2 x).mpr (models b used)) _
          (by simpa [done] using member)
  · simp [combine,complete] at built

def prepare (cap : Nat) (q : Query) : Option Plan :=
  let bs := blocks q
  if work bs ≤ cap then (combine (bs.map (checked cap))).map (q.2,·) else none

theorem prepare_exact {cap : Nat} {q : Query} {p : Plan} (hit : prepare cap q = some p) :
    work (blocks q) ≤ cap ∧ (∀ c ∈ p.2,c.length ≤ 2) ∧ (p.2.Satisfiable ↔ q.1.Satisfiable) := by
  change (if work (blocks q) ≤ cap
    then (combine ((blocks q).map (checked cap))).map (q.2,·) else none) = some p at hit
  split at hit
  · rename_i enough
    obtain ⟨e,built,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨width,exact_⟩ := combine_model built
    refine ⟨enough,width,?_⟩
    constructor
    · rintro ⟨x,yes⟩
      obtain ⟨a,accepted⟩ := (blocks_exact q x).mp ((exact_ x).mp yes)
      exact ⟨_,accepted⟩
    · rintro ⟨x,yes⟩
      have same : blend q.2 x x = x := by funext v; simp [blend]
      exact ⟨x,(exact_ x).mpr ((blocks_exact q x).mpr ⟨x,by rwa [same]⟩)⟩
  · contradiction

private theorem work_covers {b : Block} {bs : List Block} (used : b ∈ bs) : cost b ≤ work bs :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem used)

theorem prepare_ready {cap : Nat} {q : Query} (fits : work (blocks q) ≤ cap)
    (closed : ∀ b ∈ blocks q, Closed b) : (prepare cap q).isSome = true := by
  have all : ((blocks q).map (checked cap)).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro status used
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
    exact checked_closed.mpr ⟨(work_covers hb).trans fits,closed b hb⟩
  simp [prepare,fits,combine,all]

def locate (cap : Nat) (f : CNF Nat) : Option Plan :=
  (BinaryComponentInterface.candidates f).findSome? fun s => prepare cap (f,s)

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate cap f).map fun p => TwoSAT.solve p.2

def budget (f : CNF Nat) : Nat := 4*TwoNameComponentQuotient.budget f
def solve (f : CNF Nat) : Option Bool := solveWith (budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {answer : Bool} (hit : solveWith cap f = some answer) :
    answer = true ↔ f.Satisfiable := by
  obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,cut,_,_,ran,_⟩ := List.findSome?_eq_some_iff.mp hp
  obtain ⟨_,width,exact_⟩ := prepare_exact ran
  rw [← eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
  exact exact_

theorem solve_with_admits_prepared {cap : Nat} {f : CNF Nat} {s : Names}
    (candidate : s ∈ BinaryComponentInterface.candidates f)
    (ready : (prepare cap (f,s)).isSome = true) : (solveWith cap f).isSome = true := by
  cases h : locate cap f with
  | none =>
    have blocked := (List.findSome?_eq_none_iff.mp h) s candidate
    simp [blocked] at ready
  | some p => simp [solveWith,h]

theorem solve_with_admits {cap : Nat} {f : CNF Nat} {s : Names}
    (candidate : s ∈ BinaryComponentInterface.candidates f) (fits : work (blocks (f,s)) ≤ cap)
    (closed : ∀ b ∈ blocks (f,s), Closed b) : (solveWith cap f).isSome = true :=
  solve_with_admits_prepared candidate (prepare_ready fits closed)

theorem extends_binary_interface {cap : Nat} {f : CNF Nat} {answer : Bool}
    (hit : BinaryComponentInterface.solveWith cap f = some answer) :
    solveWith (4*cap) f = some answer := by
  obtain ⟨p,hp,_⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨cut,used,found⟩ := List.mem_flatMap.mp
    (CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.least_spec hp).1
  have oldHit := Option.mem_toList.mp found
  obtain ⟨rfl,compatible,enough⟩ := BinaryComponentInterface.admit_exact oldHit
  have each (b : Block) (hb : b ∈ blocks (f,cut)) : (inside b).length ≤ 2 :=
    of_decide_eq_true (List.all_eq_true.mp compatible b hb)
  have bound (b : Block) (hb : b ∈ blocks (f,cut)) : cost b ≤ 4*2^(exterior b).length := by
    rw [cost,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (each b hb))
  have enough' : work (blocks (f,cut)) ≤ 4*cap := by
    calc
      _ ≤ ((blocks (f,cut)).map (fun b => 4*2^(exterior b).length)).sum := List.sum_le_sum bound
      _ = 4*TwoNameComponentQuotient.work (blocks (f,cut)) := by
        have pull (xs : List Block) : (xs.map (fun b => 4*2^(exterior b).length)).sum =
            4*TwoNameComponentQuotient.work xs := by
          induction xs with
          | nil => rfl
          | cons b xs ih => simpa only [List.map_cons,List.sum_cons,TwoNameComponentQuotient.work,Nat.mul_add]
              using congrArg (fun m => 4*2^(exterior b).length + m) ih
        exact pull _
      _ ≤ _ := Nat.mul_le_mul_left _ enough
  have ready := solve_with_admits used enough' (fun b hb =>
    (checked_closed.mp (checked_small ((work_covers hb).trans enough') (each b hb))).2)
  cases result : solveWith (4*cap) f with
  | none => simp [result] at ready
  | some c =>
    have same := (solve_with_exact result).trans (BinaryComponentInterface.solve_with_exact hit).symm
    exact congrArg some (Bool.eq_iff_iff.mpr same)

end CanonicalResidual.PinSummary.ExteriorScope.CheckedBinaryInterface
