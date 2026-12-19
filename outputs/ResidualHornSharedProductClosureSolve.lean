import ResidualHornSharedProductClosure

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open SharedJoinHardness (Frames Joint)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18500

def Real (q : Job) (a : Assignment) : Prop :=
  q.1.Holds a ∧ ∀ p ∈ q.2.1,genuine (read p a) = true

theorem install_base {q : Job} {pending : Equations} {a : Assignment} (h : (install q pending).Holds a) :
    q.1.Holds a := (AffineRelativeBasis.holds_append ..).mp h |>.1

private theorem install_start (q : Job) : install q q.2.2 = q.1 := by
  have empty : q.2.2.filter (fun e => !q.2.2.contains e) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [he]
  simp only [install,empty,List.append_nil]

theorem learn_sound {q : Job} {F : Equations} {a : Assignment}
    (model : F.Holds a) (valid : ∀ p ∈ q.2.1,genuine (read p a) = true) :
    (learn F q.2.1).Holds a := by
  intro e he
  obtain ⟨p,hp,law⟩ := List.mem_flatMap.mp he
  exact laws_sound model (valid p hp) e law

theorem pass_preserves {q : Job} {pending : Equations} {a : Assignment}
    (root : q.1.Holds a) (prior : (install q pending).Holds a)
    (lawsHold : (learn (install q pending) q.2.1).Holds a) : (install q (pass q pending)).Holds a := by
  apply (AffineRelativeBasis.holds_append ..).mpr
  refine ⟨root,?_⟩
  intro e he
  have inPool := (List.mem_filter.mp he).1
  have absent : e ∉ pass q pending := by simpa using (List.mem_filter.mp he).2
  by_cases earlier : e ∈ pending
  · apply lawsHold e
    by_contra no
    exact absent (List.mem_filter.mpr ⟨earlier,by simp [no]⟩)
  · exact ((AffineRelativeBasis.holds_append ..).mp prior).2 e (List.mem_filter.mpr ⟨inPool,by simp [earlier]⟩)

theorem tick_preserves {q : Job} {a : Assignment} (valid : Real q a) {s : Status}
    (prior : (install q s.1).Holds a) : (install q (tick q s).1).Holds a := by
  by_cases go : s.2 = true
  · simpa [tick,go] using pass_preserves valid.1 prior (learn_sound prior valid.2)
  · simpa [tick,go] using prior

theorem finish_preserves {q : Job} {a : Assignment} (valid : Real q a) : (install q (finish q).1).Holds a := by
  have start : (install q q.2.2).Holds a := by simpa only [install_start] using valid.1
  have each (n : Nat) : (install q (((tick q)^[n] (q.2.2,true)).1)).Holds a := by
    induction n with
    | zero => exact start
    | succ n ih => rw [Function.iterate_succ_apply']; exact tick_preserves valid ih
  exact each _

def Stable (q : Job) (F : Equations) : Prop :=
  ∀ a,F.Holds a → q.1.Holds a ∧ (learn F q.2.1).Holds a

theorem allowed_monotone {F G : Equations} {p : Pair} (implies : ∀ a,G.Holds a → F.Holds a) :
    allowed G p ⊆ allowed F p := by
  intro w hw
  obtain ⟨ok,a,ha,readout⟩ := allowed_exact.mp hw
  exact allowed_exact.mpr ⟨ok,a,implies a ha,readout⟩

theorem learn_monotone {F G : Equations} (ps : List Pair) (implies : ∀ a,G.Holds a → F.Holds a) :
    learn F ps ⊆ learn G ps := by
  intro e he
  obtain ⟨p,hp,law⟩ := List.mem_flatMap.mp he
  exact List.mem_flatMap.mpr ⟨p,hp,laws_monotone p (allowed_monotone implies) law⟩

theorem finish_stable (p : Frames) : Stable (prepare p) (close p) := by
  let q := prepare p
  let rem := (finish q).1
  intro a h
  change (install q rem).Holds a at h
  refine ⟨install_base h,?_⟩
  intro e he
  have inPool : e ∈ q.2.2 := by
    obtain ⟨uv,huv,law⟩ := List.mem_flatMap.mp he
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨uv,huv,laws_monotone uv (List.nil_subset _) law⟩)
  have nr : e ∉ rem := by
    intro same
    have was := finish_fixed q
    change pass q rem = rem at was
    rw [← was] at same
    have absent : e ∉ learn (install q rem) q.2.1 := by simpa using (List.mem_filter.mp same).2
    exact absent he
  exact h e (List.mem_append_right _ (List.mem_filter.mpr ⟨inPool,by simp [nr]⟩))

theorem close_greatest (p : Frames) {F : Equations} (stable : Stable (prepare p) F)
    (a : Assignment) (ha : F.Holds a) : (close p).Holds a := by
  let q := prepare p
  have root (w : Assignment) (hw : F.Holds w) : (install q q.2.2).Holds w := by
    simpa only [install_start] using (stable w hw).1
  have stage (n : Nat) (w : Assignment) (hw : F.Holds w) :
      (install q (((tick q)^[n] (q.2.2,true)).1)).Holds w := by
    induction n generalizing w with
    | zero => exact root w hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let s : Status := (tick q)^[n] (q.2.2,true)
      change (install q (tick q s).1).Holds w
      by_cases go : s.2 = true
      · have learnNow : (learn (install q s.1) q.2.1).Holds w := fun e he =>
          (stable w hw).2 e (learn_monotone q.2.1 ih he)
        rw [tick,ite_eq_left go]
        exact pass_preserves (stable w hw).1 (ih w hw) learnNow
      · simpa [tick,go] using ih w hw
  exact stage _ a ha

theorem close_local_law (p : Frames) {uv : Pair} (pair : uv ∈ (prepare p).2.1) (m : Word) (b : Bool)
    (valid : ∀ w ∈ allowed (close p) uv,value m w = b) (a : Assignment) (ha : (close p).Holds a) :
    value m (read uv a) = b := by
  apply (row_exact ..).mp
  exact (finish_stable p a ha).2 _ (List.mem_flatMap.mpr ⟨uv,pair,law_mem.mpr ⟨m,b,rfl,valid⟩⟩)

theorem product_comm (u v : Nat) : product u v = product v u := by
  by_cases h : u = v
  · rw [h]
  · have nh : v ≠ u := Ne.symm h
    by_cases order : u ≤ v
    · have other : ¬ v ≤ u := by omega
      simp [product,h,nh,order,other]
    · have other : v ≤ u := by omega
      simp [product,h,nh,order,other]

theorem all_products {ns : Names} {a : Assignment} (valid : ∀ p ∈ pairs ns,genuine (read p a) = true) :
    Coupled ns a := by
  intro u hu v hv
  by_cases eq : u = v
  · subst v
    simp only [product,ite_true]
    cases a (single u) <;> rfl
  · by_cases order : u < v
    · have yes := valid (u,v) (mem_pairs.mpr ⟨hu,hv,order⟩)
      simpa [genuine,read,Bool.mul_eq_and] using yes
    · have other : v < u := by omega
      have yes := valid (v,u) (mem_pairs.mpr ⟨hv,hu,other⟩)
      rw [product_comm,Bool.mul_eq_and,Bool.and_comm]
      simpa [genuine,read] using yes

theorem close_coupled_iff {p : Frames} (thin : Thin p.1) :
    Joint p ↔ ∃ a,(close p).Holds a ∧ Coupled (coordinateNames p) a := by
  constructor
  · rintro ⟨a,ha,hb⟩
    have valid : Real (prepare p) (moments a) := by
      refine ⟨lift_sound thin ha hb,?_⟩
      intro uv _
      simp [genuine,read,moments_single,moments_product,Bool.mul_eq_and]
    exact ⟨moments a,finish_preserves valid,moments_coupled _ _⟩
  · rintro ⟨a,ha,hb⟩
    exact ⟨readback a,lift_coupled_model thin (install_base ha) hb⟩

def tight (F : Equations) (ps : List Pair) : Bool :=
  ps.all fun p => !(illegalWords.any (possible F p))

theorem tight_exact (F : Equations) (ps : List Pair) : tight F ps = true ↔
    ∀ a,F.Holds a → ∀ p ∈ ps,genuine (read p a) = true := by
  constructor
  · intro quiet a ha p hp
    by_contra fail
    have invalid : read p a ∈ illegalWords := List.mem_filter.mpr ⟨mem_masks _,by simp [fail]⟩
    have feasible : possible F p (read p a) = true := (possible_exact ..).mpr ⟨a,ha,rfl⟩
    have conflict : illegalWords.any (possible F p) = true := List.any_eq_true.mpr ⟨read p a,invalid,feasible⟩
    have silence := List.all_eq_true.mp quiet p hp
    simp [conflict] at silence
  · intro h
    apply List.all_eq_true.mpr
    intro uv huv
    apply Bool.eq_true_of_not_eq_false
    intro bad
    have someBad : illegalWords.any (possible F uv) = true :=
      Bool.eq_true_of_not_eq_false (fun no => by simp [no] at bad)
    obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp someBad
    obtain ⟨a,ha,agree⟩ := (possible_exact F uv w).mp yes
    have good := h a ha uv huv
    rw [agree] at good
    have conflict := (List.mem_filter.mp hw).2
    simp [good] at conflict

def decideAt (q : Job) : Option Bool :=
  let F := install q (finish q).1
  if XORSAT.solve F then
    if tight F q.2.1 then some true else none
  else some false

def solve (p : Frames) : Option Bool :=
  if p.1.all binaryCheck then decideAt (prepare p) else none

theorem solve_exact {p : Frames} {b : Bool} (got : solve p = some b) : b = true ↔ Joint p := by
  by_cases allowed : p.1.all binaryCheck = true
  · have thin : Thin p.1 := fun r hr => of_decide_eq_true (List.all_eq_true.mp allowed r hr)
    have run : decideAt (prepare p) = some b := by simpa [solve,allowed] using got
    change (if XORSAT.solve (close p) then
      if tight (close p) (prepare p).2.1 then some true else none else some false) = some b at run
    by_cases live : XORSAT.solve (close p) = true
    · by_cases real : tight (close p) (prepare p).2.1 = true
      · have value : b = true := by simpa [live,real,eq_comm] using run
        obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp live
        have couples : Coupled (coordinateNames p) a := all_products ((tight_exact ..).mp real a ha)
        exact ⟨fun _ => (close_coupled_iff thin).mpr ⟨a,ha,couples⟩,fun _ => value⟩
      · simp [live,real] at run
    · have value : b = false := by simpa [live,eq_comm] using run
      subst b
      simp only [Bool.false_eq_true,false_iff]
      intro model
      obtain ⟨a,ha,_⟩ := (close_coupled_iff thin).mp model
      exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)
  · simp [solve,allowed] at got

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductClosure
