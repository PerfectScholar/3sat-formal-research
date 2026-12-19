import ResidualPhaseChoiceHellyProductGlobalExterior

/-! A multipartite class with at most two distinct obstruction profiles
needs only one Boolean variable. Identical physical offers are represented
once, while choices with different profiles keep their two polarities. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data supports)
open Barrier.Entry (key key_injective)
open WideRelativeCompletion.PairCompatibility

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

abbrev Profile := List Lit
abbrev Class := Choice × List Profile

def blockers (d : Data) (a : Choice) : Profile :=
  (witnesses d).filter fun w => !supports d.1 w a

def profiles (d : Data) (k : Choice) : List Profile :=
  ((block (tagged d) k).map (blockers d)).dedup

def book (d : Data) : List Class :=
  (keys (tagged d)).map fun k => (k,profiles d k)

def binaryProfiles (d : Data) : Bool := (book d).all fun row => decide (row.2.length ≤ 2)

def read (ps : List Profile) (b : Bool) : Profile :=
  ps.getD (if b then 1 else 0) (ps.headD [])

def literals (w : Lit) (r : Class) : Clause Nat :=
  ([false,true].filter fun b => (read r.2 b).contains w).map fun b => (key r.1,b)

def clause (d : Data) (w : Lit) : Clause Nat := (book d).flatMap (literals w)

def signed (d : Data) : CNF Nat := (witnesses d).map (clause d)

theorem mem_blockers {d : Data} {a : Choice} {w : Lit} :
    w ∈ blockers d a ↔ w ∈ d.1.2.1 ∧ supports d.1 w a = false := by
  simp only [blockers,witnesses,List.mem_filter,List.mem_dedup,Bool.not_eq_true']

theorem mem_profiles {d : Data} {k : Choice} {p : Profile} :
    p ∈ profiles d k ↔ ∃ a ∈ d.2.2, classOf d a = k ∧ blockers d a = p := by
  simp only [profiles,List.mem_dedup,List.mem_map,block_spec,and_assoc]

theorem block_has_profile {d : Data} {k : Choice} (live : k ∈ keys (tagged d)) :
    ∃ a ∈ d.2.2, classOf d a = k := by
  obtain ⟨⟨i,a⟩,where_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp live)
  have item := tagged_spec.mp where_
  exact ⟨a,item.1,item.2.symm⟩

private theorem class_mem {d : Data} {a : Choice} (live : a ∈ d.2.2) :
    classOf d a ∈ keys (tagged d) :=
  List.mem_dedup.mpr (List.mem_map_of_mem (tagged_spec.mpr ⟨live,rfl⟩))

theorem read_live {d : Data} {k : Choice} (live : k ∈ keys (tagged d)) (b : Bool) :
    ∃ a ∈ d.2.2, classOf d a = k ∧ blockers d a = read (profiles d k) b := by
  have present : profiles d k ≠ [] := by
    obtain ⟨a,ha,side⟩ := block_has_profile live
    have member := mem_profiles.mpr ⟨a,ha,side,rfl⟩
    intro empty
    simp [empty] at member
  apply mem_profiles.mp
  generalize eq : profiles d k = ps
  cases ps with
  | nil => exact (present eq).elim
  | cons x xs =>
    cases xs with
    | nil => cases b <;> simp [read]
    | cons y ys => cases b <;> simp [read]

theorem potential_width {d : Data} (checked : binaryProfiles d = true)
    {k : Choice} (live : k ∈ keys (tagged d)) : (profiles d k).length ≤ 2 :=
  of_decide_eq_true (List.all_eq_true.mp checked _
    (List.mem_map_of_mem (f := fun k => (k,profiles d k)) live))

theorem read_of_profile {ps : List Profile} (width : ps.length ≤ 2) {p : Profile} (used : p ∈ ps) :
    read ps (decide (p ≠ ps.headD [])) = p := by
  rcases ps with _ | ⟨x,_ | ⟨y,ys⟩⟩
  · contradiction
  · have same := List.mem_singleton.mp used
    subst p
    simp [read]
  · have empty : ys = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at width
      omega
    subst ys
    rcases List.mem_pair.mp used with rfl | rfl
    · simp [read]
    · by_cases h : p = x <;> simp [read,h]

theorem mem_clause {d : Data} {w : Lit} {l : Literal Nat} :
    l ∈ clause d w ↔ ∃ k ∈ keys (tagged d), key k = l.1 ∧ w ∈ read (profiles d k) l.2 := by
  constructor
  · intro present
    obtain ⟨r,hr,row⟩ := List.mem_flatMap.mp present
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp row
    exact ⟨k,hk,rfl,List.contains_iff_mem.mp (List.mem_filter.mp hb).2⟩
  · rintro ⟨k,hk,name,inside⟩
    rcases l with ⟨v,b⟩
    change key k = v at name
    subst v
    apply List.mem_flatMap.mpr
    refine ⟨_,List.mem_map_of_mem (f := fun k => (k,profiles d k)) hk,?_⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨by cases b <;> simp,
      List.contains_iff_mem.mpr inside⟩)

private theorem clause_exact (d : Data) (w : Lit) (u : Nat → Bool) :
    (clause d w).eval u = true ↔ ∃ k ∈ keys (tagged d), w ∈ read (profiles d k) (u (key k)) := by
  constructor
  · intro yes
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨r,used,here⟩ := List.mem_flatMap.mp hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp used
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp here
    have sign : u (key k) = b := hit
    exact ⟨k,hk,by rw [sign]; exact List.contains_iff_mem.mp (List.mem_filter.mp hb).2⟩
  · rintro ⟨k,hk,on⟩
    let b := u (key k)
    apply (Clause.eval_eq_true_iff ..).mpr
    refine ⟨(key k,b),List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem (f := fun k => (k,profiles d k)) hk,?_⟩,rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨by cases b <;> simp,
      List.contains_iff_mem.mpr on⟩)

theorem signed_model (d : Data) (u : Nat → Bool) :
    (signed d).eval u = true ↔ ∀ w ∈ d.1.2.1,
      ∃ k ∈ keys (tagged d), w ∈ read (profiles d k) (u (key k)) := by
  simp only [signed,witnesses,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_dedup,clause_exact]

private theorem choose_compatible {d : Data} (shapeHere : shape d (tagged d) = true) (u : Nat → Bool) :
    ∃ q : List Choice,
      (∀ a ∈ q,a ∈ d.2.2) ∧ (∀ a ∈ q, ∀ b ∈ q, coherent d.2.1 a b = true) ∧
      ∀ k ∈ keys (tagged d), ∃ a ∈ q, blockers d a = read (profiles d k) (u (key k)) := by
  classical
  let ks := keys (tagged d)
  let take (k : Choice) : Choice :=
    if h : k ∈ ks then Classical.choose (read_live h (u (key k))) else k
  have witness (k : Choice) (hk : k ∈ ks) :
      take k ∈ d.2.2 ∧ classOf d (take k) = k ∧ blockers d (take k) = read (profiles d k) (u (key k)) := by
    simpa only [take,dite_eq_left hk] using Classical.choose_spec (read_live hk (u (key k)))
  refine ⟨ks.map take,?_,?_,fun k hk => ⟨take k,List.mem_map_of_mem hk,(witness k hk).2.2⟩⟩
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
    exact (witness k hk).1
  · intro a ha b hb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
    apply (shape_spec shapeHere (witness k hk).1 (witness l hl).1).mpr
    rw [(witness k hk).2.1,(witness l hl).2.1]
    by_cases same : k = l
    · exact Or.inl (congrArg take same)
    · exact Or.inr same

private def bitsOf (d : Data) (u : Nat → Bool) (v : Nat) : Bool :=
  (pool d).any fun a => key (classOf d a) == v && u (key a) &&
    blockers d a != (profiles d (classOf d a)).headD []

private theorem bit_of_choice {d : Data} (shapeHere : shape d (tagged d) = true)
    {u : Nat → Bool} (fit : ∀ a ∈ d.2.2, ∀ b ∈ d.2.2,
      u (key a) = true → u (key b) = true → coherent d.2.1 a b = true)
    {a : Choice} (alive : a ∈ d.2.2) (yes : u (key a) = true) :
    bitsOf d u (key (classOf d a)) = decide (blockers d a ≠ (profiles d (classOf d a)).headD []) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro bit
    obtain ⟨b,hb,observed⟩ := List.any_eq_true.mp bit
    obtain ⟨pair,other⟩ := Bool.and_eq_true_iff.mp observed
    obtain ⟨keysEq,on⟩ := Bool.and_eq_true_iff.mp pair
    have same := key_injective (beq_iff_eq.mp keysEq)
    have fitPairs := fit b (List.mem_dedup.mp hb) a alive on yes
    rcases (shape_spec shapeHere (List.mem_dedup.mp hb) alive).mp fitPairs with eq | different
    · rw [eq] at other
      exact bne_iff_ne.mp other
    · exact (different same).elim
  · intro differs
    exact List.any_eq_true.mpr ⟨a,List.mem_dedup.mpr alive,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr rfl,yes⟩,
        bne_iff_ne.mpr differs⟩⟩

theorem signed_exact {d : Data} (shapeHere : shape d (tagged d) = true)
    (checked : binaryProfiles d = true) :
    (signed d).Satisfiable ↔ ¬ AllCoherent d := by
  constructor
  · rintro ⟨u,model⟩ everything
    obtain ⟨q,live,fit,readback⟩ := choose_compatible shapeHere u
    obtain ⟨w,hw,yes⟩ := everything q live fit
    obtain ⟨k,hk,bit⟩ := (signed_model d u).mp model w hw
    obtain ⟨a,ha,eq⟩ := readback k hk
    exact Bool.false_ne_true (((mem_blockers.mp (eq.symm ▸ bit)).2).symm.trans (yes a ha))
  · intro failure
    obtain ⟨u,model⟩ := (compile_exact d).mpr failure
    obtain ⟨fit,absent⟩ := (compile_model d u).mp model
    refine ⟨bitsOf d u,(signed_model d _).mpr ?_⟩
    intro w hw
    obtain ⟨a,live,on,off⟩ := absent w hw
    let k := classOf d a
    have kLive := class_mem live
    have yes : blockers d a ∈ profiles d k := mem_profiles.mpr ⟨a,live,rfl,rfl⟩
    refine ⟨k,kLive,?_⟩
    rw [bit_of_choice shapeHere fit live on,read_of_profile (potential_width checked kLive) yes]
    exact mem_blockers.mpr ⟨hw,off⟩

theorem signed_global {d : Data} (shapeHere : shape d (tagged d) = true)
    (checked : binaryProfiles d = true) : (signed d).Satisfiable ↔ (compile d).Satisfiable :=
  (signed_exact shapeHere checked).trans (compile_exact d).symm

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed

