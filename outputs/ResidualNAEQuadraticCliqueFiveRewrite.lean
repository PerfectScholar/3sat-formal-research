import ResidualNAEQuadraticCliqueFiveFit
import ResidualNAEQuadraticCliqueFourClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary

open Cslib.Logic.PL
open Iteration (evalInteger Feasible)
open TripleBoundary (scaleRows eval_append eval_scale)
open scoped BigOperators

set_option maxHeartbeats 5300000
attribute [local irreducible] profile PortPartition.pieces

abbrev Record := Option Profile × List Coupling

def pieces (p : Names) (xs : List Coupling) : List (List Coupling) := PortPartition.pieces (portNames p) xs

def recordsWith (p : Names) (xs : List Coupling) (offer : List Coupling → Option Profile) : List Record :=
  (pieces p xs).map fun ys => (offer ys,ys)

def records (clauses : Nat) (p : Names) (xs : List Coupling) : List Record :=
  recordsWith p xs (profile clauses p)

def profiles (rs : List Record) : List Profile := rs.filterMap Prod.fst

def pooled (rs : List Record) : Profile := sumProfiles (profiles rs)

def picked (rs : List Record) : List Coupling := rs.flatMap fun r => if r.1.isSome then r.2 else []
def retained (rs : List Record) : List Coupling := rs.flatMap fun r => if r.1.isSome then [] else r.2

private theorem total_score (rs : List Record) (a : Nat → Bool) :
    evalInteger (picked rs) a + evalInteger (retained rs) a = (rs.map fun r => evalInteger r.2 a).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨m,ys⟩ := r
    cases m <;> simp only [picked,retained,List.flatMap_cons,List.map_cons,List.sum_cons,
      Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true,
      List.nil_append,eval_append] at ih ⊢ <;> omega

private theorem offered_split_score (p : Names) (xs : List Coupling) (offer : List Coupling → Option Profile)
    (a : Nat → Bool) :
    let rs := recordsWith p xs offer
    evalInteger (picked rs) a + evalInteger (retained rs) a = evalInteger xs a := by
  simpa only [recordsWith,List.map_map,Function.comp_def,pieces,PortPartition.eval_pieces] using
    total_score (recordsWith p xs offer) a

theorem split_score (clauses : Nat) (p : Names) (xs : List Coupling) (a : Nat → Bool) :
    let rs := records clauses p xs
    evalInteger (picked rs) a + evalInteger (retained rs) a = evalInteger xs a :=
  offered_split_score p xs (profile clauses p) a

private theorem pooled_lower (rs : List Record) (s : State) (a : Nat → Bool)
    (h : ∀ r ∈ rs, ∀ m, r.1 = some m → read m s ≤ evalInteger r.2 a) :
    read (pooled rs) s ≤ evalInteger (picked rs) a := by
  simp only [pooled,sum_read]
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    obtain ⟨m,ys⟩ := r
    have tail := ih (fun r hr n eq => h r (List.mem_cons_of_mem _ hr) n eq)
    cases m with
    | none => exact tail
    | some n =>
      have first := h (some n,ys) List.mem_cons_self n rfl
      have h := add_le_add first tail
      simpa only [profiles,List.filterMap_cons,Option.isSome_some,List.map_cons,List.sum_cons,
        picked,List.flatMap_cons,ite_true,eval_append] using h

private theorem pooled_attained (rs : List Record) (s : State) (a : Nat → Bool)
    (h : ∀ r ∈ rs, ∀ m, r.1 = some m → evalInteger r.2 a = read m s) :
    evalInteger (picked rs) a = read (pooled rs) s := by
  simp only [pooled,sum_read]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨m,ys⟩ := r
    have tail := ih (fun r hr n eq => h r (List.mem_cons_of_mem _ hr) n eq)
    cases m with
    | none => exact tail
    | some n =>
      have first := h (some n,ys) List.mem_cons_self n rfl
      simp only [profiles,List.filterMap_cons,List.map_cons,List.sum_cons,picked,List.flatMap_cons,
        Option.isSome_some,ite_true,eval_append] at tail ⊢
      rw [first,tail]

private theorem retained_same (rs : List Record) (a b : Nat → Bool)
    (h : ∀ r ∈ rs, r.1 = none → evalInteger r.2 b = evalInteger r.2 a) :
    evalInteger (retained rs) b = evalInteger (retained rs) a := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨m,ys⟩ := r
    have tail := ih (fun r hr eq => h r (List.mem_cons_of_mem _ hr) eq)
    cases m with
    | none =>
      have first := h (none,ys) List.mem_cons_self rfl
      simp only [retained,List.flatMap_cons,Option.isSome_none,Bool.false_eq_true,ite_false,eval_append] at tail ⊢
      rw [first,tail]
    | some m => exact tail

private def localValue (m : Option Profile) (ys : List Coupling) (p : Names) (a : Nat → Bool) : Int :=
  (m.map (fun t => read t (relative p a))).getD (evalInteger ys a)

private theorem offered_lift {clauses : Nat} {p : Names} (ordered : Ordered p) (xs : List Coupling)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (a : Nat → Bool) :
    let rs := recordsWith p xs offer
    ∃ b, (∀ i, b (names p i) = a (names p i)) ∧
      evalInteger (picked rs) b = read (pooled rs) (relative p a) ∧
      evalInteger (retained rs) b = evalInteger (retained rs) a := by
  let cost (ys : List Coupling) := localValue (offer ys) ys p a
  have each (ys : List Coupling) : ∃ b : Nat → Bool,
      (∀ v ∈ portNames p,b v = a v) ∧ evalInteger ys b = cost ys := by
    cases h : offer ys with
    | none => exact ⟨a,fun _ _ => rfl,by simp [cost,localValue,h]⟩
    | some m =>
      obtain ⟨b,pins,score⟩ := (profile_exact ordered (valid ys m h) (fun i => a (names p i))).1
      refine ⟨b,?_,?_⟩
      · intro v hv
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
        exact pins i
      · simpa [cost,localValue,h,relative_eq] using score
  obtain ⟨b,boundary,values⟩ := PortPartition.realize_each (cost := cost) (ports := portNames p)
    (xs := xs) (pins := a) (fun ys _ => each ys)
  refine ⟨b,fun i => boundary _ (List.mem_ofFn.mpr ⟨i,rfl⟩),?_,?_⟩
  · apply pooled_attained
    intro r hr m took
    change r ∈ (pieces p xs).map (fun ys => (offer ys,ys)) at hr
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hr
    have found : offer ys = some m := took
    have got := values ys (show ys ∈ PortPartition.pieces (portNames p) xs from hy)
    simpa only [cost,localValue,found,Option.map_some,Option.getD_some] using got
  · apply retained_same
    intro r hr skipped
    change r ∈ (pieces p xs).map (fun ys => (offer ys,ys)) at hr
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hr
    have missing : offer ys = none := skipped
    have got := values ys (show ys ∈ PortPartition.pieces (portNames p) xs from hy)
    simpa only [cost,localValue,missing,Option.map_none,Option.getD_none] using got

theorem lift_pooled {p : Names} (ordered : Ordered p) (clauses : Nat) (xs : List Coupling) (a : Nat → Bool) :
    let rs := records clauses p xs
    ∃ b, (∀ i, b (names p i) = a (names p i)) ∧
      evalInteger (picked rs) b = read (pooled rs) (relative p a) ∧
      evalInteger (retained rs) b = evalInteger (retained rs) a :=
  offered_lift ordered xs (fun _ _ h => h) a

private theorem pin_exists {p : Names} (ordered : Ordered p) (s : Pins) : ∃ a : Nat → Bool, ∀ i, a (names p i) = s i := by
  classical
  refine ⟨fun v => if h : ∃ i, names p i = v then s h.choose else false,?_⟩
  intro i
  have h : ∃ j, names p j = names p i := ⟨i,rfl⟩
  change (if h : ∃ j, names p j = names p i then s h.choose else false) = s i
  rw [dite_eq_left h, names_injective ordered h.choose_spec]

private theorem offered_minimum {clauses : Nat} {p : Names} (ordered : Ordered p) (xs : List Coupling)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (s : Pins) :
    let rs := recordsWith p xs offer
    IsConditionalMinimum (names p) s (picked rs) (read (pooled rs) (relativePins s)) := by
  obtain ⟨a,pins⟩ := pin_exists ordered s
  obtain ⟨b,boundary,score,_⟩ := offered_lift ordered xs valid a
  have state : relative p a = relativePins s := by rw [relative_eq,funext pins]
  rw [state] at score
  refine ⟨⟨b,fun i => (boundary i).trans (pins i),score⟩,?_⟩
  intro z hz
  apply pooled_lower
  intro r hr m known
  change r ∈ (pieces p xs).map (fun ys => (offer ys,ys)) at hr
  obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hr
  exact (profile_exact ordered (valid ys m known) s).2 z hz

theorem pooled_minimum {p : Names} (ordered : Ordered p) (clauses : Nat) (xs : List Coupling) (s : Pins) :
    let rs := records clauses p xs
    IsConditionalMinimum (names p) s (picked rs) (read (pooled rs) (relativePins s)) :=
  offered_minimum ordered xs (fun _ _ h => h) s

private theorem record_parity (rs : List Record) (s t : State)
    (each : ∀ r ∈ rs, ∀ m, r.1 = some m → read m s % 2 = read m t % 2) :
    read (pooled rs) s % 2 = read (pooled rs) t % 2 := by
  simp only [pooled,sum_read]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun r h m eq => each r (List.mem_cons_of_mem _ h) m eq)
    obtain ⟨opt,ys⟩ := r
    cases opt with
    | none => exact tail
    | some m =>
      have head := each (some m,ys) List.mem_cons_self m rfl
      simp only [profiles,List.filterMap_cons,List.map_cons,List.sum_cons] at tail ⊢
      omega

private theorem offered_parity {clauses : Nat} {p : Names} (ordered : Ordered p) (xs : List Coupling)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (s t : State) :
    let rs := recordsWith p xs offer
    read (pooled rs) s % 2 = read (pooled rs) t % 2 := by
  apply record_parity
  intro r hr m eq
  change r ∈ (pieces p xs).map (fun ys => (offer ys,ys)) at hr
  obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hr
  exact profile_parity ordered (valid ys m eq) s t

theorem pooled_parity (clauses : Nat) {p : Names} (ordered : Ordered p) (xs : List Coupling) (s t : State) :
    let rs := records clauses p xs
    read (pooled rs) s % 2 = read (pooled rs) t % 2 :=
  offered_parity ordered xs (fun _ _ h => h) s t

def assemble (p : Names) (target : Int) (rs : List Record) : Energy :=
  let m := pooled rs
  let r := emit p m
  (scale m * target - r.1,r.2 ++ scaleRows (scale m) (retained rs))

private theorem assembly_score {clauses : Nat} {p : Names} (ordered : Ordered p) (e : Energy)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (degree : vanishes (pooled (recordsWith p e.2 offer)) = true) (a : Nat → Bool) :
    let rs := recordsWith p e.2 offer
    let m := pooled rs
    (emit p m).1 + evalInteger (assemble p e.1 rs).2 a =
      scale m*(read m (relative p a) + evalInteger (retained rs) a) := by
  simp only [assemble,eval_append,eval_scale,← add_assoc,
    emit_exact _ _ degree (offered_parity ordered e.2 valid),mul_add]

theorem offered_assembly_exact {clauses : Nat} {p : Names} (ordered : Ordered p) (e : Energy)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (degree : vanishes (pooled (recordsWith p e.2 offer)) = true) :
    Feasible (assemble p e.1 (recordsWith p e.2 offer)) ↔ Feasible e := by
  let rs := recordsWith p e.2 offer
  let m := pooled rs
  let out := assemble p e.1 rs
  have target : out.1 = scale m * e.1 - (emit p m).1 := rfl
  change (∃ a, energyCost a out.2 ≤ (out.1 : ℚ)) ↔ ∃ a, energyCost a e.2 ≤ (e.1 : ℚ)
  simp only [← Iteration.evalInteger_exact,Int.cast_le]
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,_,cost,keep⟩ := offered_lift ordered e.2 valid a
    have split := offered_split_score p e.2 offer b
    change evalInteger (picked rs) b + evalInteger (retained rs) b = evalInteger e.2 b at split
    rw [cost,keep] at split
    have eq := assembly_score ordered e valid degree a
    change (emit p m).1 + evalInteger out.2 a =
      scale m*(read m (relative p a) + evalInteger (retained rs) a) at eq
    rw [split] at eq
    have correct : scale m * evalInteger e.2 b ≤ scale m * e.1 := by omega
    exact ⟨b,le_of_mul_le_mul_left correct (scale_positive m)⟩
  · rintro ⟨a,ok⟩
    have lower := (offered_minimum ordered e.2 valid (fun i => a (names p i))).2 a fun _ => rfl
    have split := offered_split_score p e.2 offer a
    change evalInteger (picked rs) a + evalInteger (retained rs) a = evalInteger e.2 a at split
    rw [← relative_eq] at lower
    change read m (relative p a) ≤ evalInteger (picked rs) a at lower
    have reduced : read m (relative p a) + evalInteger (retained rs) a ≤ e.1 := by omega
    have mult := Int.mul_le_mul_of_nonneg_left reduced (scale_positive m).le
    have eq := assembly_score ordered e valid degree a
    change (emit p m).1 + evalInteger out.2 a =
      scale m*(read m (relative p a) + evalInteger (retained rs) a) at eq
    exact ⟨a,by omega⟩

theorem assembly_exact {clauses : Nat} {p : Names} (ordered : Ordered p) (e : Energy)
    (degree : vanishes (pooled (records clauses p e.2)) = true) :
    Feasible (assemble p e.1 (records clauses p e.2)) ↔ Feasible e :=
  offered_assembly_exact ordered e (fun _ _ h => h) degree

private theorem row_mass_split (rs : List Record) :
    Budget.edgeMass (picked rs) + Budget.edgeMass (retained rs) = (rs.map fun r => Budget.edgeMass r.2).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨m,ys⟩ := r
    cases m <;> simp only [picked,retained,List.flatMap_cons,Option.isSome_none,Option.isSome_some,
      Bool.false_eq_true,ite_true,ite_false,List.nil_append,List.map_cons,List.sum_cons,
      Budget.edgeMass,List.map_append,List.sum_append] at ih ⊢ <;> omega

private theorem scale_mass (d : Int) (xs : List Coupling) :
    Budget.edgeMass (scaleRows d xs) = d.natAbs*Budget.edgeMass xs := by
  induction xs with
  | nil => simp [scaleRows,Budget.edgeMass]
  | cons r rs ih =>
    change (d*r.2).natAbs + Budget.edgeMass (scaleRows d rs) = d.natAbs*(r.2.natAbs + Budget.edgeMass rs)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem offered_assembly_mass {clauses : Nat} {p : Names} (ordered : Ordered p) (e : Energy)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (degree : vanishes (pooled (recordsWith p e.2 offer)) = true) :
    let rs := recordsWith p e.2 offer
    Budget.mass (assemble p e.1 rs) ≤ (scale (pooled rs)).natAbs*Budget.mass e := by
  let rs := recordsWith p e.2 offer
  let m := pooled rs
  let d := scale m
  let t := emit p m
  have storage : Budget.mass t ≤ d.natAbs * Budget.edgeMass (picked rs) :=
    emit_mass p (names_injective ordered) m degree (offered_parity ordered e.2 valid) (offered_minimum ordered e.2 valid)
  have partition : Budget.edgeMass (picked rs) + Budget.edgeMass (retained rs) = Budget.edgeMass e.2 := by
    rw [row_mass_split]
    simpa only [rs,recordsWith,pieces,Budget.edgeMass,List.map_map,Function.comp_def] using
      PortPartition.sum_pieces (portNames p) e.2 (fun r => r.2.natAbs)
  have shift : (d*e.1-t.1).natAbs ≤ d.natAbs*e.1.natAbs + t.1.natAbs := by
    simpa only [sub_eq_add_neg,Int.natAbs_mul,Int.natAbs_neg] using Int.natAbs_add_le (d*e.1) (-t.1)
  change (d*e.1-t.1).natAbs + Budget.edgeMass (t.2 ++ scaleRows d (retained rs)) ≤ d.natAbs*Budget.mass e
  rw [show Budget.edgeMass (t.2 ++ scaleRows d (retained rs)) =
    Budget.edgeMass t.2 + Budget.edgeMass (scaleRows d (retained rs)) by simp [Budget.edgeMass,List.sum_append],scale_mass]
  calc
    _ ≤ d.natAbs*e.1.natAbs + Budget.mass t + d.natAbs*Budget.edgeMass (retained rs) := by unfold Budget.mass; omega
    _ ≤ d.natAbs*e.1.natAbs + d.natAbs*Budget.edgeMass (picked rs) + d.natAbs*Budget.edgeMass (retained rs) := by omega
    _ = _ := by rw [Nat.add_assoc,← Nat.mul_add,partition,Budget.mass,Nat.mul_add]

theorem assembly_mass {clauses : Nat} {p : Names} (ordered : Ordered p) (e : Energy)
    (degree : vanishes (pooled (records clauses p e.2)) = true) :
    let rs := records clauses p e.2
    Budget.mass (assemble p e.1 rs) ≤ (scale (pooled rs)).natAbs*Budget.mass e :=
  offered_assembly_mass ordered e (fun _ _ h => h) degree

private theorem offered_score_lift {clauses : Nat} {p : Names} (ordered : Ordered p) (xs : List Coupling)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (a : Nat → Bool) :
    let rs := recordsWith p xs offer
    ∃ b, evalInteger xs b = read (pooled rs) (relative p a) + evalInteger (retained rs) a := by
  obtain ⟨b,_,values,keep⟩ := offered_lift ordered xs valid a
  have split := offered_split_score p xs offer b
  dsimp only at split
  rw [values,keep] at split
  exact ⟨b,split.symm⟩

theorem integral_of_lift {p : Names} (ordered : Ordered p) {xs tail : List Coupling} {m : Profile}
    (uniform : UniformModFour xs) (degree : vanishes m = true)
    (lift : ∀ a, ∃ b, evalInteger xs b = read m (relative p a) + evalInteger tail a) : integral m = true := by
  apply integral_of_mixed m degree
  intro i j different
  let z : Nat → Bool := fun _ => false
  let a : Nat → Bool := fun v => v == names p i
  let b : Nat → Bool := fun v => v == names p j
  let c := TripleBoundary.xorModel z a b
  have pin (k l : Port) : (names p k == names p l) = (k == l) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => names_injective ordered h,congrArg (names p)⟩
  have ap : (fun k => a (names p k)) = single i := by funext k; exact pin k i
  have bp : (fun k => b (names p k)) = single j := by funext k; exact pin k j
  have cp : (fun k => c (names p k)) = double i j := by
    funext k
    change (false ^^ (names p k == names p i) ^^ (names p k == names p j)) = _
    rw [pin,pin]
    by_cases h : k = i
    · subst k
      simp [double,ne_of_lt different]
    · have off : (k == i) = false := by simpa using h
      simp [double,off]
  obtain ⟨z',hz⟩ := lift z
  obtain ⟨a',ha⟩ := lift a
  obtain ⟨b',hb⟩ := lift b
  obtain ⟨c',hc⟩ := lift c
  have mza := uniform z' a'
  have mzb := uniform z' b'
  have mzc := uniform z' c'
  have tailSum := TripleBoundary.xor_score_mod_four tail z a b
  change (evalInteger tail z + evalInteger tail a + evalInteger tail b + evalInteger tail c) % 4 = 0 at tailSum
  have tailParity := PairBoundary.Summary.eval_parity tail a b
  rw [relative_eq] at hz
  change evalInteger xs z' = read m (relativePins zeroPins) + evalInteger tail z at hz
  rw [relative_eq,ap] at ha
  rw [relative_eq,bp] at hb
  rw [relative_eq,cp] at hc
  simp only [secondDiff]
  omega

theorem offered_dilation {clauses : Nat} {p : Names} (ordered : Ordered p) (e : Energy)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (degree : vanishes (pooled (recordsWith p e.2 offer)) = true) :
    let rs := recordsWith p e.2 offer
    let d := scale (pooled rs)
    let new := (assemble p e.1 rs).2
    (UniformModFour e.2 → d = 1 ∧ UniformModFour new) ∧ (d = 2 → UniformModFour new) := by
  let rs := recordsWith p e.2 offer
  let m := pooled rs
  let d := scale m
  have lift (a : Nat → Bool) : ∃ b, evalInteger e.2 b = read m (relative p a) + evalInteger (retained rs) a :=
    offered_score_lift ordered e.2 valid a
  have score (a : Nat → Bool) : (emit p m).1 + evalInteger (assemble p e.1 rs).2 a =
      d*(read m (relative p a) + evalInteger (retained rs) a) := assembly_score ordered e valid degree a
  change (UniformModFour e.2 → d = 1 ∧ UniformModFour _) ∧ (d = 2 → UniformModFour _)
  constructor
  · intro uniform
    have integer := integral_of_lift ordered uniform degree lift
    have one : d = 1 := by simp [d,scale,show integral m = true from integer]
    refine ⟨one,?_⟩
    intro a b
    obtain ⟨a',ha⟩ := lift a
    obtain ⟨b',hb⟩ := lift b
    have same := uniform a' b'
    have sa := score a
    have sb := score b
    rw [one,one_mul,← ha] at sa
    rw [one,one_mul,← hb] at sb
    have shifted {t x y u v : Int} (h₁ : t+x = u) (h₂ : t+y = v) (modulo : u % 4 = v % 4) :
        x % 4 = y % 4 := by omega
    exact shifted sa sb same
  · intro two a b
    have sa := score a
    have sb := score b
    rw [two] at sa sb
    have table := (offered_parity ordered e.2 valid (relative p a) (relative p b))
    change read m (relative p a) % 2 = read m (relative p b) % 2 at table
    have tail := PairBoundary.Summary.eval_parity (retained rs) a b
    have doubled {t x y u v a b : Int} (h₁ : t+x = 2*(u+a)) (h₂ : t+y = 2*(v+b))
        (p : u % 2 = v % 2) (q : a % 2 = b % 2) : x % 4 = y % 4 := by omega
    exact doubled sa sb table tail

def candidates (xs : List Coupling) : List Names :=
  let live := liveNames xs
  (FourBoundary.candidates xs).flatMap fun p =>
    (live.filter (fun v => decide (p.2.2.2 < v))).map fun v => (p,v)

theorem candidate_ordered {xs : List Coupling} {p : Names} (seen : p ∈ candidates xs) : Ordered p := by
  obtain ⟨base,hp,tail⟩ := List.mem_flatMap.mp seen
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
  exact ⟨FourBoundary.candidate_ordered hp,of_decide_eq_true (List.mem_filter.mp hv).2⟩

private theorem candidate_names {xs : List Coupling} {p : Names} (seen : p ∈ candidates xs) :
    portNames p ⊆ liveNames xs := by
  obtain ⟨base,hp,tail⟩ := List.mem_flatMap.mp seen
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
  have four := FourBoundary.Select.ports_live hp
  have last := (List.mem_filter.mp hv).1
  intro vertex hit
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hit
  fin_cases i
  · exact four (by simp [FourBoundary.portNames,names])
  · exact four (by simp [FourBoundary.portNames,names])
  · exact four (by simp [FourBoundary.portNames,names])
  · exact four (by simp [FourBoundary.portNames,names])
  · exact last

theorem offered_names {e : Energy} {p : Names} (seen : p ∈ candidates e.2)
    (offer : List Coupling → Option Profile) :
    liveNames (assemble p e.1 (recordsWith p e.2 offer)).2 ⊆ liveNames e.2 := by
  let rs := recordsWith p e.2 offer
  intro v hv
  obtain ⟨r,hr,ends⟩ := Iteration.live_hit.mp hv
  change r ∈ (emit p (pooled rs)).2 ++ scaleRows (scale (pooled rs)) (retained rs) at hr
  rcases List.mem_append.mp hr with inNew | inOld
  · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp inNew
    apply candidate_names seen
    rcases ends with left | right
    · exact List.mem_ofFn.mpr ⟨pair.1,left.symm⟩
    · exact List.mem_ofFn.mpr ⟨pair.2,right.symm⟩
  · obtain ⟨original,old,rfl⟩ := List.mem_map.mp inOld
    obtain ⟨item,hItem,used⟩ := List.mem_flatMap.mp old
    split at used
    · exact (List.not_mem_nil used).elim
    · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hItem
      exact Iteration.live_hit.mpr ⟨original,PortPartition.row_source hy used,ends⟩

def rewriteAt (clauses : Nat) (e : Energy) (p : Names) : Option Energy :=
  let rs := records clauses p e.2
  if vanishes (pooled rs) then
    let r := Budget.normalize (assemble p e.1 rs)
    if r.2.length < e.2.length then some r else none
  else none

theorem rewriteAt_read {clauses : Nat} {p : Names} {e r : Energy} (hit : rewriteAt clauses e p = some r) :
    let rs := records clauses p e.2
    vanishes (pooled rs) = true ∧ r = Budget.normalize (assemble p e.1 rs) ∧ r.2.length < e.2.length := by
  let rs := records clauses p e.2
  let out := Budget.normalize (assemble p e.1 rs)
  change (if vanishes (pooled rs) then if out.2.length < e.2.length then some out else none else none) = _ at hit
  split at hit
  · rename_i zero
    split at hit
    · rename_i short
      have eq := (Option.some.inj hit).symm
      exact ⟨zero,eq,by rw [eq]; exact short⟩
    · contradiction
  · contradiction

def next (clauses : Nat) (e : Energy) : Option Energy :=
  (candidates e.2).findSome? (rewriteAt clauses e)

theorem next_exact {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) :
    Feasible r ↔ Feasible e := by
  obtain ⟨pre,cut,post,split,step,_⟩ := List.findSome?_eq_some_iff.mp hit
  have seen : cut ∈ candidates e.2 := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨zero,eq,_⟩ := rewriteAt_read step
  rw [eq]
  exact (Budget.normalize_feasible _).trans (assembly_exact (candidate_ordered seen) e zero)

def follow (clauses : Nat) (e : Energy) : Option Bool :=
  (next clauses e).bind (FourBoundary.Closure.run clauses)

def afterClosed (clauses : Nat) (e : Energy) : Option Bool :=
  (PairBoundary.run clauses e).orElse (fun _ => follow clauses e)

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (TripleBoundary.run clauses e).orElse (fun _ => afterClosed clauses (FourBoundary.Closure.close clauses e))

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem follow_exact {clauses : Nat} {e : Energy} {ans : Bool} (hit : follow clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases h : next clauses e with
  | none => simp [follow,h] at hit
  | some r =>
    have known : FourBoundary.Closure.run clauses r = some ans := by simpa [follow,h] using hit
    exact (FourBoundary.Closure.run_exact known).trans (next_exact h)

theorem run_exact {clauses : Nat} {e : Energy} {ans : Bool} (hit : run clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases base : TripleBoundary.run clauses e with
  | some b => exact TripleBoundary.run_exact (show TripleBoundary.run clauses e = some ans by simpa [run,base] using hit)
  | none =>
    let r := FourBoundary.Closure.close clauses e
    have after : afterClosed clauses r = some ans := by simpa [run,base] using hit
    have sound : ans = true ↔ Feasible r := by
      cases old : PairBoundary.run clauses r with
      | none => exact follow_exact (show follow clauses r = some ans by simpa [afterClosed,old] using after)
      | some b =>
        have got : PairBoundary.run clauses r = some ans := by simpa [afterClosed,old] using after
        exact PairBoundary.Summary.run_exact (show PairBoundary.Summary.run clauses r = some ans by
          simp [PairBoundary.Summary.run,got])
    exact sound.trans (FourBoundary.Closure.close_properties clauses e).feasible

theorem solve_exact {f : CNF Nat} {ans : Bool} (hit : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at hit
  | some e =>
    have output : run f.length e = some ans := by simpa [solve,source] using hit
    exact (run_exact output).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms lift_pooled
#print axioms pooled_minimum
#print axioms offered_assembly_exact
#print axioms offered_assembly_mass
#print axioms integral_of_lift
#print axioms offered_dilation
#print axioms offered_names
#print axioms assembly_exact
#print axioms assembly_mass
#print axioms next_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary
