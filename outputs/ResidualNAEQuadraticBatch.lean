import ResidualNAEQuadraticAggregation

namespace CanonicalResidual.NAE.QuadraticStar.Batch

open Cslib.Logic.PL
open scoped BigOperators

set_option maxHeartbeats 2100000

abbrev Centres := List Nat
abbrev Input := Centres × List Coupling

def extension (cs : Centres) (a b : Nat → Bool) (v : Nat) : Bool :=
  if cs.contains v then b v else a v

def independent (cs : Centres) (es : List Coupling) : Bool :=
  es.all (fun e => e.1.1 == e.1.2 || !(cs.contains e.1.1 && cs.contains e.1.2))

def hasCentre (cs : Centres) (e : Coupling) : Bool :=
  e.1.1 != e.1.2 && (cs.contains e.1.1 || cs.contains e.1.2)

def exterior (cs : Centres) (es : List Coupling) : List Coupling :=
  es.filter (fun e => !(hasCentre cs e))

def eligible (ss : List Spoke) : Bool :=
  decide (ss.length ≤ 4) && (ss.length != 4 || decide (names (atFour ss)).Nodup)

def localTerms (ss : List Spoke) : Terms := emit (atFour ss) (ss.length == 4)

def baseTerms (es : List Coupling) : Terms := es.map (fun e => (edgeSupport e.1.1 e.1.2,8*e.2))

def negateTerms (ts : Terms) : Terms := ts.map (fun t => (t.1,-t.2))

def polynomial (p : Input) : Terms :=
  baseTerms (exterior p.1 p.2) ++ (p.1.flatMap fun v => negateTerms (localTerms (spokes v p.2)))

def checkedInput (p : Input) : Bool :=
  decide p.1.Nodup && independent p.1 p.2 && p.1.all (fun v => eligible (spokes v p.2))

def batchReduce (p : Input) : Option Terms :=
  if checkedInput p then
    let ts := aggregate (polynomial p)
    if pairwiseOnly ts then some ts else none
  else none

private theorem independent_edge {cs : Centres} {es : List Coupling} {x y : Nat} {k : Int}
    (h : independent cs es = true) (used : ((x,y),k) ∈ es) (ne : x ≠ y) (hx : x ∈ cs) : y ∉ cs := by
  intro hy
  have h' := List.all_eq_true.mp h _ used
  simp [ne,hx,hy] at h'

private def load (a : Nat → Bool) (v : Nat) (e : Coupling) : ℚ :=
  if touches v e then spokeRead a (other v e,e.2) else 0

private def untouched (cs : Centres) (a : Nat → Bool) (e : Coupling) : ℚ :=
  if hasCentre cs e then 0 else couplingCost a e

private theorem split_edge (cs : Centres) (a b : Nat → Bool) (x y : Nat) (k : Int)
    (h : x ≠ y → x ∈ cs → y ∉ cs) :
    couplingCost (extension cs a b) ((x,y),k) =
      untouched cs a ((x,y),k) + ∑ v ∈ cs.toFinset, spin (b v) * load a v ((x,y),k) := by
  by_cases same : x = y
  · subst y
    simp [couplingCost,product,spin_sq,untouched,hasCentre,load,touches]
  have extract (v : Nat) (apart : v ≠ x ∧ v ≠ y) : load a v ((x,y),k) = 0 := by
    simp [load,touches,Ne.symm apart.1,Ne.symm apart.2]
  by_cases hx : x ∈ cs
  · have hy := h same hx
    rw [Finset.sum_eq_single x]
    · simp [untouched,hasCentre,load,touches,other,extension,hx,hy,same,couplingCost,product,spokeRead,
        mul_assoc,mul_comm]
    · intro v hv ne
      have away : v ≠ y := fun eq => hy (eq ▸ (List.mem_toFinset.mp hv))
      simp [extract v ⟨ne,away⟩]
    · intro no
      exact False.elim (no (List.mem_toFinset.mpr hx))
  · by_cases hy : y ∈ cs
    · rw [Finset.sum_eq_single y]
      · simp [untouched,hasCentre,load,touches,other,extension,hx,hy,same,couplingCost,product,spokeRead,
          mul_assoc,mul_comm]
      · intro v hv ne
        have away : v ≠ x := fun eq => hx (eq ▸ (List.mem_toFinset.mp hv))
        simp [extract v ⟨away,ne⟩]
      · intro no
        exact False.elim (no (List.mem_toFinset.mpr hy))
    · have zero : (∑ v ∈ cs.toFinset, spin (b v) * load a v ((x,y),k)) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have used := List.mem_toFinset.mp hv
        rw [extract v ⟨fun eq => hx (eq ▸ used),fun eq => hy (eq ▸ used)⟩,mul_zero]
      simp [zero,untouched,hasCentre,extension,hx,hy,couplingCost,product]

private theorem kept_cons (cs : Centres) (a : Nat → Bool) (e : Coupling) (es : List Coupling) :
    energyCost a (exterior cs (e::es)) = untouched cs a e + energyCost a (exterior cs es) := by
  cases eq : hasCentre cs e <;> simp [energyCost,exterior,untouched,eq]

private theorem load_cons (a : Nat → Bool) (v : Nat) (e : Coupling) (es : List Coupling) :
    amplitude a (spokes v (e::es)) = load a v e + amplitude a (spokes v es) := by
  cases eq : touches v e <;> simp [amplitude,spokes,load,eq]

theorem split_energy (cs : Centres) (a b : Nat → Bool) (es : List Coupling) (h : independent cs es = true) :
    energyCost (extension cs a b) es =
      energyCost a (exterior cs es) + ∑ v ∈ cs.toFinset, spin (b v) * amplitude a (spokes v es) := by
  induction es with
  | nil => simp [energyCost,exterior,amplitude,spokes]
  | cons e es ih =>
    obtain ⟨⟨x,y⟩,k⟩ := e
    have tail : independent cs es = true := List.all_eq_true.mpr fun _ hr =>
      List.all_eq_true.mp h _ (List.mem_cons_of_mem _ hr)
    change couplingCost (extension cs a b) ((x,y),k) + energyCost (extension cs a b) es = _
    rw [split_edge cs a b x y k (independent_edge h List.mem_cons_self),ih tail,kept_cons]
    simp only [load_cons,mul_add,Finset.sum_add_distrib]
    ring

private theorem short_data (a : Nat → Bool) (ss : List Spoke) (bound : ss.length ≤ 4) :
    readFour a (atFour ss) = amplitude a ss ∧
      (ss.length ≤ 3 → (atFour ss).2.2.2 = 0) := by
  obtain _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,_ | ⟨y,rest⟩⟩⟩⟩⟩ := ss
  all_goals simp [atFour,readFour,spokeRead,amplitude] at bound ⊢
  all_goals first | omega | ring

theorem localTerms_exact (a : Nat → Bool) (ss : List Spoke) (h : eligible ss = true) :
    value a (localTerms ss) = 8 * |amplitude a ss| := by
  have bound : ss.length ≤ 4 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨same,zero⟩ := short_data a ss bound
  by_cases full : ss.length = 4
  · simpa only [localTerms,full,beq_self_eq_true,same] using emit_full_exact a (atFour ss)
  · unfold localTerms
    have miss : (ss.length == 4) = false := Bool.eq_false_of_not_eq_true (fun eq => full (beq_iff_eq.mp eq))
    rw [miss,emit_short_exact a _ (zero (by omega)),same]

theorem localTerms_good (ss : List Spoke) (h : eligible ss = true) :
    ∀ t ∈ localTerms ss, GoodSupport t.1 := by
  apply emitted_good
  intro full
  have len := beq_iff_eq.mp full
  have second := (Bool.and_eq_true_iff.mp h).2
  simpa [len] using second

private theorem external_exact (a : Nat → Bool) (es : List Coupling) :
    value a (baseTerms es) = 8 * energyCost a es := by
  have edgeVal (x y : Nat) : monomial a (edgeSupport x y) = product a (x,y) := by
    by_cases same : x = y
    · subst y
      simp [edgeSupport,monomial,product,spin_sq]
    · rw [edgeSupport,ite_eq_right same]
      have eq := ((List.perm_insertionSort (· ≤ ·) [x,y]).map (spin ∘ a)).prod_eq
      exact eq.trans (by simp [product])
  induction es with
  | nil => simp [baseTerms,value,energyCost]
  | cons e es ih =>
    obtain ⟨⟨x,y⟩,k⟩ := e
    change ((8*k : Int) : ℚ) * monomial a (edgeSupport x y) + value a (baseTerms es) =
      8 * (couplingCost a ((x,y),k) + energyCost a es)
    rw [edgeVal,ih]
    simp only [Int.cast_mul,Int.cast_ofNat,couplingCost]
    ring

private theorem negate_exact (a : Nat → Bool) (ts : Terms) : value a (negateTerms ts) = -value a ts := by
  induction ts with
  | nil => simp [negateTerms,value]
  | cons t ts ih =>
    change ((-t.2 : Int) : ℚ) * monomial a t.1 + value a (negateTerms ts) = _
    rw [ih]
    simp only [value,List.map_cons,List.sum_cons,Int.cast_neg]
    ring

private theorem all_local (a : Nat → Bool) (p : Input) (N : p.1.Nodup)
    (ok : ∀ v ∈ p.1, eligible (spokes v p.2) = true) :
    value a (p.1.flatMap (fun v => negateTerms (localTerms (spokes v p.2)))) =
      -(8 * ∑ v ∈ p.1.toFinset, |amplitude a (spokes v p.2)|) := by
  obtain ⟨cs,es⟩ := p
  induction cs with
  | nil => simp [value]
  | cons v cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp N
    change value a (negateTerms (localTerms (spokes v es)) ++
      cs.flatMap (fun v => negateTerms (localTerms (spokes v es)))) =
        -(8 * ∑ x ∈ (v::cs).toFinset, |amplitude a (spokes x es)|)
    rw [value_append,negate_exact,localTerms_exact a _ (ok v List.mem_cons_self),
      ih tail (fun x hx => ok x (List.mem_cons_of_mem _ hx)),List.toFinset_cons,
        Finset.sum_insert (by simpa using fresh)]
    ring

private theorem split_checked {p : Input} (ok : checkedInput p = true) :
    p.1.Nodup ∧ independent p.1 p.2 = true ∧ ∀ v ∈ p.1, eligible (spokes v p.2) = true := by
  obtain ⟨left,eligibleAll⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨unique,sep⟩ := Bool.and_eq_true_iff.mp left
  exact ⟨of_decide_eq_true unique,sep,List.all_eq_true.mp eligibleAll⟩

theorem polynomial_good {p : Input} (h : checkedInput p = true) :
    ∀ t ∈ polynomial p, GoodSupport t.1 := by
  intro t ht
  rcases List.mem_append.mp ht with base | extra
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp base
    exact good_edge ..
  · obtain ⟨v,center,used⟩ := List.mem_flatMap.mp extra
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact localTerms_good _ ((split_checked h).2.2 v center) e he

private theorem poly_value (a : Nat → Bool) (p : Input) (h : checkedInput p = true) :
    value a (polynomial p) =
      8 * (energyCost a (exterior p.1 p.2) - ∑ v ∈ p.1.toFinset, |amplitude a (spokes v p.2)|) := by
  obtain ⟨unique,_,ok⟩ := split_checked h
  rw [polynomial,value_append,external_exact,all_local a p unique ok]
  ring

theorem polynomial_minimum (a : Nat → Bool) {p : Input} (ok : checkedInput p = true) :
    (∀ b, value a (polynomial p) ≤ 8 * energyCost (extension p.1 a b) p.2) ∧
      ∃ b, value a (polynomial p) = 8 * energyCost (extension p.1 a b) p.2 := by
  rw [poly_value a p ok]
  have sep := (split_checked ok).2.1
  constructor
  · intro b
    rw [split_energy _ _ _ _ sep,sub_eq_add_neg,← Finset.sum_neg_distrib]
    have le : (∑ v ∈ p.1.toFinset, -|amplitude a (spokes v p.2)|) ≤
        ∑ v ∈ p.1.toFinset, spin (b v) * amplitude a (spokes v p.2) := by
      apply Finset.sum_le_sum
      intro v _
      cases b v
      · simpa [spin] using (neg_le_neg (le_abs_self (amplitude a (spokes v p.2))))
      · simpa [spin] using (neg_abs_le (amplitude a (spokes v p.2)))
    linarith only [le]
  · let b (v : Nat) := decide (amplitude a (spokes v p.2) ≤ 0)
    refine ⟨b,?_⟩
    rw [split_energy _ _ _ _ sep,sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro v _
    by_cases sign : amplitude a (spokes v p.2) ≤ 0
    · simp [b,spin,sign,abs_of_nonpos sign]
    · simp [b,spin,sign,abs_of_nonneg (le_of_not_ge sign)]

theorem batchReduce_exact (a : Nat → Bool) {p : Input} {ts : Terms} (h : batchReduce p = some ts) :
    (∀ t ∈ ts, t.1.length ≤ 2) ∧
    (∀ b, value a ts ≤ 8 * energyCost (extension p.1 a b) p.2) ∧
      ∃ b, value a ts = 8 * energyCost (extension p.1 a b) p.2 := by
  have good : checkedInput p = true := by cases h' : checkedInput p <;> simp_all [batchReduce]
  have pairwise : pairwiseOnly (aggregate (polynomial p)) = true := by
    cases h' : pairwiseOnly (aggregate (polynomial p)) <;> simp_all [batchReduce]
  have eq : aggregate (polynomial p) = ts := by simpa [batchReduce,good,pairwise] using h
  subst ts
  rw [aggregate_exact]
  exact ⟨fun t ht => of_decide_eq_true (List.all_eq_true.mp pairwise t ht),polynomial_minimum a good⟩

theorem batchReduce_refusal {p : Input} (h : checkedInput p = true) :
    batchReduce p = none ↔ ¬ ∃ ps : RationalTerms, (∀ t ∈ ps, t.1.length ≤ 2) ∧
      ∀ a, rationalValue a ps = value a (polynomial p) := by
  rw [pairwise_iff_grouped _ (polynomial_good h)]
  cases hp : pairwiseOnly (aggregate (polynomial p)) <;> simp [batchReduce,h,hp]

def rawBatch (f : CNF Nat) (cs : Centres) : Option (Int × Terms) := do
  let e ← compile f
  let ts ← batchReduce (cs,e.2)
  return (8*e.1,ts)

theorem rawBatch_projection (a : Nat → Bool) {f : CNF Nat} {cs : Centres} {target : Int} {ts : Terms}
    (h : rawBatch f cs = some (target,ts)) :
    (∀ t ∈ ts, t.1.length ≤ 2) ∧
      (value a ts ≤ (target : ℚ) ↔ ∃ b : Nat → Bool, f.eval (extension cs a b) = true) := by
  cases decoded : compile f with
  | none => simp [rawBatch,decoded] at h
  | some e =>
    cases reduced : batchReduce (cs,e.2) with
    | none => simp [rawBatch,decoded,reduced] at h
    | some out =>
      have eq : 8*e.1 = target ∧ out = ts := by simpa [rawBatch,decoded,reduced] using h
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨small,every,⟨b,best⟩⟩ := batchReduce_exact a reduced
      refine ⟨small,?_⟩
      simp only [Int.cast_mul,Int.cast_ofNat]
      constructor
      · intro bound
        refine ⟨b,(compile_exact _ decoded).2.mp ?_⟩
        rw [best] at bound
        linarith
      · rintro ⟨b,yes⟩
        have le := (compile_exact _ decoded).2.mpr yes
        exact (every b).trans (mul_le_mul_of_nonneg_left le (by norm_num))

#print axioms split_energy
#print axioms polynomial_minimum
#print axioms batchReduce_exact
#print axioms batchReduce_refusal
#print axioms rawBatch_projection

end CanonicalResidual.NAE.QuadraticStar.Batch
