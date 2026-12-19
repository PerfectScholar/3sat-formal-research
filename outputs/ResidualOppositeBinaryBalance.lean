import ResidualAffinePhaseMaskGramAlternationGuardedPairEnvelopeNative

/-! Equal endpoint multiplicities make opposite-signed binary clauses tight.
Peeling keeps each complete alternating factor of a two-matching bank. -/
namespace CanonicalResidual.OppositeBinaryBalance

open Cslib.Logic.PL

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

abbrev Edge := Nat × Nat
abbrev Edges := List Edge
abbrev Bank := Edges × Edges
abbrev Assignment := Nat → Bool
abbrev Equations := AffineSystem Nat

def endpoints (es : Edges) : List Nat := es.flatMap fun e => [e.1,e.2]

def Closed (p : Bank) : Prop := (endpoints p.1).Perm (endpoints p.2)

def capacityOne (p : Bank) : Prop :=
  ∀ v,(endpoints p.1).count v ≤ 1 ∧ (endpoints p.2).count v ≤ 1

def row (s : Bool) (e : Edge) : Clause Nat := [(e.1,s),(e.2,s)]

def clauses (p : Bank) : CNF Nat := p.1.map (row true) ++ p.2.map (row false)

def equation (e : Edge) : AffineEquation Nat := ⟨[e.1,e.2],true⟩

def parity (p : Bank) : Equations := (p.1 ++ p.2).map equation

def degrees (p : Bank) : List Nat × List Nat := (endpoints p.1,endpoints p.2)

def sameDegree (d : List Nat × List Nat) (v : Nat) : Bool := d.1.count v == d.2.count v

def eligible (d : List Nat × List Nat) (e : Edge) : Bool :=
  sameDegree d e.1 && sameDegree d e.2

def trim (p : Bank) : Bank :=
  let d := degrees p
  (p.1.filter (eligible d), p.2.filter (eligible d))

def close (p : Bank) : Bank := trim^[p.1.length+p.2.length] p

private def weight (a : Assignment) (e : Edge) : Nat := (a e.1).toNat + (a e.2).toNat

private theorem endpoints_length (es : Edges) : (endpoints es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [endpoints,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

private theorem weight_total (a : Assignment) (es : Edges) :
    (es.map (weight a)).sum = ((endpoints es).map (fun v => (a v).toNat)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change weight a e + (es.map (weight a)).sum =
      (a e.1).toNat + ((a e.2).toNat + ((endpoints es).map (fun v => (a v).toNat)).sum)
    simp only [weight,ih,Nat.add_assoc]

private theorem lower_sum {es : Edges} {w : Edge → Nat} (lower : ∀ e ∈ es,1 ≤ w e) :
    es.length ≤ (es.map w).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have one := lower e List.mem_cons_self
    have rest := ih fun t h => lower t (List.mem_cons_of_mem e h)
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem upper_sum {es : Edges} {w : Edge → Nat} (upper : ∀ e ∈ es,w e ≤ 1) :
    (es.map w).sum ≤ es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have one := upper e List.mem_cons_self
    have rest := ih fun t h => upper t (List.mem_cons_of_mem e h)
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem tight_lower {es : Edges} {w : Edge → Nat} (lower : ∀ e ∈ es,1 ≤ w e)
    (exactSum : (es.map w).sum = es.length) : ∀ e ∈ es,w e = 1 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have one := lower e List.mem_cons_self
    have tailLower : ∀ t ∈ es,1 ≤ w t := fun t h => lower t (List.mem_cons_of_mem e h)
    have tailBound := lower_sum tailLower
    simp only [List.length_cons,List.map_cons,List.sum_cons] at exactSum
    intro edge used
    rcases List.mem_cons.mp used with rfl | later
    · omega
    · exact ih tailLower (by omega) edge later

private theorem tight_upper {es : Edges} {w : Edge → Nat} (upper : ∀ e ∈ es,w e ≤ 1)
    (exactSum : (es.map w).sum = es.length) : ∀ e ∈ es,w e = 1 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have one := upper e List.mem_cons_self
    have tailUpper : ∀ t ∈ es,w t ≤ 1 := fun t h => upper t (List.mem_cons_of_mem e h)
    have tailBound := upper_sum tailUpper
    simp only [List.length_cons,List.map_cons,List.sum_cons] at exactSum
    intro edge used
    rcases List.mem_cons.mp used with rfl | later
    · omega
    · exact ih tailUpper (by omega) edge later

private theorem positive_iff {a : Assignment} {e : Edge} :
    (row true e).eval a = true ↔ 1 ≤ weight a e := by
  cases h : a e.1 <;> cases k : a e.2 <;> simp [row,Clause.eval_cons,Literal.eval,weight,h,k]

private theorem negative_iff {a : Assignment} {e : Edge} :
    (row false e).eval a = true ↔ weight a e ≤ 1 := by
  cases h : a e.1 <;> cases k : a e.2 <;> simp [row,Clause.eval_cons,Literal.eval,weight,h,k]

theorem tight {p : Bank} (balanced : Closed p) {a : Assignment}
    (model : (clauses p).eval a = true) : ∀ e ∈ p.1 ++ p.2,weight a e = 1 := by
  have sizes := balanced.length_eq
  rw [endpoints_length,endpoints_length] at sizes
  have values := (balanced.map (fun v => (a v).toNat)).sum_eq
  rw [← weight_total,← weight_total] at values
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
  have lo (e : Edge) (h : e ∈ p.1) : 1 ≤ weight a e :=
    positive_iff.mp ((CNF.eval_eq_true_iff ..).mp pos _ (List.mem_map_of_mem h))
  have hi (e : Edge) (h : e ∈ p.2) : weight a e ≤ 1 :=
    negative_iff.mp ((CNF.eval_eq_true_iff ..).mp neg _ (List.mem_map_of_mem h))
  have min := lower_sum lo
  have max := upper_sum hi
  intro e used
  rcases List.mem_append.mp used with left | right
  · exact tight_lower lo (by omega) e left
  · exact tight_upper hi (by omega) e right

theorem equation_exact (a : Assignment) (e : Edge) :
    (equation e).Holds a ↔ a e.1 ≠ a e.2 := by
  cases h : a e.1 <;> cases k : a e.2 <;>
    simp [equation,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,h,k]

private theorem weight_one_iff (a : Assignment) (e : Edge) :
    weight a e = 1 ↔ (equation e).Holds a := by
  rw [equation_exact]
  cases h : a e.1 <;> cases k : a e.2 <;> simp [weight,h,k]

theorem parity_exact {p : Bank} (balanced : Closed p) (a : Assignment) :
    (parity p).Holds a ↔ (clauses p).eval a = true := by
  constructor
  · intro checks
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases List.mem_append.mp used with yes | no
    · obtain ⟨e,h,rfl⟩ := List.mem_map.mp yes
      have one := (weight_one_iff a e).mpr (checks _ (List.mem_map_of_mem (List.mem_append_left _ h)))
      exact positive_iff.mpr (by omega)
    · obtain ⟨e,h,rfl⟩ := List.mem_map.mp no
      have one := (weight_one_iff a e).mpr (checks _ (List.mem_map_of_mem (List.mem_append_right _ h)))
      exact negative_iff.mpr (by omega)
  · intro model E inChart
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp inChart
    exact (weight_one_iff a e).mp (tight balanced model e h)

def Adjacent (p : Bank) (u v : Nat) : Prop :=
  (u,v) ∈ p.1 ++ p.2 ∨ (v,u) ∈ p.1 ++ p.2

abbrev Connected (p : Bank) := Relation.ReflTransGen (Adjacent p)

private theorem adjacent_ne {p : Bank} {a : Assignment} (model : (parity p).Holds a)
    {u v : Nat} (edge : Adjacent p u v) : a u ≠ a v := by
  rcases edge with forward | backwards
  · exact (equation_exact a (u,v)).mp (model _ (List.mem_map_of_mem forward))
  · exact Ne.symm ((equation_exact a (v,u)).mp (model _ (List.mem_map_of_mem backwards)))

theorem phase_determined {p : Bank} {a b : Assignment} {u v : Nat}
    (one : (parity p).Holds a) (two : (parity p).Holds b)
    (path : Connected p u v) (root : a u = b u) : a v = b v := by
  induction path with
  | refl => exact root
  | tail _ edge ih =>
    have la := adjacent_ne one edge
    have lb := adjacent_ne two edge
    rw [ih] at la
    have sameOpposite {x y z : Bool} (ay : x ≠ y) (az : x ≠ z) : y = z := by
      cases x <;> cases y <;> cases z <;> simp_all
    exact sameOpposite la lb

noncomputable def flipComponent (p : Bank) (u : Nat) (a : Assignment) : Assignment := by
  classical
  exact fun v => if Connected p u v then !a v else a v

theorem phase_flip {p : Bank} {a : Assignment} (model : (parity p).Holds a) (u : Nat) :
    (parity p).Holds (flipComponent p u a) ∧ flipComponent p u a u = !a u := by
  classical
  refine ⟨?_,by simp [flipComponent,Relation.ReflTransGen.refl]⟩
  intro E used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  have edge : Adjacent p e.1 e.2 := Or.inl he
  have back : Adjacent p e.2 e.1 := Or.inr he
  have val := adjacent_ne model edge
  apply (equation_exact _ _).mpr
  by_cases h : Connected p u e.1
  · have k := h.tail edge
    simpa [flipComponent,h,k] using val
  · have k : ¬ Connected p u e.2 := fun q => h (q.tail back)
    simpa [flipComponent,h,k] using val

theorem trim_sublist (p : Bank) : (trim p).1.Sublist p.1 ∧ (trim p).2.Sublist p.2 :=
  ⟨List.filter_sublist,List.filter_sublist⟩

theorem iterate_sublist (p : Bank) (i : Nat) :
    (trim^[i] p).1.Sublist p.1 ∧ (trim^[i] p).2.Sublist p.2 := by
  induction i with
  | zero => exact ⟨.refl _, .refl _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(trim_sublist _).1.trans ih.1,(trim_sublist _).2.trans ih.2⟩

theorem close_fixed (p : Bank) : trim (close p) = close p := by
  have decreases {s : Bank} (change_ : trim s ≠ s) :
      (trim s).1.length + (trim s).2.length < s.1.length + s.2.length := by
    have pos := (trim_sublist s).1
    have neg := (trim_sublist s).2
    have lp := pos.length_le
    have ln := neg.length_le
    by_contra! notDrop
    apply change_
    exact Prod.ext (pos.eq_of_length (by omega)) (neg.eq_of_length (by omega))
  have bounded (i : Nat) (s : Bank) (room : s.1.length+s.2.length ≤ i) :
      trim (trim^[i] s) = trim^[i] s := by
    induction i generalizing s with
    | zero =>
      change trim s = s
      by_contra different
      have drop := decreases different
      omega
    | succ i ih =>
      by_cases fixed : trim s = s
      · simpa only [Function.iterate_fixed fixed] using fixed
      · rw [Function.iterate_succ_apply]
        exact ih (trim s) (by have drop := decreases fixed; omega)
  exact bounded _ _ le_rfl

private theorem present_endpoint {es : Edges} {v : Nat} (used : v ∈ endpoints es) :
    ∃ e ∈ es,v = e.1 ∨ v = e.2 := by
  simpa only [endpoints,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] using used

private theorem root_endpoint {es : Edges} {e : Edge} (h : e ∈ es) :
    e.1 ∈ endpoints es ∧ e.2 ∈ endpoints es :=
  ⟨List.mem_flatMap.mpr ⟨e,h,by simp⟩,List.mem_flatMap.mpr ⟨e,h,by simp⟩⟩

theorem fixed_closed {p : Bank} (fixed : trim p = p) : Closed p := by
  apply List.perm_iff_count.mpr
  intro v
  have positive (h : v ∈ endpoints p.1) :
      (endpoints p.1).count v = (endpoints p.2).count v := by
    obtain ⟨e,seen,loc⟩ := present_endpoint h
    have kept : e ∈ (trim p).1 := fixed.symm ▸ seen
    have both := Bool.and_eq_true_iff.mp (List.mem_filter.mp kept).2
    rcases loc with rfl | rfl
    · exact beq_iff_eq.mp both.1
    · exact beq_iff_eq.mp both.2
  have negative (h : v ∈ endpoints p.2) :
      (endpoints p.1).count v = (endpoints p.2).count v := by
    obtain ⟨e,seen,loc⟩ := present_endpoint h
    have kept : e ∈ (trim p).2 := fixed.symm ▸ seen
    have both := Bool.and_eq_true_iff.mp (List.mem_filter.mp kept).2
    rcases loc with rfl | rfl
    · exact beq_iff_eq.mp both.1
    · exact beq_iff_eq.mp both.2
  by_cases one : v ∈ endpoints p.1
  · exact positive one
  by_cases two : v ∈ endpoints p.2
  · exact negative two
  · simp [List.count_eq_zero_of_not_mem one,List.count_eq_zero_of_not_mem two]

theorem close_closed (p : Bank) : Closed (close p) := fixed_closed (close_fixed p)

private theorem endpoints_mono {es fs : Edges} (inside : es ⊆ fs) : endpoints es ⊆ endpoints fs := by
  intro v hv
  obtain ⟨e,used,on⟩ := List.mem_flatMap.mp hv
  exact List.mem_flatMap.mpr ⟨e,inside used,on⟩

private theorem endpoints_sublist {es fs : Edges} (inside : es.Sublist fs) :
    (endpoints es).Sublist (endpoints fs) :=
  inside.flatMap _

private theorem capacity_mono {p q : Bank} (capacity : capacityOne q)
    (inside : p.1.Sublist q.1 ∧ p.2.Sublist q.2) : capacityOne p := fun v =>
  ⟨((endpoints_sublist inside.1).count_le v).trans (capacity v).1,
    ((endpoints_sublist inside.2).count_le v).trans (capacity v).2⟩

theorem retain_balanced {p factor : Bank} (capacity : capacityOne p) (balanced : Closed factor)
    (inside : factor.1 ⊆ p.1 ∧ factor.2 ⊆ p.2) (i : Nat) :
    factor.1 ⊆ (trim^[i] p).1 ∧ factor.2 ⊆ (trim^[i] p).2 := by
  induction i with
  | zero => exact inside
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let s := trim^[i] p
    have bound := capacity_mono capacity (iterate_sublist p i)
    have agree (v : Nat) (left : v ∈ endpoints factor.1) : sameDegree (degrees s) v = true := by
      have hx := List.count_pos_iff.mpr (endpoints_mono ih.1 left)
      have hy := List.count_pos_iff.mpr (endpoints_mono ih.2 (balanced.mem_iff.mp left))
      obtain ⟨maxPos,maxNeg⟩ := bound v
      change 0 < (endpoints s.1).count v at hx
      change 0 < (endpoints s.2).count v at hy
      change (endpoints s.1).count v ≤ 1 at maxPos
      change (endpoints s.2).count v ≤ 1 at maxNeg
      apply beq_iff_eq.mpr
      change (endpoints s.1).count v = (endpoints s.2).count v
      omega
    constructor
    · intro e he
      have ep := root_endpoint he
      exact List.mem_filter.mpr ⟨ih.1 he,Bool.and_eq_true_iff.mpr ⟨agree _ ep.1,agree _ ep.2⟩⟩
    · intro e he
      have ep := root_endpoint he
      exact List.mem_filter.mpr ⟨ih.2 he,Bool.and_eq_true_iff.mpr
        ⟨agree _ (balanced.mem_iff.mpr ep.1),agree _ (balanced.mem_iff.mpr ep.2)⟩⟩

end CanonicalResidual.OppositeBinaryBalance
