import ResidualScopeQuadraticMomentsLocalBarrier

/-! Explicit free-coordinate bases of the quadratic hulls of the three local patterns. -/
namespace CanonicalResidual.NAE.QuadraticMoments.BlockBasis

abbrev Column (n : Nat) := Fin n × Fin n
abbrev Triple (n : Nat) := Fin n × Fin n × Fin n

def pattern {n : Nat} (rows : List (Triple n)) : Finset (Finset (Fin n)) :=
  (rows.map (fun (x,y,z) => {x,y,z})).toFinset

def oneTriples : List (Triple 3) := [(0,1,2)]
def sharedTriples : List (Triple 5) := [(0,1,2),(0,3,4)]
def separateTriples : List (Triple 6) := [(0,1,2),(3,4,5)]

def view {n : Nat} (w : Nat) (p : Column n) : Bool := w.testBit p.1.val && w.testBit p.2.val

def mix {n : Nat} (ws : List Nat) (p : Column n) : Bool := (ws.map (fun w => view w p)).sum

def charge (ws : List Nat) : Bool := (ws.map (fun _ => true)).sum

def Legal {n : Nat} (rows : List (Triple n)) (w : Nat) : Prop :=
  ∀ t ∈ rows, SharedSelectors.threeMixed (w.testBit t.1.val) (w.testBit t.2.1.val) (w.testBit t.2.2.val) = true

instance {n : Nat} (rows : List (Triple n)) (w : Nat) : Decidable (Legal rows w) := by
  unfold Legal
  infer_instance

def free {n : Nat} (rows : List (Triple n)) : Finset (Column n) :=
  Finset.univ.filter (fun p => p.1 ≤ p.2 ∧ p ∉ rows.map Prod.snd)

def otherColumns {n : Nat} (t : Triple n) : List (Column n) :=
  [(t.1,t.1),(t.2.1,t.2.1),(t.2.2,t.2.2),(t.1,t.2.1),(t.1,t.2.2)]

def checksum {n : Nat} (m : Column n → Bool) (t : Triple n) : Bool :=
  ((otherColumns t).map m).sum + m (t.2.1,t.2.2)

private def Delta {n : Nat} (rows : List (Triple n)) (p : Column n) (ws : List Nat) : Prop :=
  charge ws = false ∧ (∀ w ∈ ws, Legal rows w) ∧ ∀ q ∈ free rows, mix ws q = decide (q = p)

private instance {n : Nat} (rows : List (Triple n)) (p : Column n) (ws : List Nat) :
    Decidable (Delta rows p ws) := by unfold Delta; infer_instance

private def Basis {n : Nat} (rows : List (Triple n)) (seed : Nat)
    (directions : List (Column n × List Nat)) : Prop :=
  Legal rows seed ∧
    (∀ t ∈ rows, ∀ p ∈ otherColumns t, p ∈ free rows) ∧
    ∀ p ∈ free rows, Delta rows p ((directions.lookup p).getD [])

private instance {n : Nat} (rows : List (Triple n)) (seed : Nat) (ds : List (Column n × List Nat)) :
    Decidable (Basis rows seed ds) := by unfold Basis; infer_instance

private def oneDeltas : List (Column 3 × List Nat) :=
  [((0,0),[1,2,4,6]),
   ((0,1),[1,3,4,6]),
   ((0,2),[1,2,5,6]),
   ((1,1),[4,6]),
   ((2,2),[2,6])]

private theorem one_basis : Basis oneTriples 1 oneDeltas := by decide +kernel

private def sharedDeltas : List (Column 5 × List Nat) :=
  [((0,0),[3,9,10,11,12,14,18,26]),
   ((0,1),[9,11,12,14]),
   ((0,2),[9,10,13,14]),
   ((0,3),[3,11,18,26]),
   ((0,4),[3,10,19,26]),
   ((1,1),[1,3,9,11,12,14]),
   ((1,3),[1,3,9,11]),
   ((1,4),[1,3,17,19]),
   ((2,2),[1,5,9,10,13,14]),
   ((2,3),[1,5,9,13]),
   ((2,4),[1,5,10,11,12,13,17,18,19,20]),
   ((3,3),[1,3,9,11,18,26]),
   ((4,4),[1,3,10,17,19,26])]

private theorem shared_basis : Basis sharedTriples 1 sharedDeltas := by decide +kernel

private def separateDeltas : List (Column 6 × List Nat) :=
  [((0,0),[9,10,12,14,18,19,26,27]),
   ((0,1),[9,11,12,14]),
   ((0,2),[9,10,13,14]),
   ((0,3),[18,19,26,27]),
   ((0,4),[10,11,26,27]),
   ((0,5),[10,11,18,19,26,27,34,35]),
   ((1,1),[12,14,17,19,25,27]),
   ((1,3),[17,19,25,27]),
   ((1,4),[9,11,25,27]),
   ((1,5),[9,11,17,19,25,27,33,35]),
   ((2,2),[10,14,17,18,19,20,25,26,27,28]),
   ((2,3),[17,18,19,20,25,26,27,28]),
   ((2,4),[9,10,11,12,25,26,27,28]),
   ((2,5),[9,10,11,12,17,18,19,20,25,26,27,28,33,34,35,36]),
   ((3,3),[9,17,18,19,26,27,33,49]),
   ((3,4),[9,25,33,49]),
   ((3,5),[9,17,41,49]),
   ((4,4),[10,11,26,27,33,49]),
   ((5,5),[10,11,17,18,19,26,27,34,35,49])]

private theorem separate_basis : Basis separateTriples 9 separateDeltas := by decide +kernel

private theorem charge_append (as bs : List Nat) : charge (as ++ bs) = charge as + charge bs :=
  by simp only [charge,List.map_append,List.sum_append]

private theorem mix_append {n : Nat} (as bs : List Nat) (p : Column n) :
    mix (as ++ bs) p = mix as p + mix bs p := by simp [mix]

private theorem interpolate {n : Nat} {rows : List (Triple n)} {seed : Nat} {ds : List (Column n × List Nat)}
    (basis : Basis rows seed ds) (target : Column n → Bool) :
    ∃ ws, charge ws = true ∧ (∀ w ∈ ws, Legal rows w) ∧ ∀ p ∈ free rows, mix ws p = target p := by
  classical
  have along (s : Finset (Column n)) (sub : s ⊆ free rows) :
      ∃ ws, charge ws = true ∧ (∀ w ∈ ws, Legal rows w) ∧ ∀ p ∈ s, mix ws p = target p := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[seed],rfl,by simpa using basis.1,by simp⟩
    | @insert p s fresh ih =>
      obtain ⟨ws,odd,legal,exact_⟩ := ih (fun q hq => sub (Finset.mem_insert_of_mem hq))
      by_cases correct : mix ws p = target p
      · exact ⟨ws,odd,legal,fun q hq => (Finset.mem_insert.mp hq).elim
          (fun eq => eq.symm ▸ correct) (exact_ q)⟩
      · let extra := (ds.lookup p).getD []
        obtain ⟨even,alsoLegal,unit⟩ := basis.2.2 p (sub (Finset.mem_insert_self p s))
        change charge extra = false at even
        refine ⟨ws ++ extra,by rw [charge_append,odd,even]; decide,?_,?_⟩
        · intro w hw
          exact (List.mem_append.mp hw).elim (legal w) (alsoLegal w)
        · intro q hq
          rw [mix_append,unit q (sub hq)]
          rcases Finset.mem_insert.mp hq with rfl | h
          · cases current : mix ws q <;> cases wanted : target q <;> simp_all <;> decide
          · have ne : q ≠ p := fun eq => fresh (eq ▸ h)
            simp [ne,exact_ q h,← Bool.zero_eq_false]
  exact along _ (fun _ h => h)

private theorem legal_check {n : Nat} {rows : List (Triple n)} {w : Nat} {t : Triple n}
    (legal : Legal rows w) (used : t ∈ rows) : checksum (view w) t = true := by
  obtain ⟨x,y,z⟩ := t
  have mixed := legal _ used
  cases hx : w.testBit x.val <;> cases hy : w.testBit y.val <;> cases hz : w.testBit z.val <;>
    simp [SharedSelectors.threeMixed,checksum,otherColumns,view,hx,hy,hz] at mixed ⊢ <;> decide

private theorem checksum_sum {n : Nat} {rows : List (Triple n)} {t : Triple n} (used : t ∈ rows)
    {ws : List Nat} (legal : ∀ w ∈ ws, Legal rows w) : checksum (mix ws) t = charge ws := by
  obtain ⟨x,y,z⟩ := t
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have head := legal_check (legal _ List.mem_cons_self) used
    have tail := ih (fun v hv => legal v (List.mem_cons_of_mem _ hv))
    simp only [checksum,otherColumns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at head tail ⊢
    change _ = true + charge ws
    rw [← head,← tail]
    simp only [mix,List.map_cons,List.sum_cons]
    abel

private theorem span {n : Nat} {rows : List (Triple n)} {seed : Nat} {ds : List (Column n × List Nat)}
    (basis : Basis rows seed ds) (target : Column n → Bool)
    (symm : ∀ x y, target (x,y) = target (y,x)) (model : ∀ t ∈ rows, checksum target t = true) :
    ∃ ws, charge ws = true ∧ (∀ w ∈ ws, Legal rows w) ∧ ∀ p, mix ws p = target p := by
  obtain ⟨ws,odd,legal,onFree⟩ := interpolate basis target
  have sorted (p : Column n) (forward : p.1 ≤ p.2) : mix ws p = target p := by
    by_cases found : p ∈ free rows
    · exact onFree p found
    · have pivot : p ∈ rows.map Prod.snd := by
        by_contra absent
        exact found (Finset.mem_filter.mpr ⟨Finset.mem_univ _,forward,absent⟩)
      obtain ⟨t,used,rfl⟩ := List.mem_map.mp pivot
      have same : (List.map (mix ws) (otherColumns t)).sum = (List.map target (otherColumns t)).sum :=
        congrArg List.sum (List.map_congr_left (fun k hk => onFree k (basis.2.1 t used k hk)))
      have eq := checksum_sum used legal
      rw [odd] at eq
      have other := model _ used
      unfold checksum at eq other
      rw [same,← other] at eq
      exact add_left_cancel eq
  refine ⟨ws,odd,legal,fun (x,y) => ?_⟩
  by_cases front : x ≤ y
  · exact sorted (x,y) front
  · have exchange : mix ws (x,y) = mix ws (y,x) := by simp only [mix,view,Bool.and_comm]
    rw [exchange,sorted (y,x) (le_of_not_ge front),symm x y]

theorem span_one (target : Column 3 → Bool) (symm : ∀ x y, target (x,y) = target (y,x))
    (model : ∀ t ∈ oneTriples, checksum target t = true) :
    ∃ ws, charge ws = true ∧ (∀ w ∈ ws, Legal oneTriples w) ∧ ∀ p, mix ws p = target p :=
  span one_basis target symm model

theorem span_shared (target : Column 5 → Bool) (symm : ∀ x y, target (x,y) = target (y,x))
    (model : ∀ t ∈ sharedTriples, checksum target t = true) :
    ∃ ws, charge ws = true ∧ (∀ w ∈ ws, Legal sharedTriples w) ∧ ∀ p, mix ws p = target p :=
  span shared_basis target symm model

theorem span_separate (target : Column 6 → Bool) (symm : ∀ x y, target (x,y) = target (y,x))
    (model : ∀ t ∈ separateTriples, checksum target t = true) :
    ∃ ws, charge ws = true ∧ (∀ w ∈ ws, Legal separateTriples w) ∧ ∀ p, mix ws p = target p :=
  span separate_basis target symm model

end CanonicalResidual.NAE.QuadraticMoments.BlockBasis
