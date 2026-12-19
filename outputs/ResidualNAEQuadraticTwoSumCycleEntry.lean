import ResidualNAEQuadraticTwoSumCycleEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

open TernaryProfile (Spin)
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

set_option maxHeartbeats 1650000

abbrev Plan := List (List Key)

def apartCheck (es : List Coupling) (l : Layout) (p q : List Key) : Bool :=
  p.all fun x => q.all fun y => bias es x y == rate l x y

def Separated (es : List Coupling) (l : Layout) (cs : Plan) : Prop :=
  cs.Pairwise fun p q => ∀ x ∈ p, ∀ y ∈ q, bias es x y = rate l x y

def separationCheck (es : List Coupling) (l : Layout) (cs : Plan) : Bool :=
  (pairs cs).all fun pq => apartCheck es l pq.1 pq.2

private theorem separation_iff (es : List Coupling) (l : Layout) (cs : Plan) :
    separationCheck es l cs = true ↔ Separated es l cs := by
  induction cs with
  | nil => simp [separationCheck,Separated,pairs,tails]
  | cons p cs ih =>
    have eq : separationCheck es l (p::cs) = ((cs.all (apartCheck es l p)) && separationCheck es l cs) := by
      simp only [separationCheck,pairs_cons,List.all_append,List.all_map,Function.comp_def]
    rw [eq,Bool.and_eq_true_iff,ih]
    unfold Separated
    rw [List.pairwise_cons]
    simp [apartCheck,List.all_eq_true,beq_iff_eq]

def check (es : List Coupling) (l : Layout) (cs : Plan) : Bool :=
  cs.all (componentCheck es l) && separationCheck es l cs

def localSum (es : List Coupling) (l : Layout) (cs : Plan) (z : Key → Spin) : Int :=
  (cs.map fun p => value es l p z).sum

private theorem total_append (l : Layout) (z : Key → Spin) (xs ys : List Key) :
    totals l z (xs++ys) = add (totals l z xs) (totals l z ys) := by
  simp only [totals,add,List.map_append,List.sum_append]

private theorem totals_congr {l : Layout} {ps : List Key} {x y : Key → Spin}
    (eq : ∀ p ∈ ps, x p = y p) : totals l x ps = totals l y ps := by
  unfold totals
  apply Prod.ext
  · exact congrArg List.sum (List.map_congr_left (fun p h => by rw [eq p h]))
  · exact congrArg List.sum (List.map_congr_left (fun p h => by rw [eq p h]))

private theorem local_congr {es : List Coupling} {l : Layout} {cs : Plan} {x y : Key → Spin}
    (eq : ∀ p ∈ cs.flatten, x p = y p) : localSum es l cs x = localSum es l cs y :=
  congrArg List.sum (List.map_congr_left (fun ps hp =>
    value_congr (fun p h => eq p (List.mem_flatten.mpr ⟨ps,hp,h⟩))))

theorem local_sum_split {es : List Coupling} {l : Layout} {cs : Plan}
    (sep : Separated es l cs) (fit : ∀ p ∈ cs, ComponentFits es l p) (z : Key → Spin) :
    localSum es l cs z = diagonalCost es l z cs.flatten + pairSum (correction es l z) cs.flatten := by
  induction cs with
  | nil => simp [localSum,diagonalCost,pairSum,pairs,tails]
  | cons p cs ih =>
    obtain ⟨outer,inner⟩ := List.pairwise_cons.mp sep
    have zero : (p.map fun x => (cs.flatten.map (correction es l z x)).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro w hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      apply List.sum_eq_zero
      intro w hw
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
      obtain ⟨q,hq,here⟩ := List.mem_flatten.mp hy
      simp [correction,outer q hq x hx y here]
    change value es l p z + localSum es l cs z =
      diagonalCost es l z (p++cs.flatten) + pairSum (correction es l z) (p++cs.flatten)
    rw [component_value (fit p List.mem_cons_self),ih inner (fun q hq => fit q (List.mem_cons_of_mem _ hq)),
      pair_append,zero]
    simp only [diagonalCost,List.map_append,List.sum_append]
    ring

def menus (es : List Coupling) (l : Layout) (cs : Plan) : List BoundedMenu :=
  cs.map fun p => (p.length,offers es l p)

private theorem bound_menus (es : List Coupling) (l : Layout) (cs : Plan) :
    Valid (menus es l cs) := by
  intro m hm o ho
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
  simpa only [offers,sites_length] using menu_box ho

private theorem menus_budget (es : List Coupling) (l : Layout) (cs : Plan) :
    budget (menus es l cs) = cs.flatten.length := by
  simp [budget,menus,List.length_flatten,List.map_map,Function.comp_def]

private theorem select_realized {es : List Coupling} {l : Layout} {cs : Plan} {u : Coord} {v : Int}
    (nd : cs.flatten.Nodup) (h : Select ((menus es l cs).map Prod.snd) u v) :
    ∃ z, totals l z cs.flatten = u ∧ localSum es l cs z = v := by
  induction cs generalizing u v with
  | nil => cases h; exact ⟨fun _ => 0,rfl,rfl⟩
  | cons p cs ih =>
    have groups := List.nodup_append'.mp (show (p++cs.flatten).Nodup from nd)
    cases h with
    | @cons _ _ o u v first rest =>
      obtain ⟨x,xMove,xCost⟩ := offers_attained groups.1 first
      obtain ⟨y,yMove,yCost⟩ := ih groups.2.1 rest
      let z (a : Key) := if a ∈ p then x a else y a
      have onFirst (a : Key) (ha : a ∈ p) : z a = x a := by simp [z,ha]
      have onRest (a : Key) (ha : a ∈ cs.flatten) : z a = y a := by
        have apart : a ∉ p := fun eq => List.disjoint_left.mp groups.2.2 eq ha
        simp [z,apart]
      refine ⟨z,?_,?_⟩
      · change totals l z (p++cs.flatten) = _
        rw [total_append,totals_congr onFirst,totals_congr onRest,xMove,yMove]
      · change value es l p z + localSum es l cs z = _
        rw [value_congr onFirst,local_congr onRest,xCost,yCost]

private theorem select_dominates (es : List Coupling) (l : Layout) (cs : Plan) (z : Key → Spin) :
    ∃ v, Select ((menus es l cs).map Prod.snd) (totals l z cs.flatten) v ∧ v ≤ localSum es l cs z := by
  induction cs with
  | nil => exact ⟨0,.nil,le_rfl⟩
  | cons p cs ih =>
    obtain ⟨w,h,le⟩ := ih
    obtain ⟨v,hv,price⟩ := offers_dominates es l p z
    refine ⟨v+w,?_,?_⟩
    · change Select ((offers es l p)::(menus es l cs).map Prod.snd) (totals l z (p++cs.flatten)) _
      rw [total_append]
      exact .cons hv h
    · exact add_le_add price le

def compiled (es : List Coupling) (l : Layout) (cs : Plan) : Profile :=
  table (grid cs.flatten.length) ((menus es l cs).map Prod.snd)

def reaches (es : List Coupling) (l : Layout) (cs : Plan) (t : Int) : Bool :=
  (compiled es l cs).any fun row => row.2.elim false (fun p => decide (core l row.1+p ≤ t))

theorem compiled_rows (es : List Coupling) (l : Layout) (cs : Plan) :
    (compiled es l cs).length ≤ (2*cs.flatten.length+1)^2 := by
  have ct := table_rows (grid cs.flatten.length) ((menus es l cs).map Prod.snd)
  rw [grid_size] at ct
  exact ct.trans (max_le (Nat.succ_le_of_lt (by positivity)) le_rfl)

theorem reaches_iff {es : List Coupling} {l : Layout} {cs : Plan} (nd : cs.flatten.Nodup) (t : Int) :
    reaches es l cs t = true ↔ ∃ z, core l (totals l z cs.flatten)+localSum es l cs z ≤ t := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,seen,bound⟩ := List.any_eq_true.mp h
    cases v with
    | none => cases bound
    | some v =>
      obtain ⟨z,key,cost⟩ := select_realized nd (TwoSum.table_attained (table_row_lookup seen))
      exact ⟨z,by rw [key,cost]; exact of_decide_eq_true bound⟩
  · rintro ⟨z,h⟩
    obtain ⟨v,chosen,le⟩ := select_dominates es l cs z
    obtain ⟨low,hit,price⟩ := table_dominates chosen (bound_menus es l cs) (le_of_eq (menus_budget es l cs))
    have total : core l (totals l z cs.flatten)+low ≤ t := by omega
    exact List.any_eq_true.mpr ⟨(totals l z cs.flatten,some low),lookup_some hit,decide_eq_true total⟩

private theorem sum_as_energy {es : List Coupling} {l : Layout} {cs : Plan} (sep : Separated es l cs)
    (fit : ∀ p ∈ cs, ComponentFits es l p) (z : Key → Spin) (a : Nat → Bool)
    (read : ∀ p ∈ cs.flatten, TernaryProfile.signed (z p) = difference a p) :
    core l (totals l z cs.flatten)+localSum es l cs z = defectEnergy es cs.flatten a := by
  rw [local_sum_split sep fit,energy_parts]
  unfold defectEnergy pairSum
  have unary : (cs.flatten.map fun p => penalty es p*(TernaryProfile.signed (z p))^2) =
      cs.flatten.map (fun p => -2*lock es p*(difference a p)^2) :=
    List.map_congr_left (fun p hp => by rw [read p hp]; rfl)
  have bond : ((pairs cs.flatten).map fun pq => 2*bias es pq.1 pq.2*TernaryProfile.signed (z pq.1)*TernaryProfile.signed (z pq.2)) =
      (pairs cs.flatten).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2) :=
    List.map_congr_left (fun pq hp => by rw [read _ (pair_members hp).1,read _ (pair_members hp).2])
  rw [unary,bond]

theorem reaches_exact {es : List Coupling} {l : Layout} {cs : Plan}
    (nd : (endpoints cs.flatten).Nodup) (sep : Separated es l cs)
    (fit : ∀ p ∈ cs, ComponentFits es l p) (t : Int) :
    reaches es l cs t = true ↔ ∃ a, defectEnergy es cs.flatten a ≤ t := by
  rw [reaches_iff (roster_nodup nd)]
  constructor
  · rintro ⟨z,h⟩
    let jobs := cs.flatten.map fun p => (p,z p)
    have clean : (endpoints (jobs.map Prod.fst)).Nodup := by
      simpa [jobs,List.map_map,Function.comp_def] using nd
    let witness := ExceptionSet.Joint.override jobs (fun _ => false)
    have read (p : Key) (hp : p ∈ cs.flatten) : TernaryProfile.signed (z p) = difference witness p :=
      (ExceptionSet.Joint.override_read clean (List.mem_map_of_mem hp) _).symm
    exact ⟨witness,(sum_as_energy sep fit z witness read) ▸ h⟩
  · rintro ⟨a,h⟩
    let z := fun p => TernaryProfile.toSpin (difference a p)
    have read (p : Key) (_ : p ∈ cs.flatten) : TernaryProfile.signed (z p) = difference a p := by
      rcases difference_values a p with eq | eq | eq <;> norm_num [z,TernaryProfile.toSpin,TernaryProfile.signed,eq]
    exact ⟨z,by rwa [sum_as_energy sep fit z a read]⟩

def decidePlan (es : List Coupling) (l : Layout) (cs : Plan) (t : Int) : Option Bool :=
  if check es l cs then some (reaches es l cs t) else none

theorem decide_plan_exact {es : List Coupling} {l : Layout} {cs : Plan} {t : Int} {out : Bool}
    (nd : (endpoints cs.flatten).Nodup) (h : decidePlan es l cs t = some out) :
    out = true ↔ ∃ a, defectEnergy es cs.flatten a ≤ t := by
  unfold decidePlan at h
  split at h
  next ok =>
    obtain rfl := Option.some.inj h
    obtain ⟨fit,sep⟩ := Bool.and_eq_true_iff.mp ok
    exact reaches_exact nd ((separation_iff es l cs).mp sep)
      (fun p hp => (component_check_iff es l p).mp (List.all_eq_true.mp fit p hp)) t
  next => cases h

def recognizePlan (l : Layout) (cs : Plan) (e : Energy) : Option Energy :=
  let c := Budget.normalize e
  if decidePlan c.2 l cs (-1) == some false then validateWith (fun _ _ => true) c cs.flatten else none

theorem recognize_plan_exact {l : Layout} {cs : Plan} {e q : Energy}
    (h : recognizePlan l cs e = some q) : Feasible q ↔ Feasible e := by
  let c := Budget.normalize e
  let guard (es : List Coupling) (_ : List Key) : Bool := decidePlan es l cs (-1) == some false
  have asCheck : recognizePlan l cs e = validateWith guard c cs.flatten := by
    dsimp only [recognizePlan]
    change (if guard c.2 cs.flatten then validateWith (fun _ _ => true) c cs.flatten else none) = _
    by_cases valid : guard c.2 cs.flatten = true <;> simp [validateWith,valid]
  rw [asCheck] at h
  have exact := validate_with_exact (check := guard) (ps := cs.flatten) (e := c) (q := q)
    (fun nd safe a => by
      have no := (decide_plan_exact nd (beq_iff_eq.mp safe)).mpr
      by_contra bad
      exact Bool.false_ne_true (no ⟨a,by omega⟩))
    (Fixed.normalize_canonical e) h
  exact exact.trans (Budget.normalize_feasible e)

#print axioms local_sum_split
#print axioms compiled_rows
#print axioms reaches_exact
#print axioms decide_plan_exact
#print axioms recognize_plan_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle
