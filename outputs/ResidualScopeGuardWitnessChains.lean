import ResidualScopeGuardWitnessBatch

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Chains

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.BinarySubstitution (Bridge)
open Function

set_option maxHeartbeats 1000000

def internal (f : CNF Nat) (v : Nat) (b : Bridge) : Bool :=
  (b.1 == (v,false)) && (b.2.2 || !BinarySubstitution.valid f b.swap || decide (v < b.2.1)) &&
    BinarySubstitution.valid f b

def choose (p : List Nat) (f : CNF Nat) (v : Nat) : Option Rule :=
  (chooseRule p f v).orElse fun _ =>
    ((BinarySubstitution.candidates f).find? (internal f v)).map (fun b => some b.2)

def register (p : List Nat) (rule : Nat → Option Rule) : Table := p.map (fun v => (v,rule v))

def raw (f : CNF Nat) : Table := let p := pool f; register p (choose p f)

def next (t : Table) (v : Nat) : Nat :=
  match lookup t v with
  | some (some (w,true)) => w
  | _ => v

def leaf (t : Table) (v : Nat) : Rule :=
  match lookup t v with
  | none => some (v,true)
  | some (some (w,false)) => some (w,false)
  | _ => none

def resolve (t : Table) (fuel v : Nat) : Rule := leaf t ((next t)^[fuel] v)

def settled (t : Table) (fuel v : Nat) : Option Rule :=
  (lookup t v).map (fun _ => resolve t fuel v)

def flatten (p : List Nat) (t : Table) (fuel : Nat) : Table := register p (settled t fuel)

def table (f : CNF Nat) : Table := flatten (pool f) (raw f) f.distinctVars.length

def contract (f : CNF Nat) : CNF Nat := rewrite (table f) f

theorem lookup_register (p : List Nat) (rule : Nat → Option Rule) (v : Nat) :
    lookup (register p rule) v = if v ∈ p then rule v else none := by
  induction p with
  | nil => simp [register,lookup]
  | cons w p ih =>
    by_cases eq : w = v
    · subst w
      simp [register,lookup]
    · simpa [register,lookup,List.find?_cons,eq,Ne.symm eq] using ih

private theorem internal_iff {f : CNF Nat} {v : Nat} {b : Bridge} :
    internal f v b = true ↔ b.1 = (v,false) ∧
      (b.2.2 = true ∨ BinarySubstitution.valid f b.swap = false ∨ v < b.2.1) ∧
      BinarySubstitution.valid f b = true := by
  simp [internal,Bool.and_eq_true,Bool.or_eq_true,and_assoc,or_assoc]

theorem raw_pure {f : CNF Nat} {v : Nat} (h : lookup (raw f) v = some none) : purePos f v = true := by
  rw [raw,lookup_register] at h
  by_cases member : v ∈ pool f
  · rw [ite_eq_left member,choose] at h
    cases old : chooseRule (pool f) f v with
    | some rule =>
      have eq : rule = none := by simpa [old] using h
      subst rule
      unfold chooseRule at old
      split at old
      · assumption
      · rename_i no
        cases search : (BinarySubstitution.candidates f).find? (suitable (pool f) f v) <;> simp [search] at old
    | none =>
      cases search : (BinarySubstitution.candidates f).find? (internal f v) <;> simp [old,search] at h
  · simp [member] at h

private theorem raw_selected {f : CNF Nat} {v : Nat} {r : Rule} (h : lookup (raw f) v = some r) :
    v ∈ pool f := by
  by_contra off
  simp [raw,lookup_register,off] at h

private theorem raw_candidate {f : CNF Nat} {v : Nat} {q : Literal Nat} (h : lookup (raw f) v = some (some q)) :
    BinarySubstitution.valid f ((v,false),q) = true ∧
      (q.2 = true ∨ q.1 ∉ pool f ∨ BinarySubstitution.valid f (q,(v,false)) = false ∨ v < q.1) := by
  rw [raw,lookup_register] at h
  by_cases member : v ∈ pool f
  · rw [ite_eq_left member,choose] at h
    cases old : chooseRule (pool f) f v with
    | some rule =>
      have eq : rule = some q := by simpa [old] using h
      subst rule
      have prior : lookup (plans f) v = some (some q) := by rw [lookup_plans,ite_eq_left member,old]
      have valid := (plans_valid f) v (some q) prior
      have outside : q.1 ∉ pool f := by
        unfold chooseRule at old
        split at old
        · simp at old
        · cases search : (BinarySubstitution.candidates f).find? (suitable (pool f) f v) with
          | none => simp [search] at old
          | some b =>
            have target : b.2 = q := by simpa [search] using old
            rw [← target]
            exact (suitable_iff.mp (List.find?_some search)).2.1
      exact ⟨valid.2,Or.inr (Or.inl outside)⟩
    | none =>
      cases search : (BinarySubstitution.candidates f).find? (internal f v) with
      | none => simp [old,search] at h
      | some b =>
        have eq : b.2 = q := by simpa [old,search] using h
        obtain ⟨start,sign,good⟩ := internal_iff.mp (List.find?_some search)
        rw [← eq]
        refine ⟨by simpa only [← start,Prod.eta] using good,?_⟩
        exact sign.elim Or.inl (fun right => Or.inr (Or.inr (by simpa [← start,Prod.swap] using right)))
  · simp [member] at h

theorem link_unique {f : CNF Nat} {v : Nat} {q r : Literal Nat}
    (first : BinarySubstitution.valid f ((v,false),q) = true)
    (second : BinarySubstitution.valid f ((v,false),r) = true) : r = q := by
  have present := (BinarySubstitution.valid_iff.mp first).1.2
  obtain ⟨⟨apart,_⟩,all⟩ := BinarySubstitution.valid_iff.mp second
  have exclude : r ≠ (v,false) := fun h => apart (congrArg Prod.fst h).symm
  rcases BinarySubstitution.present_iff.mp present with left | right
  · exact (show r = (v,false) ∨ r = q by simpa using all _ left (by simp)).resolve_left exclude
  · exact (show r = q ∨ r = (v,false) by simpa using all _ right (by simp)).resolve_right exclude

theorem negative_pair {f : CNF Nat} {v w : Nat} (forward : BinarySubstitution.valid f ((v,false),(w,false)) = true) :
    purePos f w = false ∧ ∀ q, BinarySubstitution.valid f ((w,false),q) = true → q = (v,false) := by
  have edge := (BinarySubstitution.valid_iff.mp forward).1.2
  have test (r : Clause Nat) (hr : r ∈ f) (hit : (w,false) ∈ r)
      (only : ∀ q ∈ r, q = (v,false) ∨ q = (w,false)) :
      purePos f w = false ∧ ∀ q, BinarySubstitution.valid f ((w,false),q) = true → q = (v,false) := by
    refine ⟨Bool.eq_false_iff.mpr (fun yes => purePos_iff.mp yes r hr hit),?_⟩
    intro q reverse
    obtain ⟨⟨apart,_⟩,all⟩ := BinarySubstitution.valid_iff.mp reverse
    exact (only q (all r hr hit)).resolve_right (fun h => apart (congrArg Prod.fst h).symm)
  rcases BinarySubstitution.present_iff.mp edge with left | right
  · exact test _ left (by simp) (by simp)
  · exact test _ right (by simp) (by simp [or_comm])

theorem raw_link {f : CNF Nat} {v : Nat} {q : Literal Nat} (h : lookup (raw f) v = some (some q)) :
    BinarySubstitution.valid f ((v,false),q) = true ∧ (q.2 = false → lookup (raw f) q.1 = none) := by
  obtain ⟨good,order⟩ := raw_candidate h
  refine ⟨good,?_⟩
  obtain ⟨w,b⟩ := q
  intro neg
  change b = false at neg
  subst b
  obtain ⟨blocked,reverse⟩ := negative_pair good
  cases target : lookup (raw f) w with
  | none => rfl
  | some rule =>
    cases rule with
    | none => simp [raw_pure target] at blocked
    | some q =>
      obtain ⟨valid,oriented⟩ := raw_candidate target
      have hit : q = (v,false) := reverse q valid
      subst q
      have vw : v < w := by simpa [raw_selected target,valid] using order
      have wv : w < v := by simpa [raw_selected h,good] using oriented
      omega

theorem raw_finds_link {f : CNF Nat} {v : Nat} {q : Literal Nat} (source : v ∈ pool f)
    (valid : BinarySubstitution.valid f ((v,false),q) = true)
    (admissible : q.2 = true ∨ q.1 ∉ pool f ∨ BinarySubstitution.valid f (q,(v,false)) = false ∨ v < q.1) :
    lookup (raw f) v = some (some q) := by
  have edge := (BinarySubstitution.valid_iff.mp valid).1.2
  have existsRule : ∃ r, lookup (raw f) v = some r := by
    rw [raw,lookup_register,ite_eq_left source,choose]
    cases h : chooseRule (pool f) f v with
    | some r => exact ⟨r,rfl⟩
    | none =>
      have allowed : q.2 = true ∨ BinarySubstitution.valid f (q,(v,false)) = false ∨ v < q.1 := by
        by_cases inside : q.1 ∈ pool f
        · simpa [inside] using admissible
        · have suitable : suitable (pool f) f v ((v,false),q) = true := suitable_iff.mpr ⟨rfl,inside,valid⟩
          obtain ⟨r,hit⟩ := alias_found source suitable
          rw [lookup_plans,ite_eq_left source,h] at hit
          simp at hit
      have picked : internal f v ((v,false),q) = true := internal_iff.mpr ⟨rfl,allowed,valid⟩
      cases found : (BinarySubstitution.candidates f).find? (internal f v) with
      | none => exact (List.find?_eq_none.mp found _ (BinarySubstitution.member_candidates edge) picked).elim
      | some b => exact ⟨some b.2,rfl⟩
  obtain ⟨r,hit⟩ := existsRule
  cases r with
  | none =>
    have never := purePos_iff.mp (raw_pure hit)
    rcases BinarySubstitution.present_iff.mp edge with left | right
    · exact (never _ left (by simp)).elim
    · exact (never _ right (by simp)).elim
  | some r => rw [link_unique valid (raw_candidate hit).1] at hit; exact hit

private theorem next_mem {f : CNF Nat} {v : Nat} (live : v ∈ f.vars) : next (raw f) v ∈ f.vars := by
  unfold next
  cases h : lookup (raw f) v with
  | none => exact live
  | some rule =>
    rcases rule with _ | ⟨w,b⟩
    · exact live
    cases b
    · exact live
    · have edge := (BinarySubstitution.valid_iff.mp (raw_link h).1).1.2
      rcases BinarySubstitution.present_iff.mp edge with left | right
      · exact CNF.mem_vars.mpr ⟨_,left,true,by simp⟩
      · exact CNF.mem_vars.mpr ⟨_,right,true,by simp⟩

private theorem iterate_mem {f : CNF Nat} {v : Nat} (live : v ∈ f.vars) (n : Nat) :
    (next (raw f))^[n] v ∈ f.vars := by
  induction n with
  | zero => exact live
  | succ n ih => rw [Function.iterate_succ_apply']; exact next_mem ih

private theorem leaf_unchanged {t : Table} {v : Nat} (h : next t v ≠ v) : leaf t v = none := by
  cases e : lookup t v with
  | none => simp [next,e] at h
  | some rule =>
    rcases rule with _ | ⟨w,b⟩
    · simp [next,e] at h
    cases b
    · simp [next,e] at h
    · simp [leaf,e]

private theorem orbit_absorbs {step : Nat → Nat} {v : Nat} (fixed : step v = v) (n : Nat) :
    step^[n] v = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]

private theorem orbit_repeat {step : Nat → Nat} {v i j m : Nat} (ij : i < j) (jm : j ≤ m)
    (repeatAt : step^[i] v = step^[j] v) : step^[m - (j - i)] v = step^[m] v := by
  have start : m - (j-i) = (m-j)+i := by omega
  have endAt : m = (m-j)+j := by omega
  conv => lhs; rw [start,Function.iterate_add_apply,repeatAt]
  conv => rhs; rw [endAt,Function.iterate_add_apply]

private theorem stableLeaf {step : Nat → Nat} {key : Nat → Rule} {s : Finset Nat} {v n : Nat}
    (size : s.card ≤ n) (live : ∀ k, step^[k] v ∈ s) (off : ∀ x, step x ≠ x → key x = none) :
    key (step^[n+1] v) = key (step^[n] v) := by
  by_cases fixed : step (step^[n] v) = step^[n] v
  · rw [Function.iterate_succ_apply',fixed]
  have late : step (step^[n+1] v) ≠ step^[n+1] v := by
    intro endFixed
    have lt : s.card < (Finset.range (n+1)).card := by simpa using Nat.lt_succ_of_le size
    obtain ⟨i,hi,j,hj,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to lt (fun k _ => live k)
    have earlier (i j : Nat) (ij : i < j) (last : j ∈ Finset.range (n+1))
        (same : step^[i] v = step^[j] v) : step^[n] v = step^[n+1] v := by
      have jn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp last)
      let d := n + 1 - (j-i)
      have small : d ≤ n := by dsimp [d]; omega
      have eqEnd : step^[d] v = step^[n+1] v := orbit_repeat ij (by omega) same
      calc
        step^[n] v = step^[n-d] (step^[d] v) := by
          conv => lhs; rw [show n = (n-d)+d by omega, Function.iterate_add_apply]
        _ = step^[n+1] v := by rw [eqEnd,orbit_absorbs endFixed]
    have prev : step^[n] v = step^[n+1] v := by
      rcases lt_or_gt_of_ne ne with one | two
      · exact earlier i j one hj eq
      · exact earlier j i two hi eq.symm
    exact fixed (by rw [prev]; exact endFixed)
  rw [off _ late,off _ fixed]

theorem resolve_stable {f : CNF Nat} {v : Nat} (live : v ∈ f.vars) :
    resolve (raw f) (f.distinctVars.length+1) v = resolve (raw f) f.distinctVars.length v := by
  apply stableLeaf (s := f.distinctVars.toFinset) (List.toFinset_card_le _) _ (fun _ h => leaf_unchanged h)
  intro n
  exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr (iterate_mem live n))

theorem table_lookup (f : CNF Nat) (v : Nat) :
    lookup (table f) v = (lookup (raw f) v).map (fun _ => resolve (raw f) f.distinctVars.length v) := by
  unfold table flatten settled
  rw [lookup_register]
  by_cases h : v ∈ pool f
  · simp [h]
  · simp [h,raw,lookup_register]

private theorem off_iff (f : CNF Nat) (v : Nat) : lookup (table f) v = none ↔ lookup (raw f) v = none := by
  rw [table_lookup]
  cases lookup (raw f) v <;> simp

private theorem restore_eq {f : CNF Nat} {a : Nat → Bool} {v : Nat} :
    restore (table f) a v = (resolve (raw f) f.distinctVars.length v).elim true (Literal.eval a) := by
  rw [restore,table_lookup]
  cases h : lookup (raw f) v with
  | none =>
    have fixed : next (raw f) v = v := by simp [next,h]
    simp [resolve,orbit_absorbs fixed,leaf,h,Literal.eval]
  | some rule => cases resolve (raw f) f.distinctVars.length v <;> rfl

private theorem restore_link {f : CNF Nat} {v : Nat} {q : Literal Nat} (h : lookup (raw f) v = some (some q))
    (live : v ∈ f.vars) (a : Nat → Bool) : restore (table f) a v = q.eval (restore (table f) a) := by
  obtain ⟨w,b⟩ := q
  cases b
  · have fixed : next (raw f) v = v := by simp [next,h]
    have off := (off_iff f w).mpr ((raw_link h).2 rfl)
    rw [restore_eq,resolve,orbit_absorbs fixed]
    simp [leaf,h,Literal.eval,restore,off]
  · have step : next (raw f) v = w := by simp [next,h]
    have eq := resolve_stable live
    rw [resolve,Function.iterate_succ_apply,step,← resolve] at eq
    simp only [Literal.eval,beq_true,restore_eq,eq]

private theorem next_raises {f : CNF Nat} {a : Nat → Bool} {v : Nat} (model : f.eval a = true)
    (yes : a v = true) : a (next (raw f) v) = true := by
  unfold next
  cases h : lookup (raw f) v with
  | none => exact yes
  | some rule =>
    rcases rule with _ | ⟨w,b⟩
    · exact yes
    cases b
    · exact yes
    · simpa using edge_enforces (BinarySubstitution.valid_iff.mp (raw_link h).1).1.2 model yes

private theorem restore_raises {f : CNF Nat} {a b : Nat → Bool} (model : f.eval b = true)
    (agree : ∀ v, lookup (table f) v = none → b v = a v) {v : Nat} (yes : b v = true) :
    restore (table f) a v = true := by
  have along (n : Nat) : b ((next (raw f))^[n] v) = true := by
    induction n with
    | zero => exact yes
    | succ n ih => rw [Function.iterate_succ_apply']; exact next_raises model ih
  rw [restore_eq,resolve]
  let w := (next (raw f))^[f.distinctVars.length] v
  change (leaf (raw f) w).elim true (Literal.eval a) = true
  cases h : lookup (raw f) w with
  | none =>
    have same := agree w ((off_iff f w).mpr h)
    simp [leaf,h,← same,show b w = true from along _]
  | some rule =>
    rcases rule with _ | ⟨z,c⟩
    · simp [leaf,h]
    cases c
    · have same := agree z ((off_iff f z).mpr ((raw_link h).2 rfl))
      have trueAt := edge_enforces (BinarySubstitution.valid_iff.mp (raw_link h).1).1.2 model (along _)
      simpa [leaf,h,Literal.eval,← same] using trueAt
    · simp [leaf,h]

private theorem dropped_valid {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) (a : Nat → Bool)
    (drop : keep (table f) r = false) : r.eval (restore (table f) a) = true := by
  obtain ⟨⟨v,s⟩,used,hit⟩ : ∃ l ∈ r, releases (table f) l = true := by
    simpa [keep,List.any_eq_true] using drop
  have seen : v ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,s,used⟩
  have noFalse (selected : lookup (raw f) v = some none) (hs : s = false) : False :=
    purePos_iff.mp (raw_pure selected) r hr (hs ▸ used)
  cases selected : lookup (raw f) v with
  | none => simp [releases,(off_iff f v).mpr selected] at hit
  | some rule =>
    cases rule with
    | none =>
      have fixed : next (raw f) v = v := by simp [next,selected]
      cases s
      · exact (noFalse selected rfl).elim
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),used,by
          simp [restore_eq,resolve,orbit_absorbs fixed,leaf,selected]⟩
    | some q =>
      have linked := restore_link selected seen a
      cases s
      · have mate := (BinarySubstitution.valid_iff.mp (raw_link selected).1).2 r hr used
        cases bit : q.eval (restore (table f) a)
        · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),used,by simp [linked,bit]⟩
        · exact (Clause.eval_eq_true_iff ..).mpr ⟨q,mate,beq_iff_eq.mp bit⟩
      · have erased : resolve (raw f) f.distinctVars.length v = none := by
          cases ans : resolve (raw f) f.distinctVars.length v with
          | none => rfl
          | some l => simp [releases,table_lookup,selected,ans] at hit
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),used,by simp [restore_eq,erased]⟩

theorem contract_projects (f : CNF Nat) (a : Nat → Bool) : (contract f).eval a = true ↔
    ∃ b : Nat → Bool, (∀ v, lookup (raw f) v = none → b v = a v) ∧ f.eval b = true := by
  constructor
  · intro yes
    refine ⟨restore (table f) a,fun v h => by simp [restore,(off_iff f v).mpr h],(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    cases h : keep (table f) r
    · exact dropped_valid hr a h
    · exact (kept_evaluation a h).mp ((CNF.eval_eq_true_iff ..).mp yes _
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,h⟩)))
  · rintro ⟨b,agree,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q hq
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hr,hkeep⟩ := List.mem_filter.mp used
    apply (kept_evaluation a hkeep).mpr
    obtain ⟨⟨v,s⟩,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ hr)
    refine (Clause.eval_eq_true_iff ..).mpr ⟨(v,s),hl,?_⟩
    cases s
    · have off : lookup (table f) v = none := by
        have safe := keep_iff.mp hkeep (v,false) hl
        cases h : lookup (table f) v with
        | none => rfl
        | some rule => cases rule <;> simp [releases,h] at safe
      simpa [restore,off,← agree v ((off_iff f v).mp off)] using bit
    · exact restore_raises model (fun u h => agree u ((off_iff f u).mp h)) bit

theorem contract_sat (f : CNF Nat) : (contract f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,model⟩ := (contract_projects f a).mp h
    exact ⟨b,model⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(contract_projects f b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem contract_width {f : CNF Nat} {n : Nat} (width : ∀ r ∈ f, r.length ≤ n) :
    ∀ r ∈ contract f, r.length ≤ n := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simpa using width q (List.mem_filter.mp hq).1

theorem contract_rows (f : CNF Nat) : (contract f).length ≤ f.length := by
  change ((f.filter (keep (table f))).map (List.map (translate (table f)))).length ≤ f.length
  simpa using List.length_filter_le (p := keep (table f)) f

private theorem resolved_exterior {f : CNF Nat} {fuel v : Nat} {q : Literal Nat}
    (answer : resolve (raw f) fuel v = some q) : lookup (raw f) q.1 = none := by
  unfold resolve at answer
  generalize (next (raw f))^[fuel] v = w at answer
  cases h : lookup (raw f) w with
  | none =>
    have eq : (w,true) = q := by simpa [leaf,h] using answer
    subst q
    exact h
  | some r =>
    rcases r with _ | ⟨u,s⟩
    · simp [leaf,h] at answer
    cases s
    · have eq : (u,false) = q := by simpa [leaf,h] using answer
      subst q
      exact (raw_link h).2 rfl
    · simp [leaf,h] at answer

theorem contract_absent {f : CNF Nat} {v : Nat} {r : Rule} (chosen : lookup (raw f) v = some r) :
    v ∉ (contract f).vars := by
  intro live
  obtain ⟨d,hd,s,hs⟩ := CNF.mem_vars.mp live
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨⟨u,b⟩,hu,eq⟩ := List.mem_map.mp hs
  have keep := keep_iff.mp (List.mem_filter.mp hc).2 (u,b) hu
  cases h : lookup (table f) u with
  | none =>
    have pair : (u,b) = (v,s) := by simpa [translate,h] using eq
    have same : u = v := congrArg Prod.fst pair
    subst u
    have impossible := (off_iff f v).mp h
    rw [chosen] at impossible
    simp at impossible
  | some k =>
    cases k with
    | none => simp [releases,h] at keep
    | some q =>
      have same : q = (v,s) := by simpa [translate,h] using eq
      subst q
      rw [table_lookup] at h
      cases ht : lookup (raw f) u with
      | none => simp [ht] at h
      | some k =>
        have found : resolve (raw f) f.distinctVars.length u = some (v,s) := by simpa [ht] using h
        have impossible := resolved_exterior found
        change lookup (raw f) v = none at impossible
        rw [chosen] at impossible
        simp at impossible

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Chains
