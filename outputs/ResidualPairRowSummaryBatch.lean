import ResidualPairRowSummary
import ResidualPairPrefixRefuteBatch
import ResidualPairUniversalEraseClosure

/-! Replace all certified copies of a shared projection by one retained clause. -/
namespace CanonicalResidual.PairRowSummary

open Cslib.Logic.PL
open PairPrefixRefute (Picks scope retained batchReady)
open PairProjection (Input phase touches)
open UniformAutarky (erase erase_sublist mem_erase)

def preserveRow (f : CNF Nat) (r : Clause Nat) : CNF Nat :=
  if f.contains r then f else f ++ [r]

def compact (f : CNF Nat) (ps : Picks) (r : Clause Nat) : CNF Nat :=
  preserveRow (retained f ps) r

theorem preserveRow_mem {f : CNF Nat} {r c : Clause Nat} :
    c ∈ preserveRow f r ↔ c ∈ f ∨ c = r := by
  unfold preserveRow
  split
  · rename_i h
    have has := List.contains_iff_mem.mp h
    exact ⟨Or.inl,fun used => used.elim id (fun e => e.symm ▸ has)⟩
  · simp

theorem preserveRow_eval (f : CNF Nat) (r : Clause Nat) (a : Nat → Bool) :
    (preserveRow f r).eval a = true ↔ (f++[r]).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  simp only [preserveRow_mem,List.mem_append,List.mem_singleton]

theorem preserveRow_length (f : CNF Nat) (r : Clause Nat) :
    (preserveRow f r).length ≤ f.length+1 := by
  unfold preserveRow
  split <;> simp

theorem avoids_scope {ps : Picks} {r : Clause Nat}
    (clear : ∀ p ∈ ps, touches p r = false) : ∀ l ∈ r,l.1 ∉ scope ps := by
  intro l used hit
  obtain ⟨p,hp,name⟩ := List.mem_flatMap.mp hit
  have key : (l.1 == p.1 || l.1 == p.2) = true := by
    simpa using name
  have touching : touches p r = true := List.any_eq_true.mpr ⟨l,used,key⟩
  rw [clear p hp] at touching
  contradiction

theorem retained_append_one {f : CNF Nat} {ps : Picks} {r : Clause Nat}
    (clear : ∀ p ∈ ps, touches p r = false) :
    retained (f++[r]) ps = retained f ps ++ [r] := by
  have off : UniformAutarky.touches (scope ps) r = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hit
    obtain ⟨l,used,name⟩ := (UniformAutarky.touches_iff ..).mp hit
    exact (avoids_scope clear l used) (List.mem_toFinset.mp name)
  simp [retained,erase,List.filter_append,off]

theorem compact_exact {d : Nat} {f : CNF Nat} {ps : Picks} {r : Clause Nat} (nonempty : ps ≠ [])
    (matched : ∀ p ∈ ps,certifies d (f,p) r = true) (a : Nat → Bool) :
    (compact f ps r).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v, v ∉ scope ps → b v = a v := by
  have clear (p : Nat × Nat) (used : p ∈ ps) : touches p r = false :=
    (matches_parts.mp (matched p used)).1
  have append := retained_append_one (f:=f) clear
  have ready : batchReady d (f++[r]) ps = true := by
    apply List.all_eq_true.mpr
    intro p used
    have routesOld := (matches_parts.mp (matched p used)).2.2
    apply routes_certify d (r:=r)
    · rw [append]
      simp
    · intro l hl
      rw [routes_append_clear (clear p used)]
      exact routesOld l hl
  have equivalent (b : Nat → Bool) : (f++[r]).eval b = true ↔ f.eval b = true := by
    obtain ⟨p,used⟩ := List.exists_mem_of_ne_nil ps nonempty
    have entails := (matches_parts.mp (matched p used)).2.1
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc => by
      have same : c = r := by simpa using hc
      subst c
      exact implies_original entails h
  rw [compact,preserveRow_eval,← append,PairPrefixRefute.retained_exact ready a]
  exact exists_congr fun b => and_congr_left' (equivalent b)

theorem compact_scope {f : CNF Nat} {ps : Picks} {r : Clause Nat}
    (clear : ∀ p ∈ ps,touches p r = false) {v : Nat} (used : v ∈ (compact f ps r).vars) :
    v ∉ scope ps := by
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp used
  rcases preserveRow_mem.mp hc with prior | rfl
  · exact fun outside => (mem_erase.mp prior).2 (v,b) hl (List.mem_toFinset.mpr outside)
  · exact avoids_scope clear (v,b) hl

def seeds (p : Input) : CNF Nat :=
  (JointPivot.pool p).flatten.filter fun r => decide (r.length ≤ 3)

def candidates (f : CNF Nat) : CNF Nat :=
  ((PairUniversalErase.pairs f).flatMap fun p => seeds (f,p)).dedup

def family (d : Nat) (f : CNF Nat) (r : Clause Nat) : Picks :=
  (PairUniversalErase.pairs f).filter (fun p => certifies d (f,p) r)

def proposal (d : Nat) (f : CNF Nat) (r : Clause Nat) : CNF Nat := compact f (family d f r) r

def useful (d : Nat) (f : CNF Nat) (r : Clause Nat) : Bool :=
  !(family d f r).isEmpty && decide ((proposal d f r).length < f.length)

def pick (d : Nat) (f : CNF Nat) : Option (Clause Nat) :=
  (candidates f).find? (useful d f)

def step (d : Nat) (f : CNF Nat) : CNF Nat := (pick d f).elim f (proposal d f)

theorem candidate_of_phase {f : CNF Nat} {p : Nat × Nat} (live : p ∈ PairUniversalErase.pairs f)
    {r : Clause Nat} {x y : Bool} (used : r ∈ phase (f,p) x y) (small : r.length ≤ 3) :
    r ∈ candidates f := by
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  refine ⟨p,live,List.mem_filter.mpr ⟨?_,decide_eq_true small⟩⟩
  exact List.mem_flatten.mpr ⟨_,phase_mem_pool _ x y,used⟩

theorem candidate_width {f : CNF Nat} {r : Clause Nat} (used : r ∈ candidates f) : r.length ≤ 3 := by
  obtain ⟨p,_,hr⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  exact of_decide_eq_true (List.mem_filter.mp hr).2

theorem seeds_bound (p : Input) : (seeds p).length ≤ 4*p.1.length := by
  have bound (x y : Bool) : (phase p x y).length ≤ p.1.length :=
    (CNF.length_restrict_le _ _ _).trans ((CNF.length_restrict_le _ _ _).trans (List.length_filter_le ..))
  refine (List.length_filter_le ..).trans ?_
  simp only [JointPivot.pool,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil,Nat.add_zero]
  have h₀ := bound false false
  have h₁ := bound false true
  have h₂ := bound true false
  have h₃ := bound true true
  omega

theorem candidates_bound (f : CNF Nat) :
    (candidates f).length ≤ (PairUniversalErase.pairs f).length * (4*f.length) := by
  have linear (ps : Picks) :
      (ps.flatMap fun p => seeds (f,p)).length ≤ ps.length * (4*f.length) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      have first := seeds_bound (f,p)
      simpa only [Nat.add_comm] using Nat.add_le_add first ih
  exact (List.dedup_sublist _).length_le.trans (linear _)

theorem family_matches {d : Nat} {f : CNF Nat} {p : Nat × Nat} {r : Clause Nat}
    (used : p ∈ family d f r) : certifies d (f,p) r = true := by
  unfold family at used
  exact (List.mem_filter.mp used).2

theorem useful_iff {d : Nat} {f : CNF Nat} {r : Clause Nat} :
    useful d f r = true ↔ family d f r ≠ [] ∧ (proposal d f r).length < f.length := by
  simp [useful,Bool.and_eq_true]

theorem pick_ready {d : Nat} {f : CNF Nat} {r : Clause Nat} (found : pick d f = some r) :
    r ∈ candidates f ∧ family d f r ≠ [] ∧ (proposal d f r).length < f.length :=
  ⟨List.mem_of_find?_eq_some found,useful_iff.mp (List.find?_some found)⟩

theorem step_exact (d : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (step d f).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v ∈ (step d f).vars,b v = a v := by
  cases found : pick d f with
  | none =>
    simp only [step,found,Option.elim_none]
    refine ⟨fun good => ⟨a,good,fun _ _ => rfl⟩,?_⟩
    rintro ⟨b,yes,eq⟩
    exact (CNF.eval_congr eq).symm.trans yes
  | some r =>
    have h := pick_ready found
    have matched (p : Nat × Nat) (used : p ∈ family d f r) := family_matches used
    have away {v : Nat} (used : v ∈ (proposal d f r).vars) : v ∉ scope (family d f r) :=
      compact_scope (fun p hp => (matches_parts.mp (matched p hp)).1) used
    simp only [step,found,Option.elim_some]
    refine ⟨fun good => ?_,?_⟩
    · obtain ⟨b,yes,agrees⟩ := (compact_exact h.2.1 matched a).mp good
      exact ⟨b,yes,fun v used => agrees v (away used)⟩
    · rintro ⟨b,yes,agrees⟩
      have live : (proposal d f r).eval b = true :=
        (compact_exact h.2.1 matched b).mpr ⟨b,yes,fun _ _ => rfl⟩
      exact (CNF.eval_congr agrees).symm.trans live

theorem step_sat (d : Nat) (f : CNF Nat) : (step d f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,valid,_⟩ := (step_exact d f a).mp yes
    exact ⟨b,valid⟩
  · rintro ⟨a,valid⟩
    exact ⟨a,(step_exact d f a).mpr ⟨a,valid,fun _ _ => rfl⟩⟩

theorem step_drops {d : Nat} {f : CNF Nat} {r : Clause Nat} (found : pick d f = some r) :
    (step d f).length < f.length := by
  simpa only [step,found,Option.elim_some] using (pick_ready found).2.2

theorem step_width (d : Nat) {f : CNF Nat} (fit : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ step d f,r.length ≤ 3 := by
  intro r used
  cases found : pick d f with
  | none => exact fit r (by simpa [step,found] using used)
  | some c =>
    rw [step,found,Option.elim_some] at used
    rcases preserveRow_mem.mp used with old | rfl
    · exact fit r ((erase_sublist _ _).subset old)
    · exact candidate_width (pick_ready found).1

end CanonicalResidual.PairRowSummary
