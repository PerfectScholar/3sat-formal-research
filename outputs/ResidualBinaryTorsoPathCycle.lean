import ResidualBinaryTorsoPathActual

/-! Cut one shared variable at a support and keep only the equal endpoint
entries of the resulting path relation. -/
namespace CanonicalResidual.BinaryTorsoPath.Cycle

open Cslib.Logic.PL Cslib.Complexity

abbrev Cut := Discovery.Key × Nat

def fresh (f : CNF Nat) : Nat := f.vars.sum + 1

def selected (k : Discovery.Key) (r : Clause Nat) : Bool := r.all fun l => k.contains l.1

def copyName (pin copy v : Nat) : Nat := if v == pin then copy else v

def splitRow (cut : Cut) (copy : Nat) (r : Clause Nat) : Clause Nat :=
  if selected cut.1 r then r.relabel (copyName cut.2 copy) else r

def splitRows (f : CNF Nat) (cut : Cut) : CNF Nat := f.map (splitRow cut (fresh f))

def plan (f : CNF Nat) (a b : Nat) : Plan :=
  (a,b,(Discovery.trace (Discovery.rawKeys f) (a,b)).map (Discovery.attach f))

def covered (f : CNF Nat) (p : Plan) : Bool :=
  let built := formula p.2.2
  check p && inside f built && inside built f

def diagonal (t : Table) : Bool := t.1.1 || t.2.2

def tryCut (f : CNF Nat) (cut : Cut) : Option Bool :=
  let g := splitRows f cut
  let p := plan g cut.2 (fresh f)
  if covered g p then some (diagonal (summary p.2.2)) else none

def cuts (f : CNF Nat) : List Cut := (Discovery.rawKeys f).flatMap fun k => k.map fun v => (k,v)

def attempt (f : CNF Nat) : Option Bool := (cuts f).findSome? (tryCut f)

def OpensAt (f : CNF Nat) (first last : Nat) : Prop :=
  ∃ gs, Valid first last gs ∧ Discovery.Matches gs (Discovery.rawKeys f) ∧
    ∀ r ∈ f, ∃ g ∈ gs, Discovery.rowFits g.1 r = true

def HasCut (f : CNF Nat) : Prop := ∃ cut ∈ cuts f, OpensAt (splitRows f cut) cut.2 (fresh f)

theorem fresh_gt {f : CNF Nat} {v : Nat} (h : v ∈ f.vars) : v < fresh f := by
  have bound (l : List Nat) (h : v ∈ l) : v ≤ l.sum := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      rcases List.mem_cons.mp h with rfl | ht
      · simp
      · have := ih ht
        simp only [List.sum_cons]
        omega
  exact Nat.lt_succ_of_le (bound f.vars h)

theorem fresh_absent (f : CNF Nat) : fresh f ∉ f.vars := fun h => Nat.lt_irrefl _ (fresh_gt h)

theorem selected_exact (k : Discovery.Key) (r : Clause Nat) :
    selected k r = true ↔ ∀ l ∈ r,l.1 ∈ k := by
  simp [selected,List.all_eq_true]

theorem split_eval {f : CNF Nat} {cut : Cut} {a : Nat → Bool} (same : a cut.2 = a (fresh f)) :
    (splitRows f cut).eval a = f.eval a := by
  have localEval (r : Clause Nat) : (splitRow cut (fresh f) r).eval a = r.eval a := by
    unfold splitRow
    split
    · have eq : a ∘ copyName cut.2 (fresh f) = a := by
        funext v
        by_cases hv : v = cut.2
        · subst v
          simp [copyName,same]
        · simp [copyName,hv]
      rw [Clause.eval_relabel,eq]
    · rfl
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro has <;> apply (CNF.eval_eq_true_iff ..).mpr
  · intro r hr
    have hit := (CNF.eval_eq_true_iff ..).mp has _ (List.mem_map_of_mem hr)
    exact (localEval r).symm ▸ hit
  · intro r hr
    obtain ⟨orig,used,rfl⟩ := List.mem_map.mp hr
    exact (localEval orig).trans ((CNF.eval_eq_true_iff ..).mp has _ used)

theorem split_sat (f : CNF Nat) (cut : Cut) :
    f.Satisfiable ↔ ∃ a : Nat → Bool,(splitRows f cut).eval a = true ∧ a cut.2 = a (fresh f) := by
  constructor
  · rintro ⟨a,model⟩
    let w := Function.update a (fresh f) (a cut.2)
    have eq : w cut.2 = w (fresh f) := by
      by_cases h : cut.2 = fresh f
      · rw [h]
      · simp [w,Function.update_of_ne h]
    have keep : f.eval w = f.eval a := by
      apply CNF.eval_congr
      intro v hv
      have neq : v ≠ fresh f := fun h => fresh_absent f (h ▸ hv)
      simp [w,Function.update_of_ne neq]
    exact ⟨w,(split_eval eq).trans (keep.trans model),eq⟩
  · rintro ⟨a,model,eq⟩
    exact ⟨a,(split_eval eq).symm.trans model⟩

theorem covered_exact (f : CNF Nat) (p : Plan) :
    covered f p = true ↔ Valid p.1 p.2.1 p.2.2 ∧ ∀ r,r ∈ f ↔ r ∈ formula p.2.2 := by
  simp only [covered,Bool.and_eq_true,check_exact,inside_exact]
  constructor
  · rintro ⟨⟨ok,into⟩,back⟩
    exact ⟨ok,fun r => ⟨fun h => into h,fun h => back h⟩⟩
  · rintro ⟨ok,h⟩
    exact ⟨⟨ok,fun r hr => (h r).mp hr⟩,fun r hr => (h r).mpr hr⟩

theorem diagonal_exact {f : CNF Nat} {p : Plan} (h : covered f p = true) :
    diagonal (summary p.2.2) = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a p.1 = a p.2.1 := by
  obtain ⟨ok,same⟩ := (covered_exact f p).mp h
  have models (a : Nat → Bool) : f.eval a = true ↔ (formula p.2.2).eval a = true := by
    simp only [CNF.eval_eq_true_iff]
    constructor
    · intro all r hr
      exact all r ((same r).mpr hr)
    · intro all r hr
      exact all r ((same r).mp hr)
  have table (x : Bool) :
      get (summary p.2.2) x x = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a p.1 = x ∧ a p.2.1 = x := by
    rw [summary_exact ok]
    simp only [admits,models]
  change (get (summary p.2.2) false false || get (summary p.2.2) true true) = true ↔ _
  rw [Bool.or_eq_true,table false,table true]
  constructor
  · rintro (⟨a,model,h1,h2⟩ | ⟨a,model,h1,h2⟩)
    · exact ⟨a,model,h1.trans h2.symm⟩
    · exact ⟨a,model,h1.trans h2.symm⟩
  · rintro ⟨a,model,eq⟩
    cases h1 : a p.1
    · exact .inl ⟨a,model,h1,eq.symm.trans h1⟩
    · exact .inr ⟨a,model,h1,eq.symm.trans h1⟩

theorem tryCut_exact {f : CNF Nat} {cut : Cut} {b : Bool} (out : tryCut f cut = some b) :
    b = true ↔ f.Satisfiable := by
  change (if covered (splitRows f cut) (plan (splitRows f cut) cut.2 (fresh f))
    then some (diagonal (summary (plan (splitRows f cut) cut.2 (fresh f)).2.2))
    else none) = some b at out
  split at out
  · rename_i h
    obtain rfl := Option.some.inj out
    exact (diagonal_exact h).trans (split_sat f cut).symm
  · contradiction

theorem plan_covered {f : CNF Nat} {a b : Nat} (shape : OpensAt f a b) :
    covered f (plan f a b) = true := by
  obtain ⟨gs,ok,m,cover⟩ := shape
  obtain ⟨r,hit⟩ := Discovery.propose_complete ok m cover
  change (if covered f (plan f a b)
    then some (nonempty (summary (plan f a b).2.2)) else none) = some r at hit
  split at hit
  · assumption
  · contradiction

theorem tryCut_complete {f : CNF Nat} {c : Cut} (opens : OpensAt (splitRows f c) c.2 (fresh f)) :
    ∃ r,tryCut f c = some r := by
  exact ⟨diagonal (summary (plan (splitRows f c) c.2 (fresh f)).2.2),
    by simp only [tryCut,plan_covered opens,ite_true]⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (out : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨cut,_,hit⟩ := List.exists_of_findSome?_eq_some out
  exact tryCut_exact hit

theorem attempt_complete {f : CNF Nat} (shape : HasCut f) :
    ∃ r,attempt f = some r ∧ (r = true ↔ f.Satisfiable) := by
  obtain ⟨c,inCuts,opens⟩ := shape
  cases h : attempt f with
  | some b => exact ⟨b,rfl,attempt_exact h⟩
  | none =>
    obtain ⟨r,hit⟩ := tryCut_complete opens
    rw [List.findSome?_eq_none_iff.mp h _ inCuts] at hit
    contradiction

theorem cuts_count (f : CNF Nat) : (cuts f).length ≤ 3*f.length := by
  have aux (ks : List Discovery.Key) (width : ∀ k ∈ ks,k.length = 3) :
      (ks.flatMap fun k => k.map fun v => (k,v)).length = 3*ks.length := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
        width k List.mem_cons_self,ih (fun s hs => width s (List.mem_cons_of_mem _ hs))]
      omega
  unfold cuts
  rw [aux _ (fun k hk => by
    have h := (List.mem_filter.mp hk).2
    simpa [Discovery.fullKey,Bool.and_eq_true] using (show
      (k.length == 3) = true from (Bool.and_eq_true_iff.mp h).1))]
  have le := List.length_filter_le Discovery.fullKey (f.map (List.map Prod.fst))
  simpa [Discovery.rawKeys] using Nat.mul_le_mul_left 3 le

open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
open PairSearch (path)

def closeName (last v : Nat) : Nat := if v == last then 0 else v

def naeRing (n : Nat) : CNF Nat := (path n).relabel (closeName (2*n))

def ringBags (n : Nat) (twist : Bool) : CNF Nat :=
  (List.range n).flatMap fun i =>
    let x := 2*i
    let m := 2*i+1
    let y := closeName (2*n) (2*i+2)
    let sign := twist && (i+1 == n)
    [[(x,true),(m,true),(y,sign)],[(x,true),(m,false),(y,sign)],
     [(x,false),(m,true),(y,!sign)],[(x,false),(m,false),(y,!sign)]]

theorem same_support_rings :
    (ringBags 4 false).map (List.map Prod.fst) = (ringBags 4 true).map (List.map Prod.fst) ∧
    attempt (ringBags 4 false) = some true ∧ attempt (ringBags 4 true) = some false := by
  exact ⟨rfl,rfl,rfl⟩

theorem nonempty_can_give_wrong_cycle_answer :
    let f := ringBags 4 true
    let c : Cut := ([0,1,2],0)
    let path := splitRows f c
    Discovery.propose path (Discovery.rawKeys path) (0,fresh f) = some true ∧
      tryCut f c = some false := by
  exact ⟨rfl,rfl⟩

#eval [4,5,6].map fun n =>
  let f := naeRing n
  (n,Mixed.solve f,Discovery.attempt f,attempt f)

end CanonicalResidual.BinaryTorsoPath.Cycle
