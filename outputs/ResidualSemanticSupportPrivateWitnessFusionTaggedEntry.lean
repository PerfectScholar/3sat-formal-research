import ResidualSemanticSupportPrivateWitnessFusionTaggedNative
import ResidualSemanticSupportPrivateWitnessFusionPermutationNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged

open Join (Board Satisfiable encBoard encFactor)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

def proposals (ts : State) : List Job := ts.flatMap fun l => ts.map (l,·)

theorem mem_proposals {ts : State} {p : Job} :
    p ∈ proposals ts ↔ p.1 ∈ ts ∧ p.2 ∈ ts := by
  rcases p with ⟨l,r⟩
  simp [proposals,List.mem_flatMap]

def candidate (p : Job) : Bool :=
  decide (p.1.2 < p.2.2) && !(Sparse.shared p.1.1 p.2.1).isEmpty

def free (ps : List Job) (p : Job) : Bool :=
  !((jobKeys ps).contains p.1.2 || (jobKeys ps).contains p.2.2)

def choose (ps : List Job) (p : Job) : List Job :=
  if candidate p && free ps p then p :: ps else ps

def greedy (ts : State) : List Job := (proposals ts).foldl choose []

private theorem free_exact {ps : List Job} {p : Job} :
    free ps p = true ↔ p.1.2 ∉ jobKeys ps ∧ p.2.2 ∉ jobKeys ps := by
  simp [free]

private theorem choose_keys {ps : List Job} (unique : (jobKeys ps).Nodup) (p : Job) :
    (jobKeys (choose ps p)).Nodup := by
  by_cases okay : (candidate p && free ps p) = true
  · have fits := Bool.and_eq_true_iff.mp okay
    have vacant := free_exact.mp fits.2
    have lt : p.1.2 < p.2.2 := by simpa only [candidate,Bool.and_eq_true,decide_eq_true_eq] using
      ((Bool.and_eq_true_iff.mp fits.1).1)
    rw [choose,ite_eq_left okay]
    change (p.1.2 :: p.2.2 :: jobKeys ps).Nodup
    exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim (Nat.ne_of_lt lt) vacant.1,
      List.nodup_cons.mpr ⟨vacant.2,unique⟩⟩
  · simpa [choose,okay] using unique

private theorem choose_proposals {ts : State} {ps : List Job} {p : Job}
    (hp : p ∈ proposals ts) (old : ∀ q ∈ ps, q ∈ proposals ts) :
    ∀ q ∈ choose ps p, q ∈ proposals ts := by
  by_cases okay : (candidate p && free ps p) = true
  · intro q h
    rw [choose,ite_eq_left okay] at h
    rcases List.mem_cons.mp h with rfl | tail
    · exact hp
    · exact old q tail
  · simpa [choose,okay] using old

private theorem fold_valid {ts : State} {todo ps : List Job}
    (list : ∀ p ∈ todo, p ∈ proposals ts) (unique : (jobKeys ps).Nodup)
    (old : ∀ p ∈ ps, p ∈ proposals ts) :
    (jobKeys (todo.foldl choose ps)).Nodup ∧ ∀ p ∈ todo.foldl choose ps, p ∈ proposals ts := by
  induction todo generalizing ps with
  | nil => exact ⟨unique,old⟩
  | cons p rest ih =>
    exact ih (fun q h => list q (List.mem_cons_of_mem _ h)) (choose_keys unique p)
      (choose_proposals (list p List.mem_cons_self) old)

theorem greedy_ready {ts : State} (unique : Keyed ts) : Ready ts ts (greedy ts) := by
  have selection : (jobKeys (greedy ts)).Nodup ∧ ∀ p ∈ greedy ts, p ∈ proposals ts :=
    fold_valid (fun _ h => h) List.nodup_nil (by simp)
  obtain ⟨apart,distinct⟩ := (job_keys_exact _).mp selection.1
  refine ⟨unique,apart,fun p picked => ?_⟩
  obtain ⟨hl,hr⟩ := mem_proposals.mp (selection.2 p picked)
  exact ⟨⟨hl,hr,distinct p picked⟩,rfl⟩

private theorem keys_choose {k : Nat} {ps : List Job} (h : k ∈ jobKeys ps) (p : Job) :
    k ∈ jobKeys (choose ps p) := by
  by_cases okay : (candidate p && free ps p) = true
  · rw [choose,ite_eq_left okay]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  · simpa [choose,okay] using h

private theorem keys_fold {k : Nat} {ps : List Job} (h : k ∈ jobKeys ps) (todo : List Job) :
    k ∈ jobKeys (todo.foldl choose ps) := by
  induction todo generalizing ps with
  | nil => exact h
  | cons p tail ih => exact ih (keys_choose h p)

private theorem choose_covers {ps : List Job} {p : Job} (live : candidate p = true) :
    p.1.2 ∈ jobKeys (choose ps p) ∨ p.2.2 ∈ jobKeys (choose ps p) := by
  by_cases h : free ps p = true
  · have selected : (candidate p && free ps p) = true := by simp [live,h]
    rw [choose,ite_eq_left selected]
    exact Or.inl List.mem_cons_self
  · have blocked : p.1.2 ∈ jobKeys ps ∨ p.2.2 ∈ jobKeys ps := by
      by_cases left : p.1.2 ∈ jobKeys ps
      · exact Or.inl left
      · exact Or.inr (by simpa [free,left] using h)
    simpa [choose,live,h] using blocked

private theorem fold_covers {todo ps : List Job} {p : Job}
    (listed : p ∈ todo) (live : candidate p = true) :
    p.1.2 ∈ jobKeys (todo.foldl choose ps) ∨ p.2.2 ∈ jobKeys (todo.foldl choose ps) := by
  induction todo generalizing ps with
  | nil => simp at listed
  | cons q rest ih =>
    rcases List.mem_cons.mp listed with rfl | tail
    · exact (choose_covers (ps := ps) live).imp (fun h => keys_fold h rest) (fun h => keys_fold h rest)
    · exact ih tail

theorem greedy_maximal {ts : State} {p : Job} (listed : p ∈ proposals ts) (live : candidate p = true) :
    p.1.2 ∈ jobKeys (greedy ts) ∨ p.2.2 ∈ jobKeys (greedy ts) :=
  fold_covers listed live

def advance (cap : Nat) (ts : State) : State :=
  match attempt ts (greedy ts) with
  | some out => if bits out ≤ cap then out else ts
  | none => ts

theorem advance_exact (cap : Nat) (ts : State) :
    Satisfiable (eraseKeys (advance cap ts)) ↔ Satisfiable (eraseKeys ts) := by
  unfold advance
  split
  · rename_i a known
    split
    · exact attempt_exact known
    · rfl
  · rfl

theorem advance_bound (cap : Nat) (ts : State) : bits (advance cap ts) ≤ max cap (bits ts) := by
  unfold advance
  split
  · split
    · rename_i fit
      exact fit.trans (Nat.le_max_left ..)
    · exact Nat.le_max_right ..
  · exact Nat.le_max_right ..

theorem advance_path_bound {cap : Nat} {ts : State} (fits : bits ts ≤ cap)
    {out : State} (hit : attempt ts (greedy ts) = some out) (small : bits out ≤ cap) :
    ∀ b ∈ prefixes ts (ordered ts (greedy ts)), bits b ≤ cap := by
  obtain ⟨ready,rfl⟩ := attempt_eq hit
  intro b hb
  exact (ordered_peak ready _ hb).trans (max_le fits small)

def runWithin (cap : Nat) (ts : State) : State := (advance cap)^[ts.length] ts

theorem advance_shortens_if_changed {cap : Nat} {ts : State} (changed : advance cap ts ≠ ts) :
    (advance cap ts).length < ts.length := by
  cases h : attempt ts (greedy ts) with
  | none => exact (changed (by simp [advance,h])).elim
  | some out =>
    by_cases allowed : bits out ≤ cap
    · have step : advance cap ts = out := by simp [advance,h,allowed]
      obtain ⟨ready, eq⟩ := attempt_eq h
      have forms := run_length (ready_perm ready (ordered_perm ts (greedy ts)).symm)
      have nonempty : ordered ts (greedy ts) ≠ [] := by
        intro empty
        exact changed (step.trans (by simpa [empty,run] using eq))
      have pos : 0 < (ordered ts (greedy ts)).length :=
        List.length_pos_iff.mpr nonempty
      rw [step,eq]
      omega
    · exact (changed (by simp [advance,h,allowed])).elim

theorem halted_nonempty_batch {cap : Nat} {ts : State} (unique : Keyed ts)
    (nonempty : greedy ts ≠ []) (halted : advance cap ts = ts) :
    ∃ out, attempt ts (greedy ts) = some out ∧ cap < bits out ∧
      ∀ qs, (greedy ts).Perm qs → ∃ b ∈ prefixes ts qs, cap < bits b := by
  have ready := greedy_ready unique
  have hit := attempt_complete ready
  have order := ordered_perm ts (greedy ts)
  have size := run_length (ready_perm ready order.symm)
  have jobs : 0 < (ordered ts (greedy ts)).length := by
    rw [order.length_eq]
    exact List.length_pos_iff.mpr nonempty
  have overflow : cap < bits (run ts (ordered ts (greedy ts))) := by
    by_contra! fits
    have atRoot : run ts (ordered ts (greedy ts)) = ts := by
      simpa [advance,hit,fits] using halted
    rw [atRoot] at size
    omega
  exact ⟨_,hit,overflow,fun _ h => no_reordering_fits hit overflow h⟩

theorem run_within_fixed (cap : Nat) (ts : State) :
    advance cap (runWithin cap ts) = runWithin cap ts := by
  have once_fixed {t : State} (stable : advance cap t = t) (n : Nat) :
      (advance cap)^[n] t = t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,stable]
  have done (n : Nat) (t : State) (enough : t.length ≤ n) :
      advance cap ((advance cap)^[n] t) = (advance cap)^[n] t := by
    induction n generalizing t with
    | zero =>
      change advance cap t = t
      by_contra h
      have shorter := advance_shortens_if_changed h
      omega
    | succ n ih =>
      by_cases stable : advance cap t = t
      · rw [once_fixed stable,stable]
      · have smaller := advance_shortens_if_changed stable
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact done ts.length ts (Nat.le_refl _)

theorem run_within_exact (cap : Nat) (ts : State) :
    Satisfiable (eraseKeys (runWithin cap ts)) ↔ Satisfiable (eraseKeys ts) := by
  have aux (n : Nat) : Satisfiable (eraseKeys ((advance cap)^[n] ts)) ↔ Satisfiable (eraseKeys ts) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact aux _

theorem iterates_bound (cap : Nat) (ts : State) (n : Nat) :
    bits ((advance cap)^[n] ts) ≤ max cap (bits ts) := by
  induction n with
  | zero => exact Nat.le_max_right ..
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_bound _ _).trans (max_le (Nat.le_max_left ..) ih)

private abbrev F := encFactor
private abbrev S := encState
private abbrev T := encCell
private abbrev J := encJob
private abbrev L := encList J
private abbrev U := encUnary
private abbrev D := encPair U S
private abbrev C := encCNF
private abbrev O := encOption encBool

theorem proposals_poly : ComputableInPolyTime proposals S L := by
  let src := encPair S T
  let make := mapWithInput (f := fun (p : State × Cell) t => (p.2,t))
    (fst S T) ((fst src T).snd'.prod (snd src T))
  exact flatMapWithInput id' make

theorem candidate_poly : ComputableInPolyTime candidate J encBool := by
  let l := fst T T
  let r := snd T T
  let shared := Sparse.shared_poly.comp (l.fst'.prod r.fst')
  exact bool_and' (unary_lt' l.snd' r.snd') (bool_not.comp ((listIsEmpty' encNat).comp shared))

private theorem choose_poly :
    ComputableInPolyTime (fun p : List Job × Job => choose p.1 p.2) (encPair L J) L := by
  let chosen := fst L J
  let p := snd L J
  let used := job_keys_poly.comp chosen
  let vacant := bool_not.comp (bool_or' (contains used p.fst'.snd') (contains used p.snd'.snd'))
  exact (bool_and' (candidate_poly.comp p) vacant).ite (cons' p chosen) chosen

attribute [local irreducible] choose in
theorem greedy_poly : ComputableInPolyTime greedy S L := by
  let st := encPair encBool L
  let step := choose_poly.comp ((fst st J).snd'.prod (snd st J))
  have size := proposals_poly.polyBounded_length
  unfold greedy
  apply foldlWith_of_bounded_growth (step := fun (_ : Bool) => choose)
    (const false) proposals_poly (const []) step
    ((PolyBounded.const 2).mul size |>.add (PolyBounded.const 1))
  intro source ps p h
  have part := length_le_encList_of_mem J h
  by_cases ok : (candidate p && free ps p) = true
  · rw [choose,ite_eq_left ok]
    change (encList J (p :: ps)).length ≤
      (encList J ps).length + (2 * (encList J (proposals source)).length + 1)
    simp only [encList_cons,List.length_append,length_frame]
    omega
  · rw [choose,ite_eq_right ok]
    exact Nat.le_add_right ..

theorem bits_poly : ComputableInPolyTime bits S U := encoding_length S

attribute [local irreducible] attempt greedy bits in
theorem advance_poly :
    ComputableInPolyTime (fun p : Nat × State => advance p.1 p.2) D S := by
  let root := snd U S
  let proposed := attempt_poly.comp (root.prod (greedy_poly.comp root))
  let ctx := fst D S
  let out := snd D S
  let within := unary_le' (bits_poly.comp out) ctx.fst'
  let use := within.ite out ctx.snd'
  let machine := optionElimWithInput (body := fun (p : Nat × State) s =>
      if decide (bits s ≤ p.1) then s else p.2) proposed root use
  apply machine.of_enc_eq
  intro p
  cases h : attempt p.2 (greedy p.2) with
  | none => simp [advance,h,Function.comp_apply]
  | some out =>
    by_cases fit : bits out ≤ p.1 <;> simp [advance,h,fit,Function.comp_apply]

attribute [local irreducible] advance in
theorem run_within_poly :
    ComputableInPolyTime (fun p : Nat × State => runWithin p.1 p.2) D S := by
  let root := snd U S
  let cap := fst U S
  let count := (length_list T).comp root
  have budget : PolyBounded (fun p => (D p).length) (fun p => p.1 + bits p.2) := by
    apply PolyBounded.self.mono
    intro p
    change p.1 + (S p.2).length ≤ (D p).length
    rw [length_encPair]
    change p.1 + (S p.2).length ≤ 2 * (encUnary p.1).length + 1 + (S p.2).length
    simp only [encUnary_apply,List.length_replicate]
    omega
  unfold runWithin
  exact iterateWith (step := advance) cap count root advance_poly budget
    (fun p n _ => (iterates_bound ..).trans (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)))

def finishFrom (ts : State) : Option Bool :=
  Join.solve (eraseKeys (runWithin (2 * bits ts) ts))

theorem finish_from_exact {ts : State} {b : Bool} (hit : finishFrom ts = some b) :
    b = true ↔ Satisfiable (eraseKeys ts) :=
  (Join.solve_exact hit).trans (run_within_exact _ _)

theorem finish_from_poly : ComputableInPolyTime finishFrom S O := by
  let budget := unary_mul' (const 2) bits_poly
  exact Join.solve_poly.comp (erase_keys_poly.comp (run_within_poly.comp (budget.prod id')))

def raw (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then
    finishFrom (initial (Sparse.run (Join.fromCNF f)))
  else some false

theorem raw_exact {f : CNF Nat} {b : Bool} (hit : raw f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · have width := (width_iff _).mp narrow
    have known : finishFrom (initial (Sparse.run (Join.fromCNF f))) = some b :=
      by simpa [raw,narrow] using hit
    have exactModel := finish_from_exact known
    rw [initial_erase] at exactModel
    exact exactModel.trans ((Sparse.run_exact _).trans
      ((exists_congr (Join.from_cnf_exact width)).trans (and_iff_right width).symm))
  · rw [raw,ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun h => Bool.noConfusion h,fun h => (narrow ((width_iff _).mpr h.1)).elim⟩

attribute [local irreducible] finishFrom initial Sparse.run Join.fromCNF in
theorem raw_poly : ComputableInPolyTime raw C O := by
  let reduce := initial_poly.comp (Sparse.run_poly.comp Join.from_cnf_poly)
  exact width_poly.ite (finish_from_poly.comp reduce) (const (some false))

def solve (s k : Nat) (f : CNF Nat) : Option Bool :=
  (raw f).orElse (fun _ => Permutation.attempt s k f)

theorem solve_exact {s k : Nat} {f : CNF Nat} {b : Bool} (hit : solve s k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : raw f with
  | none => exact Permutation.attempt_exact (by simpa [solve,h] using hit)
  | some r => exact raw_exact (h.trans (by simpa [solve,h] using hit))

theorem solve_preserves {s k : Nat} {f : CNF Nat} {b : Bool}
    (old : Permutation.attempt s k f = some b) : solve s k f = some b := by
  cases fresh : raw f with
  | none => simp [solve,fresh,old]
  | some r =>
    have same : r = b := Bool.eq_iff_iff.mpr ((raw_exact fresh).trans (Permutation.attempt_exact old).symm)
    simp [solve,fresh,same]

attribute [local irreducible] raw Permutation.attempt in
theorem solve_poly (s k : Nat) : ComputableInPolyTime (solve s k) C O := by
  let sure := (optionSome encBool).comp (snd C encBool)
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    raw_poly (Permutation.attempt_poly s k) sure
  apply machine.of_enc_eq
  intro f
  cases h : raw f <;> simp [solve,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged
