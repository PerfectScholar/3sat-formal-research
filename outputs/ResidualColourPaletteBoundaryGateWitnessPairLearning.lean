import ResidualColourPaletteBoundaryGateWitnessClosure

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairLearning

open Cslib.Logic.PL
open Support (Bank Setup Scope Table)
open WitnessPairSeparator (Labels Pins)
open WitnessSplit (Covered)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Edges := List Pins

def edges (q : Labels) : Edges :=
  WitnessPairSeparator.admissible
    (q.1,(WitnessSplit.viable (q.1,q.2.1),WitnessSplit.viable (q.1,q.2.2)))

def hits (c : Clause Nat) (e : Pins) : Bool := c.contains e.1 || c.contains e.2

def covers (q : Edges × Clause Nat) : Bool := q.1.all (hits q.2)

def missing (q : Edges × Literal Nat) : Option Pins :=
  q.1.find? fun e => !hits [q.2] e

def through (q : Edges × Literal Nat) : CNF Nat :=
  (missing q).elim [[q.2]] fun e => [[q.2,e.1],[q.2,e.2]]

def guesses (es : Edges) : CNF Nat :=
  (es.find? fun _ => true).elim [[]] fun e => through (es,e.1) ++ through (es,e.2)

def cuts (es : Edges) : CNF Nat := (guesses es).filter fun c => covers (es,c)

def pairCuts (q : Labels) : CNF Nat := cuts (edges q)

def conclusions (s : Scope) : CNF Nat :=
  s.2.flatMap fun r => s.2.flatMap fun c => pairCuts (s.1,(r,c))

def learned (s : Scope) : CNF Nat :=
  (conclusions (s.1,s.2.dedup)).dedup.map (List.map WitnessBinary.offer)

def strengthen (s : Scope) : CNF Nat := WitnessBinary.formula s ++ learned s

theorem edges_exact {q : Labels} {e : Pins} : e ∈ edges q ↔
    e.1 ∈ q.2.1 ∧ e.2 ∈ q.2.2 ∧
      Support.allowedPair q.1 e.1 e.1 = true ∧ Support.allowedPair q.1 e.2 e.2 = true ∧
      Support.allowedPair q.1 e.1 e.2 = true ∧ Support.allowedPair q.1 e.2 e.1 = true := by
  simp only [edges,WitnessPairSeparator.admissible_exact,WitnessSplit.viable,List.mem_filter,
    WitnessSeparator.compatibleWith,Bool.and_eq_true]
  tauto

theorem covers_exact (es : Edges) (c : Clause Nat) :
    covers (es,c) = true ↔ ∀ e ∈ es,e.1 ∈ c ∨ e.2 ∈ c := by
  simp only [covers,hits,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem]

theorem cuts_sound {es : Edges} {c : Clause Nat} (inCuts : c ∈ cuts es) :
    ∀ e ∈ es,e.1 ∈ c ∨ e.2 ∈ c :=
  (covers_exact _ _).mp (List.mem_filter.mp inCuts).2

private theorem two_names {c : Clause Nat} {u v : Literal Nat} (short : c.length ≤ 2)
    (hu : u ∈ c) (hv : v ∈ c) (diff : u ≠ v) : c ⊆ [u,v] := by
  rcases c with _ | ⟨a,_ | ⟨b,rest⟩⟩
  · exact (List.not_mem_nil hu).elim
  · exact (diff ((List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm)).elim
  · have done : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at short
      omega
    subst rest
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (diff rfl).elim
    · exact fun _ h => h
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      exact hp.symm
    · exact (diff rfl).elim

private theorem through_complete {es : Edges} {c : Clause Nat} {u : Literal Nat}
    (length : c.length ≤ 2) (used : u ∈ c) (all : ∀ e ∈ es,e.1 ∈ c ∨ e.2 ∈ c) :
    ∃ d ∈ through (es,u),d ⊆ c ∧ (∀ e ∈ es,e.1 ∈ d ∨ e.2 ∈ d) := by
  cases h : missing (es,u) with
  | none =>
    refine ⟨[u],by simp [through,h],fun p hp => List.mem_singleton.mp hp ▸ used,?_⟩
    intro e he
    have no := List.find?_eq_none.mp h e he
    have hit : hits [u] e = true := by
      cases v : hits [u] e <;> simp_all [missing]
    exact (Bool.or_eq_true_iff.mp hit).imp List.contains_iff_mem.mp List.contains_iff_mem.mp
  | some e =>
    have found : es.find? (fun e => !hits [u] e) = some e := h
    have avoid : (!hits [u] e) = true := List.find?_some (p := fun e => !hits [u] e) found
    have awayL : u ≠ e.1 := by
      intro eq
      simp [eq,hits] at avoid
    have awayR : u ≠ e.2 := by
      intro eq
      simp [eq,hits] at avoid
    have usedEdge := List.mem_of_find?_eq_some found
    rcases all e usedEdge with left | right
    · refine ⟨[u,e.1],by simp [through,h],?_,?_⟩
      · exact fun p hp => (List.mem_cons.mp hp).elim (fun eq => eq.symm ▸ used)
          (fun hp => (List.mem_singleton.mp hp).symm ▸ left)
      · intro edge he
        have sub := two_names length used left awayL
        exact (all edge he).imp (fun h => sub h) (fun h => sub h)
    · refine ⟨[u,e.2],by simp [through,h],?_,?_⟩
      · exact fun p hp => (List.mem_cons.mp hp).elim (fun eq => eq.symm ▸ used)
          (fun hp => (List.mem_singleton.mp hp).symm ▸ right)
      · intro edge he
        have sub := two_names length used right awayR
        exact (all edge he).imp (fun h => sub h) (fun h => sub h)

theorem cuts_complete {es : Edges} {c : Clause Nat} (length : c.length ≤ 2)
    (all : ∀ e ∈ es,e.1 ∈ c ∨ e.2 ∈ c) : ∃ d ∈ cuts es,d ⊆ c := by
  cases h : es.find? (fun _ => true) with
  | none =>
    have empty : es = [] := by
      cases es with
      | nil => rfl
      | cons a as => simp at h
    subst es
    exact ⟨[],by simp [cuts,guesses,covers],fun _ hp => (List.not_mem_nil hp).elim⟩
  | some e =>
    have usedEdge := List.mem_of_find?_eq_some h
    rcases all e usedEdge with left | right
    · obtain ⟨d,hd,sub,valid⟩ := through_complete length left all
      refine ⟨d,List.mem_filter.mpr ⟨?_,(covers_exact _ _).mpr valid⟩,sub⟩
      simpa only [guesses,h,Option.elim_some] using List.mem_append_left (through (es,e.2)) hd
    · obtain ⟨d,hd,sub,valid⟩ := through_complete length right all
      refine ⟨d,List.mem_filter.mpr ⟨?_,(covers_exact _ _).mpr valid⟩,sub⟩
      simpa only [guesses,h,Option.elim_some] using List.mem_append_right (through (es,e.1)) hd

private theorem through_width {es : Edges} {u : Literal Nat} {d : Clause Nat}
    (used : d ∈ through (es,u)) : d.length ≤ 2 := by
  cases h : missing (es,u) with
  | none =>
    have eq : d = [u] := by simpa [through,h] using used
    subst d
    exact Nat.succ_le_succ (Nat.zero_le 1)
  | some e =>
    have eq : d = [u,e.1] ∨ d = [u,e.2] := by simpa [through,h] using used
    rcases eq with rfl | rfl <;> exact le_rfl

theorem cuts_width {es : Edges} {c : Clause Nat} (used : c ∈ cuts es) : c.length ≤ 2 := by
  have candidate := (List.mem_filter.mp used).1
  cases h : es.find? (fun _ => true) with
  | none =>
    have eq : c = [] := by simpa [guesses,h] using candidate
    subst c
    decide
  | some e =>
    rw [guesses,h,Option.elim_some,List.mem_append] at candidate
    exact candidate.elim through_width through_width

theorem cuts_length (es : Edges) : (cuts es).length ≤ 4 := by
  have passes (u : Literal Nat) : (through (es,u)).length ≤ 2 := by
    cases h : missing (es,u) <;> simp [through,h]
  apply (List.length_filter_le ..).trans
  cases h : es.find? (fun _ => true) with
  | none => simp [guesses,h]
  | some e =>
    simp only [guesses,h,Option.elim_some,List.length_append]
    exact Nat.add_le_add (passes e.1) (passes e.2)

def Joint (q : Labels) (c : Clause Nat) : Prop :=
  ∀ selected : Clause Nat, Witness.clique (q.1,selected) = true →
    (∃ p ∈ q.2.1,p ∈ selected) → (∃ p ∈ q.2.2,p ∈ selected) → ∃ p ∈ c,p ∈ selected

theorem joint_iff (q : Labels) (c : Clause Nat) :
    Joint q c ↔ ∀ e ∈ edges q,e.1 ∈ c ∨ e.2 ∈ c := by
  constructor
  · intro property e he
    obtain ⟨left,right,selfL,selfR,forward,back⟩ := edges_exact.mp he
    have ok : Witness.clique (q.1,[e.1,e.2]) = true := by
      apply (Witness.clique_exact _).mpr
      intro p hp r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hr
      rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> assumption
    obtain ⟨p,hp,used⟩ := property [e.1,e.2] ok
      ⟨e.1,left,List.mem_cons_self⟩ ⟨e.2,right,List.mem_cons_of_mem _ List.mem_cons_self⟩
    rcases List.mem_cons.mp used with same | endMem
    · exact Or.inl (same ▸ hp)
    · exact Or.inr (List.mem_singleton.mp endMem ▸ hp)
  · intro property selected clique ⟨p,hp,hps⟩ ⟨r,hr,hrs⟩
    have together := (Witness.clique_exact _).mp clique
    have e : (p,r) ∈ edges q := edges_exact.mpr
      ⟨hp,hr,together p hps p hps,together r hrs r hrs,together p hps r hrs,together r hrs p hps⟩
    exact (property (p,r) e).elim (fun hit => ⟨p,hit,hps⟩) (fun hit => ⟨r,hit,hrs⟩)

theorem pair_cuts_exact {q : Labels} {c : Clause Nat} (length : c.length ≤ 2) :
    Joint q c ↔ ∃ d ∈ pairCuts q,d ⊆ c := by
  rw [joint_iff]
  exact ⟨cuts_complete length,fun ⟨d,hd,sub⟩ e he =>
    (cuts_sound (es := edges q) hd e he).imp (fun h => sub h) (fun h => sub h)⟩

private theorem pair_count (t : Table) (r : Clause Nat) (rs : CNF Nat) :
    (rs.flatMap fun c => pairCuts (t,(r,c))).length ≤ rs.length * 4 := by
  induction rs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have head := cuts_length (edges (t,(r,c)))
    unfold pairCuts at *
    omega

theorem conclusions_length (s : Scope) :
    (conclusions s).length ≤ s.2.length * (s.2.length * 4) := by
  have bound (rs : CNF Nat) :
      (rs.flatMap fun r => s.2.flatMap fun c => pairCuts (s.1,(r,c))).length ≤
        rs.length * (s.2.length * 4) := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have row := pair_count s.1 r s.2
      omega
  exact bound s.2

theorem learned_length (s : Scope) :
    (learned s).length ≤ s.2.dedup.length * (s.2.dedup.length * 4) := by
  simp only [learned,List.length_map]
  exact (List.dedup_sublist _).length_le.trans (conclusions_length (s.1,s.2.dedup))

private theorem selected_pair_allowed {s : Scope} {a : Nat → Bool}
    (model : (WitnessBinary.formula s).eval a = true) {p q : Literal Nat}
    (hp : p ∈ s.2.flatten) (hq : q ∈ s.2.flatten) (onP : a (WitnessBinary.name p) = true)
    (onQ : a (WitnessBinary.name q) = true) : Support.allowedPair s.1 p q = true := by
  cases bad : Support.allowedPair s.1 p q
  · have denied : WitnessBinary.forbid (p,q) ∈ WitnessBinary.constraints (s.1,WitnessBinary.alphabet s.2) :=
      List.mem_flatMap.mpr ⟨p,WitnessBinary.alphabet_mem.mpr hp,List.mem_map_of_mem
        (List.mem_filter.mpr ⟨WitnessBinary.alphabet_mem.mpr hq,by simp [bad]⟩)⟩
    have clause := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_right _ denied)
    rw [Clause.eval_eq_true_iff] at clause
    simp [WitnessBinary.forbid,onP,onQ] at clause
  · rfl

private theorem offered {s : Scope} {a : Nat → Bool} (model : (WitnessBinary.formula s).eval a = true)
    {r : Clause Nat} (hr : r ∈ s.2) : ∃ p ∈ r,a (WitnessBinary.name p) = true := by
  have yes := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_left _
    (List.mem_map_of_mem (f := List.map WitnessBinary.offer) hr))
  obtain ⟨p,hp,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  exact ⟨v,hv,on⟩

theorem learned_eval {s : Scope} {a : Nat → Bool} (model : (WitnessBinary.formula s).eval a = true) :
    (learned s).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro row used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
  obtain ⟨r1,hr1,pair⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hd)
  obtain ⟨r2,hr2,inCuts⟩ := List.mem_flatMap.mp pair
  have in1 := List.mem_dedup.mp hr1
  have in2 := List.mem_dedup.mp hr2
  obtain ⟨p,hp,onP⟩ := offered model in1
  obtain ⟨q,hq,onQ⟩ := offered model in2
  have pFlat : p ∈ s.2.flatten := List.mem_flatten.mpr ⟨r1,in1,hp⟩
  have qFlat : q ∈ s.2.flatten := List.mem_flatten.mpr ⟨r2,in2,hq⟩
  have edge : (p,q) ∈ edges (s.1,(r1,r2)) := edges_exact.mpr ⟨hp,hq,
    selected_pair_allowed model pFlat pFlat onP onP,selected_pair_allowed model qFlat qFlat onQ onQ,
    selected_pair_allowed model pFlat qFlat onP onQ,selected_pair_allowed model qFlat pFlat onQ onP⟩
  apply (Clause.eval_eq_true_iff ..).mpr
  rcases cuts_sound inCuts _ edge with left | right
  · exact ⟨WitnessBinary.offer p,List.mem_map_of_mem left,onP⟩
  · exact ⟨WitnessBinary.offer q,List.mem_map_of_mem right,onQ⟩

theorem strengthen_eval (s : Scope) (a : Nat → Bool) :
    (strengthen s).eval a = (WitnessBinary.formula s).eval a := by
  rw [strengthen,CNF.eval_append,Bool.eq_iff_iff,Bool.and_eq_true]
  exact ⟨And.left,fun h => ⟨h,learned_eval h⟩⟩

theorem strengthen_exact (s : Scope) : (strengthen s).Satisfiable ↔ Covered s.1 s.2 := by
  rw [← WitnessBinary.formula_exact s]
  simp only [CNF.Satisfiable,strengthen_eval]

theorem learned_width {s : Scope} {r : Clause Nat} (used : r ∈ learned s) : r.length ≤ 2 := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
  obtain ⟨r1,_,part⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hd)
  obtain ⟨r2,_,valid⟩ := List.mem_flatMap.mp part
  rw [List.length_map]
  exact cuts_width valid

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairLearning
