import ResidualContextGroundSeparatorClosureNative

/-! Keep certified boundary units in a fixed catalog, even when a representation grows. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Units

open Cslib.Logic.PL Function
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1000000
attribute [local irreducible] Separator.side Separator.packets ContextGround.rewrite
  Closure.solveDecoded Closure.solveCNF Raw.decode

def catalog (s : Mixed) : Clause Nat := (Split.candidates s).flatMap ContextGround.alternatives

theorem mem_catalog {s : Mixed} {l : Lit} : l ∈ catalog s ↔ l.1 ∈ Split.candidates s := by
  have onName (v : Nat) : l ∈ ContextGround.alternatives v ↔ l.1 = v := by
    rcases l with ⟨x,b⟩
    cases b <;> simp [ContextGround.alternatives]
  simp only [catalog,List.mem_flatMap,onName]
  exact ⟨fun ⟨_,used,eq⟩ => eq ▸ used,fun used => ⟨_,used,rfl⟩⟩

theorem catalog_length (s : Mixed) : (catalog s).length = 2 * (Split.candidates s).length := by
  unfold catalog
  induction Split.candidates s with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons,List.length_append,ContextGround.alternatives,List.length_cons,List.length_nil,
      ih]
    omega

def emit (v : Nat) (p : Profile) : Clause Nat := (forbid v p).flatten

theorem emit_mem {v : Nat} {p : Profile} {l : Lit} : l ∈ emit v p ↔
    (l = (v,true) ∧ p.1 = some false) ∨ (l = (v,false) ∧ p.2 = some false) := by
  by_cases low : p.1 = some false <;> by_cases high : p.2 = some false <;>
    simp [emit,forbid,low,high]

def observe (rank cap held width : Nat) (q : Query) : Clause Nat :=
  let ps := packets q
  emit q.2 (side rank cap held width q.2 ps false,side rank cap held width q.2 ps true)

theorem observe_mem {rank cap held width : Nat} {q : Query} {l : Lit} :
    l ∈ observe rank cap held width q ↔ l.1 = q.2 ∧
      side rank cap held width q.2 (packets q) (!l.2) = some false := by
  rw [observe,emit_mem]
  rcases l with ⟨v,b⟩
  cases b <;> simp

def Model (s : Mixed) (a : Nat → Bool) : Prop := s.1.Holds a ∧ s.2.eval a = true

theorem observe_sound {rank cap held width : Nat} {q : Query} {l : Lit} {a : Nat → Bool}
    (seen : l ∈ observe rank cap held width q) (model : Model q.1 a) : a l.1 = l.2 := by
  obtain ⟨atCut,rejected⟩ := observe_mem.mp seen
  have no (wrong : a q.2 = !l.2) : False :=
    Bool.false_ne_true ((side_exact rejected).mpr ⟨a,model.1,model.2,wrong⟩)
  rw [atCut]
  cases h : l.2 <;> cases value : a q.2 <;> first | rfl | exact (no (by simp [h,value])).elim

def render (s : Mixed) (known : Clause Nat) : Mixed := ContextGround.rewrite s known

theorem render_exact (s : Mixed) (known : Clause Nat) (a : Nat → Bool) :
    Model (render s known) a ↔ Model s a ∧ ∀ l ∈ known,a l.1 = l.2 :=
  (ContextGround.rewrite_exact s known a).trans and_assoc.symm

def scanOffers (rank cap held width : Nat) (s : Mixed) (names : List Nat) (known : Clause Nat) : Clause Nat :=
  let current := render s known
  names.flatMap fun v => observe rank cap held width (current,v)

def offers (rank cap held width : Nat) (s : Mixed) (known : Clause Nat) : Clause Nat :=
  scanOffers rank cap held width s (Split.candidates s) known

theorem offers_scoped {rank cap held width : Nat} {s : Mixed} {known : Clause Nat} :
    offers rank cap held width s known ⊆ catalog s := by
  intro l hl
  obtain ⟨v,hv,seen⟩ := List.mem_flatMap.mp hl
  apply mem_catalog.mpr
  rwa [(observe_mem.mp seen).1]

theorem offers_sound {rank cap held width : Nat} {s : Mixed} {known : Clause Nat} {a : Nat → Bool}
    (model : Model (render s known) a) : ∀ l ∈ offers rank cap held width s known,a l.1 = l.2 := by
  intro l hl
  obtain ⟨v,_,seen⟩ := List.mem_flatMap.mp hl
  exact observe_sound (q := (render s known,v)) seen model

def collect (tokens known fresh : Clause Nat) : Clause Nat :=
  tokens.filter fun l => known.contains l || fresh.contains l

def advance (rank cap held width : Nat) (s : Mixed) (known : Clause Nat) : Clause Nat :=
  collect (catalog s) known (offers rank cap held width s known)

theorem advance_mem {rank cap held width : Nat} {s : Mixed} {known : Clause Nat} {l : Lit} :
    l ∈ advance rank cap held width s known ↔ l ∈ catalog s ∧
      (l ∈ known ∨ l ∈ offers rank cap held width s known) := by
  simp only [advance,collect,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]

theorem advance_sublist (rank cap held width : Nat) (s : Mixed) (known : Clause Nat) :
    (advance rank cap held width s known).Sublist (catalog s) := List.filter_sublist

theorem advance_keeps {rank cap held width : Nat} {s : Mixed} {known : Clause Nat}
    (used : known.Sublist (catalog s)) : known.Sublist (advance rank cap held width s known) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨known,used,(List.filter_eq_self.mpr ?_).symm⟩
  intro l hl
  simp [hl]

theorem advance_exact (rank cap held width : Nat) (s : Mixed) (known : Clause Nat)
    (used : known.Sublist (catalog s)) (a : Nat → Bool) :
    Model (render s (advance rank cap held width s known)) a ↔ Model (render s known) a := by
  constructor
  · intro model
    obtain ⟨base,pins⟩ := (render_exact ..).mp model
    exact (render_exact ..).mpr ⟨base,fun l hl => pins l (advance_mem.mpr ⟨used.subset hl,.inl hl⟩)⟩
  · intro model
    obtain ⟨base,pins⟩ := (render_exact ..).mp model
    refine (render_exact ..).mpr ⟨base,fun l hl => ?_⟩
    exact (advance_mem.mp hl).2.elim (pins l) (offers_sound model l)

def atRound (rank cap held width : Nat) (s : Mixed) (i : Nat) : Clause Nat :=
  (advance rank cap held width s)^[i] []

theorem round_succ (rank cap held width : Nat) (s : Mixed) (i : Nat) :
    atRound rank cap held width s (i+1) = advance rank cap held width s (atRound rank cap held width s i) :=
  Function.iterate_succ_apply' ..

theorem round_sublist (rank cap held width : Nat) (s : Mixed) (i : Nat) :
    (atRound rank cap held width s i).Sublist (catalog s) := by
  cases i
  · exact List.nil_sublist _
  · rw [round_succ]
    exact advance_sublist ..

theorem round_mono (rank cap held width : Nat) (s : Mixed) {i j : Nat} (le : i ≤ j) :
    (atRound rank cap held width s i).Sublist (atRound rank cap held width s j) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | @step k _ ih => rw [round_succ]; exact ih.trans (advance_keeps (round_sublist rank cap held width s k))

theorem round_exact (rank cap held width : Nat) (s : Mixed) (i : Nat) (a : Nat → Bool) :
    Model (render s (atRound rank cap held width s i)) a ↔ Model s a := by
  induction i with
  | zero => simp [atRound,render_exact]
  | succ i ih => rw [round_succ,advance_exact rank cap held width _ _ (round_sublist ..),ih]

def fuel (s : Mixed) : Nat := (catalog s).length

def close (rank cap held width : Nat) (s : Mixed) : Clause Nat :=
  atRound rank cap held width s (fuel s)

private theorem length_of_changing (rank cap held width : Nat) (s : Mixed) (i : Nat)
    (changes : advance rank cap held width s (atRound rank cap held width s i) ≠ atRound rank cap held width s i) :
    i ≤ (atRound rank cap held width s i).length := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have before : advance rank cap held width s (atRound rank cap held width s i) ≠ atRound rank cap held width s i := by
      intro still
      apply changes
      rw [round_succ,still,still]
    have sub := advance_keeps (rank := rank) (cap := cap) (held := held) (width := width)
      (round_sublist rank cap held width s i)
    have grows := Nat.lt_of_not_ge fun le => before (sub.eq_of_length_le le).symm
    rw [round_succ]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih before) grows)

theorem close_fixed (rank cap held width : Nat) (s : Mixed) :
    advance rank cap held width s (close rank cap held width s) = close rank cap held width s := by
  by_contra different
  have consumed := length_of_changing rank cap held width s (fuel s) different
  have within := (advance_sublist rank cap held width s (close rank cap held width s)).length_le
  have keeps := advance_keeps (rank := rank) (cap := cap) (held := held) (width := width)
    (round_sublist rank cap held width s (fuel s))
  exact different (keeps.eq_of_length_le (within.trans consumed)).symm

theorem close_complete_for_offers (rank cap held width : Nat) (s : Mixed) :
    offers rank cap held width s (close rank cap held width s) ⊆ close rank cap held width s := by
  intro l hl
  rw [← close_fixed rank cap held width s]
  exact advance_mem.mpr ⟨offers_scoped hl,.inr hl⟩

theorem close_keeps_first_offer {rank cap held width : Nat} {s : Mixed} {l : Lit}
    (seen : l ∈ offers rank cap held width s []) : l ∈ close rank cap held width s := by
  have h : l ∈ catalog s := offers_scoped seen
  have first : l ∈ atRound rank cap held width s 1 := advance_mem.mpr ⟨h,.inr seen⟩
  exact (round_mono rank cap held width s (List.length_pos_of_mem h)).subset first

theorem close_model (rank cap held width : Nat) (s : Mixed) (a : Nat → Bool) :
    Model (render s (close rank cap held width s)) a ↔ Model s a := round_exact ..

theorem close_empty_of_two_sided (rank cap held width : Nat) (s : Mixed)
    (feasible : ∀ v ∈ Split.candidates s, ∀ b, Admits (s,v) b) : close rank cap held width s = [] := by
  have empty : advance rank cap held width s [] = [] := by
    cases h : advance rank cap held width s [] with
    | nil => rfl
    | cons l tail =>
      have has : l ∈ advance rank cap held width s [] := by rw [h]; exact List.mem_cons_self
      obtain ⟨listed,prior | fresh⟩ := advance_mem.mp has
      · exact (List.not_mem_nil prior).elim
      · obtain ⟨a,h₁,h₂,hb⟩ := feasible l.1 (mem_catalog.mp listed) (!l.2)
        have model := (render_exact s [] a).mpr ⟨⟨h₁,h₂⟩,fun _ none => (List.not_mem_nil none).elim⟩
        have found := offers_sound model l fresh
        change a l.1 = !l.2 at hb
        have clash := found.symm.trans hb
        cases b : l.2 <;> simp [b] at clash
  exact Function.iterate_fixed empty (fuel s)

abbrev Plan := Mixed × List Nat × Clause Nat

def plan (s : Mixed) : Plan :=
  let names := Split.candidates s
  (s,names,names.flatMap ContextGround.alternatives)

def cycle (rank cap held width : Nat) (p : Plan) (known : Clause Nat) : Clause Nat :=
  collect p.2.2 known (scanOffers rank cap held width p.1 p.2.1 known)

theorem cycle_round_sublist (rank cap held width : Nat) (p : Plan) (i : Nat) :
    ((cycle rank cap held width p)^[i] []).Sublist p.2.2 := by
  cases i
  · exact List.nil_sublist _
  · rw [Function.iterate_succ_apply']
    exact List.filter_sublist

def runPlan (rank cap held width : Nat) (p : Plan) : Clause Nat :=
  (cycle rank cap held width p)^[p.2.2.length] []

def run (rank cap held width : Nat) (s : Mixed) : Clause Nat := runPlan rank cap held width (plan s)

theorem run_eq_close (rank cap held width : Nat) (s : Mixed) :
    run rank cap held width s = close rank cap held width s := rfl

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  Closure.solveDecoded rank cap held width (render s (run rank cap held width s))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (Closure.solveCNF rank cap held width f).orElse fun _ => attempt rank cap held width (Raw.decode f)

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (h : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  rw [attempt,run_eq_close] at h
  exact (Closure.solve_decoded_exact h).trans (exists_congr (close_model rank cap held width s))

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at h
  cases prev : Closure.solveCNF rank cap held width f with
  | none =>
    rw [prev,Option.orElse_none] at h
    exact (attempt_exact h).trans (Raw.decode_sat f)
  | some a =>
    rw [prev,Option.orElse_some,Option.some.injEq] at h
    subst a
    exact Closure.solve_cnf_exact prev

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : Closure.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  rw [solveCNF,h,Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Units
