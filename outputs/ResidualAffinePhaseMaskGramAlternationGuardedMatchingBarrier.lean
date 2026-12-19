import ResidualAffinePhaseMaskGramAlternationGuardedEnvelopeNative

/-! A matching of wide clauses has full affine span on every exterior
pinned slice. This makes single-guard envelope refinement stationary when
each binary cofactor is such a matching. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope.MatchingBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 1600000

def Wide (c : Row) : Prop :=
  ∃ l ∈ c, ∃ r ∈ c, l.1 ≠ r.1

def Matching (f : CNF Nat) : Prop :=
  (∀ c ∈ f, Wide c) ∧
    ∀ c ∈ f, ∀ d ∈ f, c ≠ d → ∀ l ∈ c, ∀ r ∈ d, l.1 ≠ r.1

private def chosen (skip : Nat) (c : Row) : Option (Literal Nat) :=
  c.find? fun l => Decidable.decide (l.1 ≠ skip)

private def Request (f : CNF Nat) (skip : Nat) (l : Literal Nat) : Prop :=
  ∃ c ∈ f, chosen skip c = some l

private theorem chosen_avoids {skip : Nat} {c : Row} {l : Literal Nat}
    (found : chosen skip c = some l) : l.1 ≠ skip :=
  decide_eq_true_eq.mp (List.find?_some (p := fun (t : Literal Nat) => Decidable.decide (t.1 ≠ skip)) found)

private theorem chosen_exists (skip : Nat) {c : Row} (wide : Wide c) :
    ∃ l, chosen skip c = some l := by
  obtain ⟨l,hl,r,hr,apart⟩ := wide
  by_cases h : l.1 = skip
  · have other : r.1 ≠ skip := fun e => apart (h.trans e.symm)
    apply Option.isSome_iff_exists.mp
    exact List.find?_isSome.mpr ⟨r,hr,decide_eq_true_eq.mpr other⟩
  · apply Option.isSome_iff_exists.mp
    exact List.find?_isSome.mpr ⟨l,hl,decide_eq_true_eq.mpr h⟩

private theorem request_used {f : CNF Nat} {skip : Nat} {l : Literal Nat}
    (h : Request f skip l) : l.1 ∈ f.vars := by
  obtain ⟨c,mem,found⟩ := h
  exact CNF.mem_vars.mpr ⟨c,mem,l.2,List.mem_of_find?_eq_some found⟩

private theorem request_consistent {f : CNF Nat} (matching : Matching f) {skip v : Nat}
    (yes : Request f skip (v,true)) (no : Request f skip (v,false)) : False := by
  obtain ⟨c,mem,first⟩ := yes
  obtain ⟨d,other,second⟩ := no
  by_cases eq : c = d
  · subst d
    rw [first] at second
    cases second
  · exact matching.2 c mem d other eq (v,true) (List.mem_of_find?_eq_some first)
      (v,false) (List.mem_of_find?_eq_some second) rfl

private theorem request_skip {f : CNF Nat} {skip : Nat} (b : Bool) :
    ¬ Request f skip (skip,b) := by
  rintro ⟨c,_,hit⟩
  exact chosen_avoids hit rfl

private noncomputable def satisfy (f : CNF Nat) (skip : Nat) (base : Assignment) : Assignment := by
  classical
  exact fun v => if Request f skip (v,true) then true else if Request f skip (v,false) then false else base v

private theorem satisfy_model {f : CNF Nat} (matching : Matching f) (skip : Nat) (base : Assignment) :
    f.eval (satisfy f skip base) = true := by
  classical
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨l,found⟩ := chosen_exists skip (matching.1 c used)
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_of_find?_eq_some found,?_⟩
  have active : Request f skip l := ⟨c,used,found⟩
  rcases l with ⟨v,b⟩
  cases b
  · have zero : ¬ Request f skip (v,true) := fun h => request_consistent matching h active
    simp [satisfy,zero,active]
  · simp [satisfy,active]

private theorem satisfy_outside {f : CNF Nat} {v : Nat} (outside : v ∉ f.vars)
    (skip : Nat) (base : Assignment) : satisfy f skip base v = base v := by
  classical
  have absent (b : Bool) : ¬ Request f skip (v,b) := fun h => outside (request_used h)
  simp [satisfy,absent]

theorem matching_extends_pin {f : CNF Nat} (matching : Matching f) {guard v : Nat} {b val : Bool}
    (away : guard ∉ f.vars) (agree : guard = v → b = val) :
    ∃ a : Assignment,a guard = b ∧ a v = val ∧ f.eval a = true := by
  classical
  let old := Function.update (fun _ : Nat => b) v val
  let a := satisfy f v old
  have fixed : a v = val := by simp [a,satisfy,request_skip,old]
  refine ⟨a,?_,fixed,satisfy_model matching v old⟩
  by_cases eq : guard = v
  · exact eq ▸ (fixed.trans (agree eq).symm)
  · simp [a,satisfy_outside away,old,Function.update_of_ne eq]

private theorem match_toggle {f : CNF Nat} (matching : Matching f) {guard : Nat} {b : Bool}
    (apart : guard ∉ f.vars) {v : Nat} (member : v ∈ f.vars) :
    ∃ x y : Assignment, x guard = b ∧ y guard = b ∧ f.eval x = true ∧ f.eval y = true ∧
      x v ≠ y v ∧ ∀ w, w ≠ v → x w = y w := by
  classical
  let x := satisfy f v (Function.update (fun _ => b) v false)
  let y := satisfy f v (Function.update (fun _ => b) v true)
  have diff : guard ≠ v := fun eq => apart (eq ▸ member)
  refine ⟨x,y,?_,?_,satisfy_model matching v _,satisfy_model matching v _,?_,?_⟩
  · simp [x,satisfy_outside apart,Function.update_of_ne diff]
  · simp [y,satisfy_outside apart,Function.update_of_ne diff]
  · simp [x,y,satisfy,request_skip]
  · intro w distinct
    simp [x,y,satisfy,Function.update_of_ne distinct]

theorem matching_spans_pinned {f : CNF Nat} {guard : Nat} {b : Bool} {F : Equations}
    (matching : Matching f) (apart : guard ∉ f.vars)
    (contains : ∀ a : Assignment, a guard = b → f.eval a = true → F.Holds a) :
    ∀ a : Assignment, a guard = b → F.Holds a := by
  classical
  intro a atGuard
  let seed := satisfy f guard a
  let patch (ns : List Nat) : Assignment := fun i => if i ∈ ns then a i else seed i
  have init : F.Holds seed :=
    contains seed (by simpa only [seed,satisfy_outside apart] using atGuard) (satisfy_model matching _ _)
  have fill (todo : List Nat) (subset : todo ⊆ f.distinctVars) : F.Holds (patch todo) := by
    induction todo with
    | nil => exact init
    | cons v vs ih =>
      have old := ih fun w mem => subset (List.mem_cons_of_mem v mem)
      have member : v ∈ f.vars := CNF.mem_distinctVars.mp (subset List.mem_cons_self)
      by_cases same : patch vs v = a v
      · have equal : patch (v::vs) = patch vs := by
          funext i
          by_cases hv : i = v
          · subst i
            simpa only [patch,List.mem_cons_self,ite_true] using same.symm
          · simp [patch,hv]
        exact equal.symm ▸ old
      · obtain ⟨x,y,hx,hy,xOn,yOn,diff,out⟩ := match_toggle (b := b) matching apart member
        have shifted := Support.twist_holds old (contains x hx xOn) (contains y hy yOn)
        have eq : Support.twist (patch vs) x y = patch (v::vs) := by
          funext i
          by_cases hi : i = v
          · subst i
            simp only [Support.twist,show patch (v::vs) v = a v by simp [patch]]
            cases before : patch vs v <;> cases after : a v <;> cases lx : x v <;> cases ly : y v <;>
              simp [before,after,lx,ly,Bool.add_eq_xor] at same diff ⊢
          · have point : patch (v::vs) i = patch vs i := by simp [patch,hi]
            rw [point]
            simp only [Support.twist,out i hi]
            cases patch vs i <;> cases y i <;> rfl
        exact eq ▸ shifted
  have everywhere : patch f.distinctVars = a := by
    funext i
    by_cases used : i ∈ f.distinctVars
    · simp [patch,used]
    · have outside : i ∉ f.vars := fun hv => used (CNF.mem_distinctVars.mpr hv)
      simp [patch,used,seed,satisfy_outside outside]
  exact everywhere ▸ fill _ (fun _ h => h)

def PhaseShape (v : Nat) (body : CNF Nat) : Prop :=
  v ∉ body.vars ∧ (∀ c ∈ body, Wide c) ∧ Matching (Implication.binary body)

private theorem binary_avoids {body : CNF Nat} {v : Nat} (away : v ∉ body.vars) :
    v ∉ (Implication.binary body).vars := by
  intro h
  obtain ⟨c,mem,b,hb⟩ := CNF.mem_vars.mp h
  exact away (CNF.mem_vars.mpr ⟨c,(List.mem_filter.mp mem).1,b,hb⟩)

theorem normalSlice_has_only_pin {f : CNF Nat} {v : Nat} {b : Bool}
    (shape : PhaseShape v (f.restrict v b)) (a : Assignment) :
    (normalizeSlice (([] : Equations),f) v b).1.Holds a ↔ a v = b := by
  let q : Query := (([] : Equations),f)
  let cut := slice q v b
  let seed := Implication.strengthen cut
  let pinOnly : Equations := [pin (v,b)]
  have exactPin (x : Assignment) : pinOnly.Holds x ↔ x v = b := by
    simp [pinOnly,AffineSystem.Holds,AffineClauseVolume.pin_holds]
  have seedBoard (x : Assignment) (bit : x v = b) : seed.1.Holds x := by
    apply (holds_append ..).mpr
    refine ⟨?_,(exactPin x).mpr bit⟩
    exact matching_spans_pinned shape.2.2 (binary_avoids shape.1)
      (fun y _ h => Implication.chart_sound (Implication.binary_width cut.2) _ h) x bit
  have stable : RankOneClosure.Stable seed pinOnly := by
    refine ⟨fun x on => seedBoard x ((exactPin x).mp on),?_⟩
    intro c used loc x on
    obtain ⟨e,law⟩ := loc
    have single : Matching [c] := by
      refine ⟨fun r hr => ?_,fun r hr s hs apart => ?_⟩
      · have eq : r = c := List.mem_singleton.mp hr
        subst r
        exact shape.2.1 c used
      · obtain rfl := List.mem_singleton.mp hr
        obtain rfl := List.mem_singleton.mp hs
        exact (apart rfl).elim
    have outside : v ∉ CNF.vars [c] := by
      intro use
      obtain ⟨r,mem,k,lit⟩ := CNF.mem_vars.mp use
      have eq : r = c := List.mem_singleton.mp mem
      subst r
      exact shape.1 (CNF.mem_vars.mpr ⟨c,used,k,lit⟩)
    have fit : AffineSystem.Holds ([e] : Equations) x :=
      matching_spans_pinned single outside (fun y ypin good z hz => by
        obtain rfl := List.mem_singleton.mp hz
        exact (law y ((exactPin y).mpr ypin)).mpr ((CNF.eval_eq_true_iff ..).mp good c List.mem_cons_self))
        x ((exactPin x).mp on)
    exact (law x on).mp (fit e List.mem_cons_self)
  refine ⟨fun on => ?_,fun bit => RankOneClosure.stable_entails_close stable a ((exactPin a).mpr bit)⟩
  have base := RankOneClosure.iterate_board seed _ a on
  exact (exactPin a).mp ((holds_append ..).mp base).2

theorem no_single_guard_gain {f : CNF Nat} {v : Nat}
    (shape : ∀ b : Bool, PhaseShape v (f.restrict v b)) (a : Assignment) :
    (atGuard (([] : Equations),f) v).Holds a := by
  apply join_contains
  apply (pair_support ..).mpr
  cases b : a v
  · exact Or.inl ((normalSlice_has_only_pin (shape false) a).mpr b)
  · exact Or.inr ((normalSlice_has_only_pin (shape true) a).mpr b)

theorem all_single_guards_fixed (f : CNF Nat)
    (shapes : ∀ v ∈ f.distinctVars, ∀ b : Bool, PhaseShape v (f.restrict v b)) :
    sweep (([] : Equations),f) = (([] : Equations),f) := by
  apply (sweep_fixed_iff _).mpr
  intro v used a _
  exact no_single_guard_gain (shapes v used) a

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope.MatchingBarrier
