import ModThreeMixedAliasResolution

/-! Test the conjunction of two prepared split relations for exact binary
representation. A common implication table is projected to their joint scope. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull

open Cslib.Logic.PL
open BinaryBankHull (Banks Models names)
open GuardedCoreProjection (Projects)
open BoundaryStates (MajorityClosed)
open PinSummary.ExteriorScope

def meet (left right : Banks) : Banks := left.flatMap fun f => right.map fun g => f ++ g

theorem mem_meet {left right : Banks} {f : CNF Nat} :
    f ∈ meet left right ↔ ∃ a ∈ left,∃ b ∈ right,a ++ b = f := by
  simp only [meet,List.mem_flatMap,List.mem_map]

theorem meet_models (left right : Banks) (a : Nat → Bool) :
    Models (meet left right) a ↔ Models left a ∧ Models right a := by
  constructor
  · rintro ⟨f,hf,yes⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_meet.mp hf
    rw [CNF.eval_append,Bool.and_eq_true] at yes
    exact ⟨⟨u,hu,yes.1⟩,v,hv,yes.2⟩
  · rintro ⟨⟨u,hu,yes⟩,v,hv,also⟩
    exact ⟨_,mem_meet.mpr ⟨u,hu,v,hv,rfl⟩,by simp only [CNF.eval_append,yes,also,Bool.and_self]⟩

theorem meet_width {left right : Banks}
    (a : ∀ g ∈ left,∀ d ∈ g,d.length ≤ 2) (b : ∀ g ∈ right,∀ d ∈ g,d.length ≤ 2) :
    ∀ g ∈ meet left right,∀ d ∈ g,d.length ≤ 2 := by
  intro g hg d hd
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_meet.mp hg
  exact (List.mem_append.mp hd).elim (a p hp d) (b q hq d)

theorem meet_length (left right : Banks) : (meet left right).length = left.length * right.length := by
  induction left with
  | nil => simp [meet]
  | cons g tail ih =>
    simp only [meet,List.flatMap_cons,List.length_append,List.length_map]
    change right.length + (meet tail right).length = (tail.length + 1) * right.length
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem meet_names {left right : Banks} {v : Nat} (hit : v ∈ names (meet left right)) :
    v ∈ names left ∨ v ∈ names right := by
  obtain ⟨d,hd,sign,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hit)
  obtain ⟨g,hg,listed⟩ := List.mem_flatten.mp hd
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_meet.mp hg
  rcases List.mem_append.mp listed with inLeft | inRight
  · exact Or.inl (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨d,List.mem_flatten.mpr ⟨p,hp,inLeft⟩,sign,hl⟩))
  · exact Or.inr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨d,List.mem_flatten.mpr ⟨q,hq,inRight⟩,sign,hl⟩))

def plan (o : Oracle) (left right : Banks) : Option (CNF Nat) :=
  BinaryBankHull.summary (Relative.frame o (meet left right))

theorem plan_scope {o : Oracle} {left right : Banks} {out : CNF Nat}
    (hit : plan o left right = some out) :
    ∀ d ∈ out,d.length ≤ 2 ∧ ∀ l ∈ d,l.1 ∈ names (meet left right) := by
  unfold plan BinaryBankHull.summary at hit
  split at hit
  · cases hit
    intro d hd
    have inside := (BinaryBankHull.compact_sublist _).subset hd
    have known := BinaryBankHull.mem_catalogue.mp (List.mem_filter.mp inside).1
    exact ⟨known.1,fun l hl => Relative.frame_names (known.2 l hl)⟩
  · contradiction

theorem plan_exact {g : CNF Nat} {left right : Banks} {out : CNF Nat}
    (thin : ∀ d ∈ g,d.length ≤ 2) (size : left.length * right.length ≤ 4)
    (a : ∀ f ∈ left,∀ d ∈ f,d.length ≤ 2) (b : ∀ f ∈ right,∀ d ∈ f,d.length ≤ 2)
    (hit : plan (GuardImplicationTable.build g) left right = some out) (v : Nat → Bool) :
    out.eval v = true ↔ RelativeModels g (meet left right) v := by
  have small : (Relative.frame (GuardImplicationTable.build g) (meet left right)).length ≤ 4 := by
    simpa only [Relative.frame,List.length_map,meet_length] using size
  exact ((BinaryBankHull.summary_exact small (Relative.frame_width _ (meet_width a b)) hit).2.1 v).trans
    (Relative.frame_exact thin _ v)

theorem plan_iff {g : CNF Nat} {left right : Banks} (thin : ∀ d ∈ g,d.length ≤ 2)
    (size : left.length * right.length ≤ 4)
    (a : ∀ f ∈ left,∀ d ∈ f,d.length ≤ 2) (b : ∀ f ∈ right,∀ d ∈ f,d.length ≤ 2) :
    (∃ out,plan (GuardImplicationTable.build g) left right = some out) ↔
      MajorityClosed (RelativeModels g (meet left right)) := by
  let frame := Relative.frame (GuardImplicationTable.build g) (meet left right)
  have small : frame.length ≤ 4 := by simpa only [frame,Relative.frame,List.length_map,meet_length] using size
  have hc := BinaryBankHull.exactCheck_iff_majority small (Relative.frame_width _ (meet_width a b))
  have same : Models frame = RelativeModels g (meet left right) := funext fun v =>
    propext (Relative.frame_exact thin _ v)
  have found : (∃ out,plan (GuardImplicationTable.build g) left right = some out) ↔
      BinaryBankHull.exactCheck frame = true := by
    change (∃ out,BinaryBankHull.summary frame = some out) ↔ BinaryBankHull.exactCheck frame = true
    cases h : BinaryBankHull.exactCheck frame <;> simp [BinaryBankHull.summary,h]
  exact found.trans (hc.trans (by rw [same]))

theorem plan_iff_aux {g : CNF Nat} {left right : Banks} (thin : ∀ d ∈ g,d.length ≤ 2)
    (size : left.length * right.length ≤ 4)
    (a : ∀ f ∈ left,∀ d ∈ f,d.length ≤ 2) (b : ∀ f ∈ right,∀ d ∈ f,d.length ≤ 2) :
    (∃ out,plan (GuardImplicationTable.build g) left right = some out) ↔
      ∃ q : CNF Nat,(∀ r ∈ q,r.length ≤ 2) ∧ ∀ v : Nat → Bool,
        Projects q (names (meet left right)) v ↔ RelativeModels g (meet left right) v := by
  constructor
  · rintro ⟨out,hit⟩
    have scope := plan_scope hit
    refine ⟨out,fun d hd => (scope d hd).1,fun v => ?_⟩
    rw [← plan_exact thin size a b hit v]
    constructor
    · rintro ⟨u,hu,same⟩
      have eq : out.eval u = out.eval v := by
        apply CNF.eval_congr
        intro i hi
        obtain ⟨d,hd,sg,hl⟩ := CNF.mem_vars.mp hi
        exact same i ((scope d hd).2 (i,sg) hl)
      exact eq ▸ hu
    · exact fun hv => ⟨v,hv,fun _ _ => rfl⟩
  · rintro ⟨q,qthin,eq⟩
    apply (plan_iff thin size a b).mpr
    intro x y z hx hy hz
    exact (eq _).mp (BinaryCoreSummary.projected_majority q _ qthin x y z
      ((eq x).mpr hx) ((eq y).mpr hy) ((eq z).mpr hz))

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull
