import ResidualSemanticSupportNeutralFloodNative

/-! Delete all bounded two-port interiors with full boundary relation. -/
namespace CanonicalResidual.SemanticSupport.TwoPortNeutral

open Cslib.Logic.PL
open TwoTerminal
open NeutralFlood (Neutral)

theorem summary_nil_iff {k : Nat} {f : CNF Nat} {q : Region} (ok : Allowed f k q.1 q.2) :
    summary k f q.1 q.2 = [] ↔ Neutral f q.2 := by
  constructor
  · intro empty a
    exact (summary_exact ok a).mp (by simp [empty])
  · intro safe
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨⟨b,c⟩,selected,rfl⟩ := List.mem_map.mp hr
    have impossible := (List.mem_filter.mp selected).2
    let a (v : Nat) := if v = q.1.1 then b else c
    have left : a q.1.1 = b := by simp [a]
    have right : a q.1.2 = c := by simp [a,ok.1.symm]
    have yes := (summary_eval k f q.1 q.2 a).mp ((summary_exact ok a).mpr (safe a))
    simp only [left,right] at yes
    rw [yes] at impossible
    contradiction

def accepts (k : Nat) (f : CNF Nat) (q : Region) : Bool :=
  valid k f q && (summary k f q.1 q.2).isEmpty

theorem accepts_iff {k : Nat} {f : CNF Nat} {q : Region} :
    accepts k f q = true ↔ Allowed f k q.1 q.2 ∧ Neutral f q.2 := by
  simp only [accepts,Bool.and_eq_true,valid_iff,List.isEmpty_iff]
  exact and_congr_right (fun ok => summary_nil_iff ok)

def regions (k : Nat) (f : CNF Nat) : List Names :=
  ((candidates k f).filter (accepts k f)).map Prod.snd

def removed (k : Nat) (f : CNF Nat) : Names := (regions k f).flatten
def prepare (k : Nat) (f : CNF Nat) : CNF Nat := outsideRows f (removed k f)

theorem prepare_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (prepare k f).eval a = true ↔
      ∃ w : Nat → Bool, (∀ v ∉ removed k f, w v = a v) ∧ f.eval w = true := by
  apply NeutralFlood.erase_batch_exact (regions := regions k f) _ a
  intro ns h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (show ns ∈ regions k f from h)
  exact (accepts_iff.mp (List.mem_filter.mp hq).2).2

theorem prepare_sat (k : Nat) (f : CNF Nat) : (prepare k f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,holds⟩
    obtain ⟨w,_,ok⟩ := (prepare_exact k f a).mp holds
    exact ⟨w,ok⟩
  · rintro ⟨a,holds⟩
    exact ⟨a,(prepare_exact k f a).mpr ⟨a,fun _ _ => rfl,holds⟩⟩

theorem prepare_sublist (k : Nat) (f : CNF Nat) : (prepare k f).Sublist f := List.filter_sublist

theorem neutral_subregion {f : CNF Nat} {border : Ends} {small large : Names}
    (sub : small ⊆ large) (left : border.1 ∉ large) (right : border.2 ∉ large)
    (closed : Closed f border small) (safe : Neutral f large) : Neutral f small := by
  intro a
  obtain ⟨w,agree,model⟩ := safe a
  let b (v : Nat) := if v ∈ small then w v else a v
  refine ⟨b,fun v hv => by simp [b,hv],?_⟩
  have localAgree : ∀ v ∈ (localRows f small).vars, b v = w v := by
    intro v hv
    obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp hv
    rcases closed r hr (v,s) lit with included | onLeft | onRight
    · simp [b,included]
    · change v = border.1 at onLeft
      subst v
      simp [b,agree _ left]
    · change v = border.2 at onRight
      subst v
      simp [b,agree _ right]
  rw [CNF.eval_congr localAgree]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨used,l,here,hit⟩ := mem_local.mp hr
  exact (CNF.eval_eq_true_iff ..).mp model _ (mem_local.mpr ⟨used,l,here,sub hit⟩)

theorem removed_contains {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names}
    (left : border.1 ∈ f.distinctVars) (right : border.2 ∈ f.distinctVars)
    (ok : Allowed f k border inside) (safe : Neutral f inside) {seed : Nat} (start : seed ∈ inside) :
    seed ∈ removed k f := by
  obtain ⟨listed,valid,sub⟩ := candidate_of_allowed left right ok start
  have neutral := neutral_subregion sub ok.2.1 ok.2.2.1 valid.2.2.2.2.2.2 safe
  have yes : accepts k f (border,flood k f border seed) = true :=
    accepts_iff.mpr ⟨valid,neutral⟩
  have stays := flood_spec (ok.2.2.2.2.1 start)
    ⟨fun h => ok.2.1 (h ▸ start),fun h => ok.2.2.1 (h ▸ start)⟩ (k := k)
  exact List.mem_flatten.mpr ⟨flood k f border seed,List.mem_map_of_mem
    (List.mem_filter.mpr ⟨listed,yes⟩),stays.1⟩

end CanonicalResidual.SemanticSupport.TwoPortNeutral
