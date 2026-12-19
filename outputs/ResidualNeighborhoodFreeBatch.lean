import ResidualTwoTerminalFreeBatch
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorPatternGuardNative

/-! A seed proposes one neighborhood. Its exposed names are obtained by one shared scan. -/
namespace CanonicalResidual.TwoTerminal.NeighborhoodBatch

open Cslib.Logic.PL
open OneTerminalBatch (Free)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options
  (words words_exact)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (casesAt casesAt_exact)

local notation "pinUnits" =>
  ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.PatternGuard.units
local notation "pinUnits_exact" =>
  ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.PatternGuard.units_exact

abbrev Zone := Names × Names

def footprint (f : CNF Nat) (seed : Nat) : Names := (localRows f [seed]).distinctVars

def leaving (f : CNF Nat) (ns : Names) : Names :=
  CNF.distinctVars (f.filter (fun r => !(r.all (fun l => ns.contains l.1))))

def region (f : CNF Nat) (ns : Names) : Zone :=
  let leaks := leaving f ns
  (ns.filter leaks.contains,ns.filter (fun v => !leaks.contains v))

def candidates (f : CNF Nat) : List Zone :=
  f.distinctVars.map (fun v => region f (footprint f v))

def Closed (f : CNF Nat) (q : Zone) : Prop :=
  ∀ r ∈ localRows f q.2,∀ l ∈ r,l.1 ∈ q.2 ∨ l.1 ∈ q.1

theorem mem_leaving {f : CNF Nat} {ns : Names} {v : Nat} :
    v ∈ leaving f ns ↔ ∃ r ∈ f,(∃ b : Bool,(v,b) ∈ r) ∧ ∃ l ∈ r,l.1 ∉ ns := by
  classical
  unfold leaving
  rw [CNF.mem_distinctVars,CNF.mem_vars]
  constructor
  · rintro ⟨r,used,b,hit⟩
    obtain ⟨hr,left⟩ := List.mem_filter.mp used
    refine ⟨r,hr,⟨b,hit⟩,?_⟩
    by_contra no
    have all : r.all (fun l => ns.contains l.1) = true := by
      apply List.all_eq_true.mpr
      intro l hl
      exact List.contains_iff_mem.mpr (Classical.byContradiction (fun h => no ⟨l,hl,h⟩))
    change !(r.all (fun l => ns.contains l.1)) = true at left
    rw [all] at left
    contradiction
  · rintro ⟨r,hr,⟨b,hit⟩,l,hl,off⟩
    refine ⟨r,List.mem_filter.mpr ⟨hr,?_⟩,b,hit⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro all
    exact off (List.contains_iff_mem.mp (List.all_eq_true.mp all l hl))

theorem region_closed (f : CNF Nat) (ns : Names) : Closed f (region f ns) := by
  intro r used l hl
  obtain ⟨hr,x,hx,touched⟩ := mem_local.mp used
  have unavailable : x.1 ∉ leaving f ns := by simpa [region] using (List.mem_filter.mp touched).2
  have stays : l.1 ∈ ns := by
    by_contra no
    apply unavailable
    exact mem_leaving.mpr ⟨r,hr,⟨x.2,by simpa using hx⟩,⟨l,hl,no⟩⟩
  by_cases out : l.1 ∈ leaving f ns
  · right
    simp [region,stays,out]
  · left
    simp [region,stays,out]

theorem region_disjoint (f : CNF Nat) (ns : Names) :
    ∀ v ∈ (region f ns).1, v ∉ (region f ns).2 := by
  intro v root inner
  have leaves : v ∈ leaving f ns := List.contains_iff_mem.mp (List.mem_filter.mp root).2
  simp [region,leaves] at inner

theorem border_nodup (f : CNF Nat) {ns : Names} (nd : ns.Nodup) :
    (region f ns).1.Nodup :=
  nd.filter _

def query (f : CNF Nat) (q : Zone) (w : List Bool) : CNF Nat := localRows f q.2 ++ pinUnits q.1 w

def check (width cap : Nat) (f : CNF Nat) (q : Zone) : Bool :=
  decide (q.1.length ≤ width) && decide (q.2.length ≤ cap) &&
    (casesAt width q.1).all (fun w => !Probe.scan (width+cap) (query f q w))

theorem query_small {width cap : Nat} {f : CNF Nat} {q : Zone}
    (closed : Closed f q) (border : q.1.length ≤ width) (inside : q.2.length ≤ cap) (w : List Bool) :
    (query f q w).numVars ≤ width+cap := by
  have sub : (query f q w).distinctVars.toFinset ⊆ (q.1 ++ q.2).toFinset := by
    intro v hv
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp hr with loc | pin
    · exact (closed r loc (v,b) hb).elim (List.mem_append_right _) (List.mem_append_left _)
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pin
      have eq : (v,b) = l := List.mem_singleton.mp hb
      rw [← eq] at hl
      exact List.mem_append_left _ (List.of_mem_zip hl).1
  rw [← CNF.length_distinctVars,← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.length_append] at h
  omega

private theorem same_on_word {w a : Nat → Bool} {ns : Names} (same : ns.map w = ns.map a)
    {v : Nat} (used : v ∈ ns) : w v = a v := by
  induction ns with
  | nil => simp at used
  | cons x tail ih =>
    have ⟨head,rest⟩ := List.cons.inj same
    rcases List.mem_cons.mp used with rfl | other
    · exact head
    · exact ih rest other

theorem check_free {width cap : Nat} {f : CNF Nat} {q : Zone} (closed : Closed f q)
    (found : check width cap f q = true) : Free f q.2 := by
  obtain ⟨size,table⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨border,inside⟩ := Bool.and_eq_true_iff.mp size
  have borderSize := of_decide_eq_true border
  have insideSize := of_decide_eq_true inside
  intro a
  let word := q.1.map a
  have listed : word ∈ casesAt width q.1 := by
    rw [casesAt_exact borderSize,words_exact]
    exact List.length_map a
  have accepts : Probe.scan (width+cap) (query f q word) = false := by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp table word listed
  obtain ⟨w,model⟩ := (scan_false_iff_sat (query_small closed borderSize insideSize word)).mp accepts
  rw [query,CNF.eval_append,Bool.and_eq_true,pinUnits_exact w (List.length_map a)] at model
  let b (v : Nat) := if v ∈ q.2 then w v else a v
  refine ⟨b,fun v off => by simp [b,off],?_⟩
  have agree (v : Nat) (seen : v ∈ (localRows f q.2).vars) : b v = w v := by
    by_cases within : v ∈ q.2
    · simp [b,within]
    · obtain ⟨r,hr,bit,hb⟩ := CNF.mem_vars.mp seen
      have port := (closed r hr (v,bit) hb).resolve_left within
      simpa [b,within] using (same_on_word model.2.symm port).symm
  exact (CNF.eval_congr agree).trans model.1

private theorem valuation_of_word {ns : Names} {w : List Bool} (unique : ns.Nodup)
    (full : w.length = ns.length) : ∃ a : Nat → Bool,ns.map a = w := by
  induction ns generalizing w with
  | nil => exact ⟨fun _ => false,(List.length_eq_zero_iff.mp full).symm⟩
  | cons x tail ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp unique
    cases w with
    | nil => simp at full
    | cons bit rest =>
      obtain ⟨a,exactTail⟩ := ih nd (Nat.succ.inj full)
      refine ⟨Function.update a x bit,?_⟩
      simp only [List.map_cons,Function.update_self,List.cons.injEq,true_and]
      rw [← exactTail]
      apply List.map_congr_left
      intro v hv
      have different : v ≠ x := by rintro rfl; exact away hv
      exact Function.update_of_ne different _ _

theorem check_of_free {width cap : Nat} {f : CNF Nat} {q : Zone} (closed : Closed f q)
    (border : q.1.length ≤ width) (inside : q.2.length ≤ cap) (unique : q.1.Nodup)
    (apart : ∀ v ∈ q.1,v ∉ q.2) (safe : Free f q.2) :
    check width cap f q = true := by
  unfold check
  simp only [border,inside,decide_true,Bool.and_self]
  apply List.all_eq_true.mpr
  intro w seen
  have full : w.length = q.1.length := by simpa only [casesAt_exact border,words_exact] using seen
  obtain ⟨a,formed⟩ := valuation_of_word unique full
  obtain ⟨b,outside,model⟩ := safe a
  have same : q.1.map b = q.1.map a := List.map_congr_left fun v hv => outside v (apart v hv)
  rw [Bool.not_eq_true']
  apply (scan_false_iff_sat (query_small closed border inside w)).mpr
  refine ⟨b,?_⟩
  rw [query,CNF.eval_append,Bool.and_eq_true,pinUnits_exact b full,same,formed]
  exact ⟨model,rfl⟩

def selected (width cap : Nat) (f : CNF Nat) : List Zone :=
  (candidates f).dedup.filter (check width cap f)

def run (width cap : Nat) (f : CNF Nat) : CNF Nat :=
  outsideRows f ((selected width cap f).map Prod.snd).flatten

theorem discovery_bound (f : CNF Nat) : (candidates f).dedup.length ≤ f.numVars := by
  have h := (List.dedup_sublist (candidates f)).length_le
  simpa only [candidates,List.length_map,CNF.length_distinctVars] using h

theorem run_exact (width cap : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (run width cap f).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ ((selected width cap f).map Prod.snd).flatten,b v = a v) ∧ f.eval b = true := by
  apply OneTerminalBatch.batch_exact
  intro inside used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨found,accepted⟩ := List.mem_filter.mp hr
  obtain ⟨seed,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp found)
  exact check_free (region_closed _ _) accepted

theorem run_sat (width cap : Nat) (f : CNF Nat) : (run width cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,yes⟩ := (run_exact width cap f a).mp h
    exact ⟨b,yes⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(run_exact width cap f a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

end CanonicalResidual.TwoTerminal.NeighborhoodBatch
