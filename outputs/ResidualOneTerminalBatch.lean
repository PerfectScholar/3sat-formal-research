import ResidualTwoTerminalSearch
import ResidualPairProjection

/-! Discover independent one-boundary extensions on one snapshot, then erase all certified interiors. -/
namespace CanonicalResidual.OneTerminalBatch

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows touches)

abbrev Region := Nat × Names

def Free (f : CNF Nat) (inside : Names) : Prop :=
  ∀ a : Nat → Bool,∃ b : Nat → Bool,(∀ v ∉ inside,b v = a v) ∧ (localRows f inside).eval b = true

def inScope (region : Region) (r : Clause Nat) : Bool :=
  r.all fun l => region.2.contains l.1 || l.1 == region.1

def layout (cap : Nat) (f : CNF Nat) (q : Region) : Bool :=
  (!q.2.contains q.1) && (decide (q.2.length ≤ cap) && (localRows f q.2).all (inScope q))

theorem layout_iff (cap : Nat) (f : CNF Nat) (q : Region) : layout cap f q = true ↔
    q.1 ∉ q.2 ∧ q.2.length ≤ cap ∧ TwoTerminal.Closed f (q.1,q.1) q.2 := by
  simp [layout,TwoTerminal.Closed,inScope,List.all_eq_true]

def phase (f : CNF Nat) (q : Region) (b : Bool) : CNF Nat := (localRows f q.2).restrict q.1 b

def check (cap : Nat) (f : CNF Nat) (q : Region) : Bool :=
  layout cap f q && (!Probe.scan cap (phase f q false) && !Probe.scan cap (phase f q true))

theorem phase_small {cap : Nat} {f : CNF Nat} {q : Region} (form : layout cap f q = true) (b : Bool) :
    (phase f q b).numVars ≤ cap := by
  obtain ⟨_,size,closed⟩ := (layout_iff ..).mp form
  have subset : (phase f q b).distinctVars.toFinset ⊆ q.2.toFinset := by
    intro v hv
    have used := CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv)
    have away : v ≠ q.1 := by
      intro eq
      change v ∈ ((localRows f q.2).restrict q.1 b).vars at used
      rw [eq] at used
      exact CNF.notMem_vars_restrict (localRows f q.2) q.1 b used
    obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp used
    obtain ⟨source,present,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact List.mem_toFinset.mpr ((closed source present (v,bit) (List.mem_filter.mp lit).1).resolve_right
      (fun h => h.elim away away))
  rw [← CNF.length_distinctVars,← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  exact (Finset.card_le_card subset).trans ((List.toFinset_card_le _).trans size)

private theorem check_phases {cap : Nat} {f : CNF Nat} {q : Region} (found : check cap f q = true) (b : Bool) :
    (phase f q b).Satisfiable := by
  obtain ⟨form,scanned⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨lower,upper⟩ := Bool.and_eq_true_iff.mp scanned
  apply (TwoTerminal.scan_false_iff_sat (phase_small form b)).mp
  cases b
  · simpa only [Bool.not_eq_true'] using lower
  · simpa only [Bool.not_eq_true'] using upper

theorem check_free {cap : Nat} {f : CNF Nat} {q : Region} (found : check cap f q = true) : Free f q.2 := by
  have form := (Bool.and_eq_true_iff.mp found).1
  obtain ⟨away,_,closed⟩ := (layout_iff ..).mp form
  intro a
  obtain ⟨w,model⟩ := check_phases found (a q.1)
  rw [phase,CNF.eval_restrict] at model
  let u := Function.update w q.1 (a q.1)
  let b (v : Nat) := if v ∈ q.2 then w v else a v
  refine ⟨b,fun v off => by simp [b,off],?_⟩
  have agree {v : Nat} (seen : v ∈ (localRows f q.2).vars) : b v = u v := by
    obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp seen
    rcases closed r hr (v,bit) lit with within | atRoot | atRoot
    · have ne : v ≠ q.1 := fun eq => away (eq ▸ within)
      simp [b,u,within,Function.update_of_ne ne]
    · change v = q.1 at atRoot
      subst v
      simp [b,u,away]
    · change v = q.1 at atRoot
      subst v
      simp [b,u,away]
  exact (CNF.eval_congr (fun _ h => agree h)).trans model

theorem check_of_free {cap : Nat} {f : CNF Nat} {q : Region} (form : layout cap f q = true)
    (safe : Free f q.2) : check cap f q = true := by
  have away := ((layout_iff ..).mp form).1
  have tested (bit : Bool) : (!Probe.scan cap (phase f q bit)) = true := by
    have accepted : Probe.scan cap (phase f q bit) = false := by
      apply (TwoTerminal.scan_false_iff_sat (phase_small form bit)).mpr
      obtain ⟨b,agrees,model⟩ := safe (fun _ => bit)
      have root : b q.1 = bit := agrees _ away
      refine ⟨b,?_⟩
      rw [phase,CNF.eval_restrict,← root,Function.update_eq_self]
      exact model
    simp [accepted]
  simp only [check,form,tested,Bool.and_self]

theorem free_mono {f g : CNF Nat} {inside : Names} (sub : g ⊆ f) (safe : Free f inside) : Free g inside := by
  intro a
  obtain ⟨b,agree,model⟩ := safe a
  refine ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨hr,touch⟩ := TwoTerminal.mem_local.mp used
  exact (CNF.eval_eq_true_iff ..).mp model r (TwoTerminal.mem_local.mpr ⟨sub hr,touch⟩)

private theorem outside_agree {f : CNF Nat} {inside : Names} {a b : Nat → Bool}
    (same : ∀ v ∉ inside,b v = a v) : (outsideRows f inside).eval b = (outsideRows f inside).eval a := by
  apply CNF.eval_congr
  intro v seen
  obtain ⟨r,hr,bit,used⟩ := CNF.mem_vars.mp seen
  exact same v ((TwoTerminal.mem_outside.mp hr).2 (v,bit) used)

theorem erase_exact {f : CNF Nat} {inside : Names} (safe : Free f inside) (a : Nat → Bool) :
    (outsideRows f inside).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ inside,b v = a v) ∧ f.eval b = true := by
  constructor
  · intro kept
    obtain ⟨b,agree,model⟩ := safe a
    exact ⟨b,agree,(PairProjection.eval_filter_split f (touches inside) b).mpr
      ⟨model,(outside_agree agree).trans kept⟩⟩
  · rintro ⟨b,agree,model⟩
    exact (outside_agree agree).symm.trans ((PairProjection.eval_filter_split f (touches inside) b).mp model).2

private theorem erase_append (f : CNF Nat) (a b : Names) :
    outsideRows (outsideRows f a) b = outsideRows f (a ++ b) := by
  simp only [outsideRows,List.filter_filter]
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,TwoTerminal.touches_iff,List.mem_append]
  constructor
  · rintro ⟨noB,noA⟩ ⟨l,hl,hA | hB⟩
    · exact noA ⟨l,hl,hA⟩
    · exact noB ⟨l,hl,hB⟩
  · intro absent
    exact ⟨fun ⟨l,hl,hb⟩ => absent ⟨l,hl,.inr hb⟩,fun ⟨l,hl,ha⟩ => absent ⟨l,hl,.inl ha⟩⟩

theorem batch_exact {areas : List Names} {f : CNF Nat} (safe : ∀ s ∈ areas,Free f s) (a : Nat → Bool) :
    (outsideRows f areas.flatten).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ areas.flatten,b v = a v) ∧ f.eval b = true := by
  induction areas generalizing f a with
  | nil =>
    have same : outsideRows f [] = f := by simp [outsideRows,touches]
    rw [List.flatten_nil,same]
    exact ⟨fun yes => ⟨a,fun _ _ => rfl,yes⟩,
      fun ⟨b,eq,yes⟩ => (funext fun v => eq v List.not_mem_nil) ▸ yes⟩
  | cons front tail ih =>
    change (outsideRows f (front ++ tail.flatten)).eval a = true ↔ _
    rw [← erase_append]
    constructor
    · intro kept
      have rest (s : Names) (hs : s ∈ tail) : Free (outsideRows f front) s :=
        free_mono (fun _ h => (TwoTerminal.mem_outside.mp h).1) (safe s (List.mem_cons_of_mem _ hs))
      obtain ⟨b,agree,model⟩ := (ih rest a).mp kept
      obtain ⟨c,extend,solved⟩ := (erase_exact (safe front List.mem_cons_self) b).mp model
      refine ⟨c,fun v hv => (extend v ?_).trans (agree v ?_),solved⟩
      · exact fun hit => hv (List.mem_append_left _ hit)
      · exact fun hit => hv (List.mem_append_right _ hit)
    · rintro ⟨b,agree,model⟩
      rw [erase_append]
      exact (outside_agree agree).symm.trans ((PairProjection.eval_filter_split f (touches (front ++ tail.flatten)) b).mp model).2

def seeds (vs : Names) : List (Nat × Nat) := vs.flatMap fun r => vs.map (r,·)

def discover (cap : Nat) (f : CNF Nat) : List Region :=
  ((seeds f.distinctVars).map fun p => (p.1,TwoTerminal.flood cap f (p.1,p.1) p.2)).dedup

def selected (cap : Nat) (f : CNF Nat) : List Region := (discover cap f).filter (check cap f)

def run (cap : Nat) (f : CNF Nat) : CNF Nat := outsideRows f ((selected cap f).map Prod.snd).flatten

theorem run_exact (cap : Nat) (f : CNF Nat) (a : Nat → Bool) : (run cap f).eval a = true ↔
    ∃ b : Nat → Bool,(∀ v ∉ ((selected cap f).map Prod.snd).flatten,b v = a v) ∧ f.eval b = true := by
  apply batch_exact
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact check_free (List.mem_filter.mp hq).2

theorem run_sat (cap : Nat) (f : CNF Nat) : (run cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (run_exact cap f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(run_exact cap f a).mpr ⟨a,fun _ _ => rfl,yes⟩⟩

end CanonicalResidual.OneTerminalBatch
