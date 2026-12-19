import ResidualGuardedLayerBankBranchPortFactor

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor

open Cslib.Logic.PL Cslib.Complexity
open ClosedComponentSqueeze (assignments assignments_of_fits assignments_count)
open SameScopeTrim (value)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

set_option maxHeartbeats 1350000

abbrev Word := List Bool
abbrev Reply := Clause Nat × Option Bool
abbrev Table := List Reply

def pins (ns : Names) (w : Word) : Clause Nat := ns.map (fun v => (v,value ns w v))
def forbid (ns : Names) (w : Word) : Clause Nat := (pins ns w).map opposite

def condition (q : Query) (ps : Clause Nat) : Query := ps.foldl cut q
def overwrite (ps : Clause Nat) (a : Assignment) : Assignment := ps.foldr (fun l b => patched b l) a

def probe (k : Nat) (p : Request) (w : Word) : Option Bool :=
  Board.solve k (condition p.1 (pins p.2 w))

def table (k : Nat) (p : Request) : Table :=
  (assignments 2 p.2).map (fun w => (forbid p.2 w,probe k p w))

def lower (t : Table) : CNF Nat := (t.filter (fun r => r.2 != some true)).map Prod.fst
def upper (t : Table) : CNF Nat := (t.filter (fun r => r.2 == some false)).map Prod.fst

theorem condition_exact (q : Query) (ps : Clause Nat) (a : Assignment) :
    Holds (condition q ps) a ↔ Holds q (overwrite ps a) := by
  induction ps generalizing q with
  | nil => rfl
  | cons l ps ih => exact (ih (cut q l)).trans (cut_exact ..)

private theorem overwrite_spec (ns : Names) (target a : Assignment) (v : Nat) :
    overwrite (ns.map (fun x => (x,target x))) a v = if v ∈ ns then target v else a v := by
  induction ns with
  | nil => simp [overwrite]
  | cons x ns ih =>
    by_cases same : v = x
    · subst x
      simp [overwrite,patched]
    · change (patched (overwrite (ns.map fun x => (x,target x)) a) (x,target x)) v = _
      rw [patched,Function.update_of_ne same,ih]
      simp [same]

theorem local_exact (q : Query) (ns : Names) (w : Word) :
    (∃ a,Holds (condition q (pins ns w)) a) ↔ Extends q ns (value ns w) := by
  constructor
  · rintro ⟨a,witness⟩
    exact ⟨overwrite (pins ns w) a,fun x h => by simp [pins,overwrite_spec,h],(condition_exact ..).mp witness⟩
  · rintro ⟨a,agree,witness⟩
    have restored : overwrite (pins ns w) a = a := by
      funext v
      by_cases h : v ∈ ns
      · simpa [pins,overwrite_spec,h] using (agree v h).symm
      · simp [pins,overwrite_spec,h]
    exact ⟨a,(condition_exact ..).mpr (restored.symm ▸ witness)⟩

theorem probe_exact {k : Nat} {p : Request} {w : Word} {ans : Bool} (known : probe k p w = some ans) :
    ans = true ↔ Extends p.1 p.2 (value p.2 w) := by
  exact (Board.solve_exact known).trans ((source_sat _).trans (local_exact ..))

theorem forbid_exact (ns : Names) (w : Word) (a : Assignment) :
    (forbid ns w).eval a = true ↔ ∃ v ∈ ns,a v ≠ value ns w v := by
  rw [Clause.eval_eq_true_iff]
  simp only [forbid,pins,List.map_map,List.mem_map,Function.comp_apply]
  constructor
  · rintro ⟨l,⟨v,used,rfl⟩,ok⟩
    exact ⟨v,used,by
      cases h : value ns w v <;> simp [opposite,h] at ok ⊢ <;> simp_all⟩
  · rintro ⟨v,used,diff⟩
    exact ⟨opposite (v,value ns w v),⟨v,used,rfl⟩,by
      cases h : value ns w v <;> cases test : a v <;> simp_all [opposite]⟩

theorem forbid_width (ns : Names) (w : Word) : (forbid ns w).length = ns.length := by simp [forbid,pins]

private theorem covers {ns : Names} (fits : ns.length ≤ 2) (a : Assignment) :
    ∃ w ∈ assignments 2 ns, ∀ v ∈ ns, value ns w v = a v := by
  refine ⟨ns.map a,?_,fun v used => ?_⟩
  · rw [assignments_of_fits fits,mem_bitWords,List.length_map]
  · simp [value,List.idxOf_lt_length_iff.2 used]

theorem lower_sound {k : Nat} {p : Request} (fits : p.2.length ≤ 2) {a : Assignment}
    (ok : (lower (table k p)).eval a = true) : Extends p.1 p.2 a := by
  obtain ⟨w,used,agree⟩ := covers fits a
  have known : probe k p w = some true := by
    by_contra no
    have entry : (forbid p.2 w,probe k p w) ∈ table k p := List.mem_map_of_mem used
    have reject : forbid p.2 w ∈ lower (table k p) :=
      List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨entry,by simpa using no⟩,rfl⟩
    obtain ⟨v,hv,wrong⟩ := (forbid_exact ..).mp ((CNF.eval_eq_true_iff ..).mp ok _ reject)
    exact wrong (agree v hv).symm
  obtain ⟨b,eq,witness⟩ := (probe_exact known).mp rfl
  exact ⟨b,fun v hv => (eq v hv).trans (agree v hv),witness⟩

theorem upper_sound {k : Nat} {p : Request} {a : Assignment} (ok : Extends p.1 p.2 a) :
    (upper (table k p)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨entry,atFilter,rfl⟩ := List.mem_map.mp used
  obtain ⟨inside,bad⟩ := List.mem_filter.mp atFilter
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp inside
  apply (forbid_exact ..).mpr
  by_contra! same
  obtain ⟨b,eq,witness⟩ := ok
  have ready : Extends p.1 p.2 (value p.2 w) := ⟨b,fun v hv => (eq v hv).trans (same v hv),witness⟩
  exact Bool.false_ne_true ((probe_exact (beq_iff_eq.mp bad)).mpr ready)

private theorem row_from_table {k : Nat} {p : Request} {r : Clause Nat}
    (used : r ∈ lower (table k p) ∨ r ∈ upper (table k p)) : ∃ w,r = forbid p.2 w := by
  rcases used with h | h
  · obtain ⟨entry,used,rfl⟩ := List.mem_map.mp h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    exact ⟨w,rfl⟩
  · obtain ⟨entry,used,rfl⟩ := List.mem_map.mp h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    exact ⟨w,rfl⟩

theorem summaries_binary {k : Nat} {p : Request} (fits : p.2.length ≤ 2) {r : Clause Nat}
    (used : r ∈ lower (table k p) ∨ r ∈ upper (table k p)) : r.length ≤ 2 := by
  obtain ⟨w,rfl⟩ := row_from_table used
  simpa only [forbid_width] using fits

theorem table_count {k : Nat} {p : Request} (fits : p.2.length ≤ 2) : (table k p).length = 2^p.2.length := by
  simpa only [table,List.length_map] using assignments_count fits

theorem exact_tables {k : Nat} {p : Request} (decided : ∀ w ∈ assignments 2 p.2, (probe k p w).isSome = true) :
    lower (table k p) = upper (table k p) := by
  unfold lower upper
  congr 1
  apply List.filter_congr
  intro r used
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
  obtain ⟨b,eq⟩ := Option.isSome_iff_exists.mp (decided w hw)
  cases b <;> simp [eq]

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor
