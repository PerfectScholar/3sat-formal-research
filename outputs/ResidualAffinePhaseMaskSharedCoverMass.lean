import ResidualAffinePhaseMaskFourDenialSolve
import ResidualAffinePhaseMaskSmallCoverage

/-! Store each bounded intersection once, in the original pool order. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Covered deny deny_exact worlds mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)

abbrev Entry := CNF Nat × Nat
abbrev Store := CNF Nat × List Entry

def packets : Nat → CNF Nat → List (CNF Nat)
  | 0, f => Pentad.blocks 0 f
  | k+1, f => packets k f ++ Pentad.blocks (k+1) f

theorem packets_mem {k : Nat} {f g : CNF Nat} : g ∈ packets k f ↔ g.length ≤ k ∧ g.Sublist f := by
  induction k with
  | zero =>
    rw [packets,Pentad.blocks_mem]
    simp only [Nat.le_zero]
  | succ k ih =>
    rw [packets,List.mem_append,ih,Pentad.blocks_mem]
    constructor
    · rintro (⟨small,sub⟩ | ⟨size,sub⟩)
      · exact ⟨small.trans (Nat.le_succ _),sub⟩
      · exact ⟨size.le,sub⟩
    · rintro ⟨small,sub⟩
      by_cases fits : g.length ≤ k
      · exact Or.inl ⟨fits,sub⟩
      · exact Or.inr ⟨by omega,sub⟩

theorem packets_succ_count (k : Nat) (f : CNF Nat) :
    (packets (k+1) f).length = (packets k f).length + f.length.choose (k+1) := by
  rw [packets,List.length_append,Pentad.blocks_count]

def keys (k : Nat) (f : CNF Nat) : List (CNF Nat) := (packets k f).eraseDups

theorem keys_mem {k : Nat} {f g : CNF Nat} : g ∈ keys k f ↔ g.length ≤ k ∧ g.Sublist f := by
  rw [keys,List.mem_eraseDups,packets_mem]

theorem keys_nodup (k : Nat) (f : CNF Nat) : (keys k f).Nodup := List.nodup_eraseDups _

def ordered (pool g : CNF Nat) : CNF Nat := pool.filter (fun c => g.contains c)

theorem ordered_mem {pool g : CNF Nat} {c : Row} : c ∈ ordered pool g ↔ c ∈ pool ∧ c ∈ g := by
  simp [ordered]

theorem ordered_length {pool g : CNF Nat} (distinct : pool.Nodup) : (ordered pool g).length ≤ g.length :=
  (distinct.filter _).length_le_of_subset (fun _ hc => (ordered_mem.mp hc).2)

def budget (k : Nat) (pool : CNF Nat) : Nat := k * (pool.flatMap id).length

def system (f : CNF Nat) : Equations := f.reverse.flatMap deny

private theorem system_bound {k : Nat} {pool f : CNF Nat} (sub : f ⊆ pool) (size : f.length ≤ k) :
    (system f).length ≤ budget k pool := by
  have all (g : CNF Nat) (part : g ⊆ pool) : (g.map List.length).sum ≤ g.length * (pool.flatMap id).length := by
    induction g with
    | nil => simp
    | cons r rs ih =>
      have head : r.length ≤ (pool.flatMap id).length := by
        obtain ⟨before,after,h⟩ := List.append_of_mem (part List.mem_cons_self)
        rw [h,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
        simp only [id_eq]
        omega
      have tail := ih (fun _ hr => part (List.mem_cons_of_mem _ hr))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have rev := all f.reverse (fun _ hc => sub (List.mem_reverse.mp hc))
  have bound := rev.trans (Nat.mul_le_mul_right _ (by simpa using size))
  simpa [system,budget,List.length_flatMap,deny] using bound

def score (p : (Nat × Equations) × CNF Nat) : Nat :=
  SmallCoverage.mass p.1.1 (p.1.2,system p.2)

def weigh (p : (Nat × Equations) × List (CNF Nat)) : List Entry :=
  p.2.map (fun packet => (packet,score (p.1,packet)))

def buildCore (cap : Nat) (q : Query) : Store :=
  let pool := q.2.eraseDups
  (pool,weigh ((budget cap pool,q.1),keys cap pool))

def entry (p : List Entry × CNF Nat) : Nat :=
  ((p.1.find? (fun e => e.1 == p.2)).getD ([],0)).2

def lookup (p : Store × CNF Nat) : Nat :=
  entry (p.1.2,ordered p.1.1 p.2)

private theorem entry_exact {p : Nat × Equations} {ks : List (CNF Nat)} {g : CNF Nat} (used : g ∈ ks) :
    entry (weigh (p,ks),g) = score (p,g) := by
  unfold entry
  cases hit : (weigh (p,ks)).find? (fun e => e.1 == g) with
  | none =>
    have someKey : (g,score (p,g)) ∈ weigh (p,ks) := List.mem_map_of_mem used
    have absent := List.find?_eq_none.mp hit _ someKey
    simp at absent
  | some out =>
    have member := List.mem_of_find?_eq_some hit
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp member
    have same : r = g := beq_iff_eq.mp (List.find?_some (p := fun e : Entry => e.1 == g) hit)
    simp only [Option.getD_some,same]

private theorem equal_mass_of_same_rows {F : Equations} {pool f g : CNF Nat} {cap : Nat}
    (inF : f ⊆ pool) (inG : g ⊆ pool) (sizeF : f.length ≤ cap) (sizeG : g.length ≤ cap)
    (same : ∀ c : Row, c ∈ f ↔ c ∈ g) :
    score ((budget cap pool,F),f) = score ((budget cap pool,F),g) := by
  have samePins (r : AffineRows.Eqn) : r ∈ system f ↔ r ∈ system g := by
    simp only [system,List.mem_flatMap,List.mem_reverse,same]
  have onBoards (a : Assignment) : AffineSystem.Holds (system f ++ F) a ↔
      AffineSystem.Holds (system g ++ F) a := by
    simp only [AffineSystem.Holds,List.forall_mem_append,samePins]
  by_cases live : XORSAT.Satisfiable F
  · let key : AffineRows.Eqn := ⟨[],false⟩
    let s := (XORSAT.labels (key::F ++ pool.flatMap deny)).toFinset
    obtain ⟨base,_,named⟩ := DenialRank.scope F pool key
    have covered (r : CNF Nat) (sub : r ⊆ pool) : Covered s (system r) := by
      intro e he v hv
      obtain ⟨c,hc,inside⟩ := List.mem_flatMap.mp he
      exact named c (sub (List.mem_reverse.mp hc)) e inside v hv
    have equal : worlds s (system f ++ F) = worlds s (system g ++ F) := by
      ext a
      rw [mem_worlds,mem_worlds,onBoards]
    have one : score ((budget cap pool,F),f) * (worlds s F).card =
        2^(budget cap pool) * (worlds s (system f ++ F)).card :=
      SmallCoverage.mass_exact base (covered f inF) (system_bound inF sizeF)
    have two : score ((budget cap pool,F),g) * (worlds s F).card =
        2^(budget cap pool) * (worlds s (system g ++ F)).card :=
      SmallCoverage.mass_exact base (covered g inG) (system_bound inG sizeG)
    rw [equal] at one
    exact Nat.eq_of_mul_eq_mul_right (Finset.card_pos.mpr ((nonempty_worlds base).mpr live)) (one.trans two.symm)
  · have none (r : CNF Nat) : ¬ XORSAT.solve (system r ++ F) = true := by
      intro h
      obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp h
      exact live ⟨a,((holds_append ..).mp ha).2⟩
    simp [score,SmallCoverage.mass,none]

theorem lookup_exact {cap : Nat} {q : Query} {g : CNF Nat} (sub : g ⊆ q.2) (size : g.length ≤ cap) :
    lookup (buildCore cap q,g) = score ((budget cap q.2.eraseDups,q.1),g) := by
  let pool := q.2.eraseDups
  let canon := ordered pool g
  have same (c : Row) : c ∈ canon ↔ c ∈ g :=
    ⟨fun hc => (ordered_mem.mp hc).2,fun hc => ordered_mem.mpr ⟨List.mem_eraseDups.mpr (sub hc),hc⟩⟩
  have inCanon : canon ⊆ pool := List.filter_sublist.subset
  have cardinal : canon.length ≤ cap := (ordered_length (List.nodup_eraseDups _)).trans size
  have table : canon ∈ keys cap pool := keys_mem.mpr ⟨cardinal,List.filter_sublist⟩
  have reading : lookup (buildCore cap q,g) = score ((budget cap pool,q.1),canon) :=
    entry_exact table
  exact reading.trans (equal_mass_of_same_rows inCanon
    (fun _ hc => List.mem_eraseDups.mpr (sub hc)) cardinal size same)

theorem budget_system {cap : Nat} {q : Query} {g : CNF Nat} (sub : g ⊆ q.2) (size : g.length ≤ cap) :
    (system g).length ≤ budget cap q.2.eraseDups :=
  system_bound (fun _ hc => List.mem_eraseDups.mpr (sub hc)) size

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass
