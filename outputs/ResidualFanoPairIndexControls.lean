import ResidualFanoPairIndexRun

namespace CanonicalResidual.NAE.FanoIndex.Controls

open Cslib.Logic.PL
open NAE.PairedPivot (fanoWire Paired rows_paired)

def standard : Site := ((4,5,6),7,1,2,3)

def openFano : CNF Nat := encodeRows fanoWire.rows

private theorem standard_rows : rowsAt standard = fanoWire.rows := by decide +kernel

theorem open_site_found : standard ∈ (analyze openFano).2 := by
  have shape : ∀ r ∈ fanoWire.rows,r.length = 3 ∧ r.Nodup := fanoWire.rowShape
  have linear : LargeUnions (edgesOf fanoWire.rows) 2 := by
    rw [fanoWire.represents]
    exact fun t ht => fano_expands_two t (ht.trans (Finset.erase_subset ..))
  apply supported_site_found (rows_paired (fun r hr => (shape r hr).2)) (uniform_of_rows shape) linear
  rw [standard_rows]

theorem open_terminals_aliased :
    (1,2,false) ∈ aliases (analyze openFano).2 ∧ (1,3,false) ∈ aliases (analyze openFano).2 := by
  constructor <;> apply List.mem_dedup.mpr
  · exact List.mem_flatMap.mpr ⟨standard,open_site_found,by simp [instructions,standard]⟩
  · exact List.mem_flatMap.mpr ⟨standard,open_site_found,by simp [instructions,standard]⟩

theorem open_remains_satisfiable : (prepare openFano).Satisfiable := by
  apply (prepare_sat _).mpr
  obtain ⟨a,colors⟩ := fanoWire.colorable
  exact ⟨a,(encodeRows_coloring _ _).mpr (fanoWire.represents.symm ▸ colors)⟩

def ambient : CNF Nat := openFano ++ [[(4,false),(8,true),(9,true)]]

theorem ambient_site_found : standard ∈ (analyze ambient).2 := by
  have same : GlobalCut.recover ambient = GlobalCut.recover openFano := by decide +kernel
  simpa [analyze,same] using open_site_found

theorem full_fano_detected : closed (analyze fano) = true := by
  have shape : ∀ r ∈ fanoTriples,r.Nodup := by decide +kernel
  have found : standard ∈ (analyze fano).2 := by
    apply supported_site_found (rows_paired (rs := fanoTriples) shape) fano_uniform fano_expands_two
    rw [standard_rows,fanoWire.represents]
    exact Finset.erase_subset ..
  exact List.any_eq_true.mpr ⟨standard,found,by decide +kernel⟩

theorem fano_decided : BinaryCoverProfile.solve fano = none ∧ solve fano = some false := by
  exact ⟨PairedPivot.fano_combined_declines.1,by simp [solve,classify,full_fano_detected]⟩

end CanonicalResidual.NAE.FanoIndex.Controls
