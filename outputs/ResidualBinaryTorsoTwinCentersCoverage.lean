import ResidualBinaryTorsoTwinCenters

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.TwinCenters

open Cslib.Logic.PL

def disconnected : Query := ([[(0,true)],[(1,false)]],(0,1))

private def single (q : Query) : CNF Nat :=
  q.1 ++ (anchors q).map (fun v => [(v,true),(center q,true),(center q + 1 + v,true)])

set_option maxHeartbeats 1200000 in
theorem single_center_control : (Articulation.regions (single disconnected,center disconnected)).length = 2 := rfl

set_option maxHeartbeats 1200000 in
theorem twin_center_control :
    let q := reinforce disconnected
    q.1.distinctVars.map (fun n => (Articulation.regions (q.1,n)).length) = [1,1,1,1] := rfl

theorem center_phase_control : admits (centerQuery disconnected) (false,true) ∧
    ¬ admits (centerQuery disconnected) (false,false) := by
  rw [center_profile,center_profile]
  constructor
  · refine .inl ⟨rfl,fun v => v == 0,?_⟩
    rfl
  · intro h
    rcases h with ⟨bad,_⟩ | bad <;> cases bad

theorem absent_ports_control (b : Bits) : admits (reinforce ([],(0,1))) b := by
  apply (reinforce_admits ..).mpr
  exact ⟨fun n => if n = 0 then b.1 else b.2,rfl,rfl,rfl⟩

end CanonicalResidual.BinaryTorsoPath.TwoCut.TwinCenters
