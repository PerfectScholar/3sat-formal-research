import ResidualAffineCertificateNative
import ResidualProbeTransport

/-! A normalized ternary clause has a bounded refutation under its falsifying assignment. -/
namespace CanonicalResidual.AffineCertificate

open Cslib.Logic.PL Cslib.Complexity SupportBlindReduction

theorem assumptions_relabel (fn : Nat → Nat) (r : Clause Nat) :
    (assumptions r).relabel fn = assumptions (r.relabel fn) := by
  simp [assumptions,CNF.relabel,Clause.relabel,List.map_map,Function.comp_def]

private def template (a b c : Bool) : Clause Nat := [(0,a),(1,b),(2,c)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private theorem template_trace (a b c : Bool) :
    Probe.Trace 2 (assumptions ((template a b c).relabel nativeSource) ++ native [template a b c]) := by
  cases a <;> cases b <;> cases c
  all_goals apply Probe.Trace.split 6
  all_goals apply Probe.Trace.split 7
  all_goals exact Probe.scan_trace 0 _ (by decide)

private def embedThree (x y z j : Nat) : Nat :=
  if j = 0 then x else if j = 1 then y else if j = 2 then z else j+x+y+z+3

private theorem embedThree_injective {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Function.Injective (embedThree x y z) := by
  intro v w same
  unfold embedThree at same
  split at same <;> split at same <;> (try split at same) <;> (try split at same)
    <;> (try split at same) <;> (try split at same) <;> omega

theorem native_triple_trace {f : CNF Nat} {x y z : Nat} {a b c : Bool}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (found : [(x,a),(y,b),(z,c)] ∈ f) :
    Probe.Trace 2 (assumptions (Clause.relabel nativeSource [(x,a),(y,b),(z,c)]) ++ native f) := by
  obtain ⟨before,after,rfl,_⟩ := List.eq_append_cons_of_mem found
  let src := template a b c
  let fn := embedThree x y z
  let move := liftLabels fn before.length
  have same : src.relabel fn = [(x,a),(y,b),(z,c)] := by
    simp [src,template,fn,embedThree,Clause.relabel]
  have projected : ((src.relabel nativeSource).relabel move) = (src.relabel fn).relabel nativeSource := by
    simp [Clause.relabel,List.map_map,Function.comp_def,move,liftLabels_source]
  have shifted := (template_trace a b c).relabel move
    (liftLabels_injective fn (embedThree_injective xy xz yz) before.length)
  change Probe.Trace 2 ((assumptions (src.relabel nativeSource) ++ native [src]).relabel move) at shifted
  have eq : (assumptions (src.relabel nativeSource) ++ native [src]).relabel move =
      assumptions ((src.relabel fn).relabel nativeSource) ++ (native [src]).relabel move := by
    change (assumptions (src.relabel nativeSource)).relabel move ++ (native [src]).relabel move =
      assumptions ((src.relabel fn).relabel nativeSource) ++ (native [src]).relabel move
    rw [assumptions_relabel,projected]
  rw [eq,same] at shifted
  have sub := (native_suffix_relabel [src] before fn)
  change (native [src]).relabel move ⊆ native (before ++ [src.relabel fn]) at sub
  rw [same] at sub
  have inWhole := native_prefix (before ++ [[(x,a),(y,b),(z,c)]]) after
  have all : (native [src]).relabel move ⊆ native (before ++ [(x,a),(y,b),(z,c)] :: after) :=
    fun _ hr => by simpa only [List.append_assoc,List.singleton_append] using inWhole (sub hr)
  exact shifted.mono (fun r hr => by
    rcases List.mem_append.mp hr with pinned | old
    · exact List.mem_append_left _ pinned
    · exact List.mem_append_right _ (all old))

theorem recover_native {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    (SupportBlindRecovery.recover (native f)).Perm (f.relabel nativeSource) := by
  have result := SupportBlindRecovery.recover_renamed f width natLabel natLabel_injective _
    (List.Perm.of_eq (relabel_native f))
  have eq : ((f.relabel (source (m := f.length))).relabel (natLabel (m := f.length))) =
      f.relabel nativeSource := by
    simp [CNF.relabel,Clause.relabel,List.map_map,Function.comp_def,source,natLabel]
  simpa only [eq] using result

def mapGate (fn : Nat → Nat) (g : Gate) : Gate :=
  (fn g.1,fn g.2.1,fn g.2.2.1,g.2.2.2)

theorem rows_mapGate (fn : Nat → Nat) (g : Gate) :
    rows (mapGate fn g) = (rows g).relabel fn := by
  obtain ⟨x,y,z,b⟩ := g
  rfl

theorem holds_mapGate (fn : Nat → Nat) (g : Gate) (a : Nat → Bool) :
    (equation (mapGate fn g)).Holds a ↔ (equation g).Holds (a ∘ fn) := by
  obtain ⟨x,y,z,b⟩ := g
  rfl

def Different (g : Gate) : Prop :=
  g.1 ≠ g.2.1 ∧ g.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.1

theorem recovered_rows {f : CNF Nat} {g : Gate} (width : ∀ r ∈ f, r.length ≤ 3)
    (different : Different g) (placed : rows g ⊆ f) :
    rows (mapGate nativeSource g) ⊆ checkedRows (native f) := by
  rw [rows_mapGate]
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  apply List.mem_filter.mpr
  refine ⟨(recover_native width).mem_iff.mpr (List.mem_map_of_mem (placed hq)),?_⟩
  obtain ⟨x,y,z,b⟩ := g
  obtain ⟨xy,xz,yz⟩ := different
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    exact Probe.trace_scan 2 _ (native_triple_trace xy xz yz (placed (by simp [rows])))

theorem reject_normalized {f : CNF Nat} {gs : List Gate} (width : ∀ r ∈ f, r.length ≤ 3)
    (blocks : ∀ g ∈ gs, Different g ∧ rows g ⊆ f)
    (no : ¬ XORSAT.Satisfiable (gs.map equation)) :
    rejectWithHints (native f) = true := by
  apply reject_of_rows (gs := gs.map (mapGate nativeSource))
  · intro mapped hm r hr
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
    exact List.mem_append_right _ (recovered_rows width (blocks g hg).1 (blocks g hg).2 hr)
  · rintro ⟨a,ha⟩
    apply no
    refine ⟨a ∘ nativeSource,fun e he => ?_⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    exact (holds_mapGate _ _ _).mp
      (ha _ (List.mem_map_of_mem (List.mem_map_of_mem hg)))

theorem rejects_renamed_normalized {f g : CNF Nat} {gs : List Gate}
    (width : ∀ r ∈ f, r.length ≤ 3) (blocks : ∀ gate ∈ gs, Different gate ∧ rows gate ⊆ f)
    (no : ¬ XORSAT.Satisfiable (gs.map equation)) (rename : Nat → Nat)
    (inj : Function.Injective rename) (presentation : g.Perm ((native f).relabel rename)) :
    rejectWithHints g = true := by
  let mapped := rename ∘ nativeSource
  have known : (SupportBlindRecovery.recover g).Perm
      ((f.relabel nativeSource).relabel rename) := by
    have same := SupportBlindRecovery.recover_perm presentation
    rw [SupportBlindRecovery.recover_relabel rename inj] at same
    exact same.trans ((recover_native width).map _)
  apply reject_of_rows (gs := gs.map (mapGate mapped))
  · intro gate hg r hr
    obtain ⟨original,used,rfl⟩ := List.mem_map.mp hg
    rw [rows_mapGate] at hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have widthAndPlace := blocks original used
    have before : q.relabel nativeSource ∈ checkedRows (native f) := by
      apply recovered_rows width widthAndPlace.1 widthAndPlace.2
      rw [rows_mapGate]
      exact List.mem_map_of_mem hq
    have trace := (Probe.scan_trace 2 _ (List.mem_filter.mp before).2).relabel rename inj
    have hintEq : (q.relabel nativeSource).relabel rename = q.relabel mapped := by
      simp [Clause.relabel,List.map_map,Function.comp_def,mapped]
    have inHints : q.relabel mapped ∈ SupportBlindRecovery.recover g :=
      known.mem_iff.mpr (hintEq ▸ List.mem_map_of_mem (List.mem_map_of_mem (widthAndPlace.2 hq)))
    have unpack : Probe.Trace 2
        (assumptions (q.relabel mapped) ++ (native f).relabel rename) := by
      have eq : (assumptions (q.relabel nativeSource) ++ native f).relabel rename =
          assumptions (q.relabel mapped) ++ (native f).relabel rename := by
        rw [show ∀ a b : CNF Nat, (a ++ b).relabel rename = a.relabel rename ++ b.relabel rename
          from fun a b => List.map_append]
        rw [assumptions_relabel,hintEq]
      exact eq ▸ trace
    have final : Probe.Trace 2 (assumptions (q.relabel mapped) ++ g) :=
      unpack.mono (fun row origin => by
      rcases List.mem_append.mp origin with pin | raw
      · exact List.mem_append_left _ pin
      · exact List.mem_append_right _ (presentation.mem_iff.mpr raw))
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨inHints,Probe.trace_scan 2 _ final⟩)
  · rintro ⟨a,ha⟩
    apply no
    refine ⟨a ∘ mapped,fun e he => ?_⟩
    obtain ⟨original,used,rfl⟩ := List.mem_map.mp he
    exact (holds_mapGate _ _ _).mp (ha _ (List.mem_map_of_mem (List.mem_map_of_mem used)))

end CanonicalResidual.AffineCertificate

#print axioms CanonicalResidual.AffineCertificate.native_triple_trace
#print axioms CanonicalResidual.AffineCertificate.reject_normalized
#print axioms CanonicalResidual.AffineCertificate.rejects_renamed_normalized
