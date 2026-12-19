import ResidualColourBalancedPortStack
import ResidualColourBalancedPortNative

namespace CanonicalResidual.ColourApexFold.BalancedPort

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoPortProjection.Discovery (Region)

private abbrev H := EncGraph
private abbrev R := EncRegion
private abbrev D := EncVerdict
private abbrev F := EncFrame
private abbrev Fs := EncStack
private abbrev T := EncCommand
private abbrev S := EncState
private abbrev B := encBool
private abbrev HR := encPair H R
private abbrev Hs := encPair H Fs
private abbrev Ds := encPair D Fs
private abbrev X := encPair Ds F
private abbrev Y := encPair X B
private abbrev Z := encPair Y B

set_option maxHeartbeats 1000000

theorem ask_poly : ComputableInPolyTime (fun p : Graph × List Frame => ask p.1 p.2) Hs S :=
  ((sumInl H D).comp (fst H Fs)).prod (snd H Fs)

theorem reply_poly : ComputableInPolyTime (fun p : Verdict × List Frame => reply p.1 p.2) Ds S :=
  ((sumInr H D).comp (fst D Fs)).prod (snd D Fs)

private def enter (base : Oracle) (p : Graph × List Frame) : State :=
  (locate p.1).elim (reply (base p.1) p.2) fun cut =>
    ask (regionGraph p.1 cut true) (((p.1,cut),none)::p.2)

private theorem enter_poly {base : Oracle} (cert : ComputableInPolyTime base H D) :
    ComputableInPolyTime (enter base) Hs S := by
  let graph := fst H Fs
  let stack := snd H Fs
  let found := locate_poly.comp graph
  let final := reply_poly.comp ((cert.comp graph).prod stack)
  let p := fst Hs R
  let cut := snd Hs R
  let job := p.fst'.prod cut
  let computation := region_graph_poly.comp (job.prod (const (encOut := B) true))
  let saved := job.prod (const (encOut := D) none)
  let start := ask_poly.comp (computation.prod (cons' saved p.snd'))
  exact optionElimWithInput (body := fun (p : Graph × List Frame) cut =>
    ask (regionGraph p.1 cut true) (((p.1,cut),none)::p.2)) found final start

private def stage (p : ((Verdict × List Frame) × Frame) × Bool) : State :=
  let job := p.1.2.1
  let stack := p.1.1.2.tail
  (p.1.2.2).elim (ask (regionGraph job.1 job.2 false) ((job,some p.2)::stack)) fun a =>
    (TwoPortProjection.rewrite job.1 job.2.1 job.2.2 a p.2).elim (reply (some false) stack) (ask · stack)

private theorem stage_poly : ComputableInPolyTime stage Y S := by
  let p := fst X B
  let frame := p.snd'
  let job := frame.fst'
  let stack := (listTail F).comp p.fst'.snd'
  let verdict := snd X B
  let child := region_graph_poly.comp (job.prod (const (encOut := B) false))
  let save := job.prod ((optionSome B).comp verdict)
  let start := ask_poly.comp (child.prod (cons' save stack))
  let stageBit := frame.snd'
  let full := fst Y B
  let old := snd Y B
  let info := (fst X B).comp full
  let job₂ := info.snd'.fst'
  let new := (snd X B).comp full
  let rewrite := rewrite_poly.comp (job₂.prod (old.prod new))
  let tail := (listTail F).comp info.fst'.snd'
  let fixed := reply_poly.comp ((const (encOut := D) (some false)).prod tail)
  let resume := ask_poly.comp ((snd Z H).prod (tail.comp (fst Z H)))
  have finish : ComputableInPolyTime (fun w : (((Verdict × List Frame) × Frame) × Bool) × Bool =>
    let job := w.1.1.2.1
    let stack := w.1.1.1.2.tail
    (TwoPortProjection.rewrite job.1 job.2.1 job.2.2 w.2 w.1.2).elim (reply (some false) stack) (ask · stack)) Z S :=
    optionElimWithInput (body := fun (w : (((Verdict × List Frame) × Frame) × Bool) × Bool) (g : Graph) => ask g w.1.1.1.2.tail) rewrite fixed resume
  exact optionElimWithInput (body := fun w a =>
    let job := w.1.2.1
    let stack := w.1.1.2.tail
    (TwoPortProjection.rewrite job.1 job.2.1 job.2.2 a w.2).elim (reply (some false) stack) (ask · stack))
    stageBit start finish

private def resume (p : (Verdict × List Frame) × Frame) : State :=
  p.1.1.elim (reply none p.1.2.tail) (fun b => stage (p,b))

private theorem resume_poly : ComputableInPolyTime resume X S := by
  let info := fst Ds F
  let tail := (listTail F).comp info.snd'
  let stop := reply_poly.comp ((const (encOut := D) none).prod tail)
  exact optionElimWithInput (body := fun p b => stage (p,b)) info.fst' stop stage_poly

private def returnTo (p : Verdict × List Frame) : State :=
  p.2.head?.elim (reply p.1 []) (fun frame => resume (p,frame))

private theorem return_to_poly : ComputableInPolyTime returnTo Ds S := by
  let head := listHead?WithInput (snd D Fs)
  let stop := reply_poly.comp ((fst D Fs).prod (const (encOut := Fs) []))
  exact optionElimWithInput (body := fun p f => resume (p,f)) head stop resume_poly

theorem tick_poly {base : Oracle} (cert : ComputableInPolyTime base H D) :
    ComputableInPolyTime (tick base) S S := by
  let s := fst T Fs
  have program := sumElimWithInput
    (left := fun (s : State) g => enter base (g,s.2))
    (right := fun (s : State) v => returnTo (v,s.2))
    s ((enter_poly cert).comp ((snd S H).prod (fst S H).snd'))
    (return_to_poly.comp ((snd S D).prod (fst S D).snd'))
  exact program.of_enc_eq (fun s => by
    obtain ⟨job,stack⟩ := s
    cases job with
    | inl g => cases found : locate g <;> simp [tick,enter,found]
    | inr v =>
      cases stack with
      | nil => cases v <;> rfl
      | cons head tail =>
        obtain ⟨⟨g,c⟩,seen⟩ := head
        cases v with
        | none => rfl
        | some b =>
          cases seen with
          | none => rfl
          | some a =>
            cases out : TwoPortProjection.rewrite g c.1 c.2 a b <;>
              simp [tick,returnTo,resume,stage,out])

theorem fuel_poly : ComputableInPolyTime fuel H encUnary := by
  let total := (length_list EncName).comp (fst EncNames (encList EncPorts))
  let size := unary_sub' total (const (encOut := encUnary) 2)
  let weighted := (unary_lt' size (const (encOut := encUnary) 1)).ite
    (const (encOut := encUnary) 1) size
  exact (unary_mul' (const (encOut := encUnary) 3) (unary_mul' weighted weighted)).of_enc_eq (fun g => by
    unfold fuel budget weight
    by_cases h : g.1.length-2 < 1
    · simp [h,max_eq_left h.le]
    · simp [h,max_eq_right (Nat.le_of_not_lt h)])

end CanonicalResidual.ColourApexFold.BalancedPort
