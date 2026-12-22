import Kernel.Proofs.ProcessForkIdentified
import Kernel.Proofs.ProcessSwitchRows
import Kernel.Proofs.ProcessSwitchTrapSaved

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessSwitch (IssueBytes)
open SlotModel.Schedule (stateWord modeAddr ParkedBytes)
open SlotModel.SysTransition (IssuedAt AnswerWords FastResult)
open SlotModel.ProcessRun (ForkBirth)
open Direct.SysTransition (fetchedFlags sanitize returnFlags savedRegs_get)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

structure ChildSaved (s : TraceStates) (j : Nat) (q : Fin 16) (x : PlatformState) : Prop where
  words : AnswerWords q (view (s (j+1))) 0 x.cpu.external
  state : stateWord x.cpu.external q = 1
  mode : memLoad x.cpu.external (modeAddr q) 32 = 0

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {s : TraceStates} {p q : Fin 16} {j l : Nat} {ip ret : Addr}

theorem childSaved (birth : ForkBirth (s j) ip p q x)
    (words : AnswerWords q (view (s (j+1))) 0 x.cpu.external) :
    ChildSaved s j q x :=
  ⟨words,(ProcessRun.field_load x q (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec birth.runnable),birth.mode⟩

theorem ChildSaved.frame (old : ChildSaved s j q x)
    (fr : Frame (IssueBytes q) x.cpu.external y.cpu.external) : ChildSaved s j q y := by
  have kept := fr.mono (Q := ParkedBytes q) fun _ hp => .inr hp
  exact ⟨RunGuardCold.Blocked.answerSaved (fr.mono fun _ hp => .inl hp) old.words,
    (kept.load (n := 32) (ParkedBytes.state q)).trans old.state,
    (kept.load (n := 32) (ParkedBytes.mode q)).trans old.mode⟩

variable [Kernel.Proofs.NetworkConfig]

theorem ChildSaved.registers (old : ChildSaved s j q x)
    (issue : IssuedAt w e s j p ip) (out : FastResult w x q ret (view x) (s l)) :
    ProcessView.Registers s j l ∧ (s l).cpu.GPR[0] = 0 := by
  have regs := issue.origin.regs
  obtain ⟨pc,fl,_,_⟩ := old.words.user (s j).cpu regs
  have rcx : regRcx (s (j+1)).cpu = ip :=
    (congrArg (·[1]) regs).trans (Direct.SysTransition.saved_arguments (s j).cpu ip).2.1
  refine ⟨⟨(out.frame.1.trans pc).trans rcx.symm,?_,?_⟩,out.answerRegs old.words 0 (by decide)⟩
  · exact out.frame.2.2.trans (congrArg (fun f => returnFlags (sanitize f)) fl)
  intro g hg ne
  change _ = if g = 1 then regRcx (s (j+1)).cpu else
    if g = 11 then sanitize (fetchedFlags (s j).cpu.RFLAGS) else (s j).cpu.GPR[g]
  rw [rcx,out.answerRegs old.words g hg,ite_eq_right ne,regs,savedRegs_get,savedRegs_get]
  by_cases h : g = 11
  · subst g
    rfl
  simp [h]

end Kernel.Proofs.Direct.ProcessFiles
