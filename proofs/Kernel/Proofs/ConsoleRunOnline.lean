import Kernel.Proofs.ConsoleRunStatus
import Kernel.Proofs.DmaRunOnline
import Kernel.Proofs.EgressRunRegisters

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {state : TraceStates} {obs : TraceEvents} {k : Nat} {online : Bool}
  {a c : PlatformState} {o : StepObs} {i : Ena.Input} {e : PlatformEnv}
  {sig : SignalSchedule} {t : BusCpu} {w : InitialWorld}

theorem aenq_after (e : PlatformEnv) (a : PlatformState) (t : BusCpu)
    (regs : NicBar.AenqRegs a.nic.cfg a.cpu.external)
    (quiet : Kernel.Proofs.Checked.Ena.barEvents a.nic.cfg a.cpu.external = [])
    (bar : Frame a.nic.cfg.bar0Range.contains a.cpu.external t.external.ram) :
    NicBar.AenqRegs (complete e a t).1.nic.cfg (complete e a t).1.cpu.external := by
  have events := Service.Shadow.events_frame quiet (bar.mono fun _ h => h.1)
  exact (regs.beforeService bar).keep
    (EgressRun.service_config (cfg := a.nic.cfg) a.nic.dev (e.nicInput a.stepNum) (e.rxFrames a.stepNum)
      (by rw [events]; simp))

structure OnlineStatus (state : TraceStates) (obs : TraceEvents) (k : Nat) (online : Bool) : Prop
    extends Status state obs k online where
  idle : online = true → DmaRun.BootIdle (state k).nic.dev
  aenq : online = true → NicBar.AenqRegs (state k).nic.cfg (state k).cpu.external

theorem OnlineStatus.step (h : OnlineStatus state obs k online) (atK : state k = a)
    (atNext : state (k+1) = (complete e (raiseSignal (sig k) a) t).1)
    (out : obs k = (complete e (raiseSignal (sig k) a) t).2)
    (_hw : valid w) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (_bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (quiet : Kernel.Proofs.Checked.Ena.barEvents a.nic.cfg a.cpu.external = [])
    (keep : Frame a.nic.cfg.bar0Range.contains a.cpu.external t.external.ram)
    (flag : ramReadU32 t.external.ram KernelLinkMap.pinned.nicOnlineFlag =
      ramReadU32 a.cpu.external KernelLinkMap.pinned.nicOnlineFlag) :
    OnlineStatus state obs (k+1) online := by
  have stable : ramReadU32 (state (k+1)).cpu.external KernelLinkMap.pinned.nicOnlineFlag =
      ramReadU32 (state k).cpu.external KernelLinkMap.pinned.nicOnlineFlag := by
    rw [atNext,atK,DmaRun.online_flag (a := raiseSignal (sig k) a) (by rw [(raised_fields (sig k) a).1,dma]) e t,flag]
  have live : Online (state k) → Online (state (k+1)) ∧
      DmaRun.BootIdle (state (k+1)).nic.dev ∧ LinkStep (state k) (state (k+1)) (obs k) := by
    intro pre
    have eq : online = true := by
      have test := pre.1.symm.trans h.published.1
      cases online with
      | true => rfl
      | false => exact ((show (1 : UInt32) ≠ 0 by decide) test).elim
    have idle := h.idle eq
    have paid := (h.pending eq).budget
    have regs := h.aenq eq
    rw [atK] at pre idle paid regs
    rw [atK,atNext,out]
    generalize sig k = signal
    rcases signal with _ | (_ | _)
    all_goals
      obtain ⟨next,post,event⟩ := DmaRun.online_step (a := a) (t := t)
        e dma pre idle quiet keep (flag.trans pre.1) paid regs
      exact ⟨next,post,LinkStep.ofEvent event⟩
  refine ⟨h.toStatus.succ stable (fun on => ⟨(live on).1,(live on).2.2⟩),
    fun on => (live (h.published.2.mp on).1).2.1,?_⟩
  intro on
  have regs := h.aenq on
  rw [atK] at regs
  rw [atNext]
  generalize sig k = signal
  rcases signal with _ | (_ | _) <;> exact aenq_after e a t regs quiet keep

end Kernel.Proofs.Direct.Console
