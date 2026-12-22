import Kernel.Proofs.NicExecStopBar
import Kernel.Proofs.NicBarRxHistory
import Kernel.Proofs.RunServiceLink
import Kernel.Proofs.NanoTimeFrequency
import Kernel.Proofs.NicBarControlRun
import Kernel.Proofs.NicExecCounters
import Kernel.Proofs.NicExecQueueReturn
import Kernel.Proofs.RegistryPCSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k j : Nat}
  {b x y z : PlatformState} {o : StepObs}

theorem historyGuard (h : NicBar.RxHistory w e sig b i x k z)
    (hb : Booted pin w e b) (edge : Edge e sig k z y o)
    (guard : Guarded w e sig k z y o) :
    NicBar.RxHistory w e sig b i x (k+1) y := by
  have cpu : RunMac.BeforeStore e (steppedWith e sig b k) := by
    change RunMac.BeforeStore e (raiseSignal (sig k) (traceWith e sig b k))
    rw [h.tx.state]
    exact .ordinary guard
  obtain ⟨checks,adopted⟩ := h.mac.step hb.1 cpu.cpu cpu.protect cpu.skip.bytes
  have dma := h.mac.history.dma
  have bar := h.mac.history.bar
  rw [h.tx.state] at dma bar
  have idle := guard.1.noTx
  refine ⟨(h.tx.edge hb edge idle).2,adopted,
    (guard.flagAfter hb.1 dma bar edge).trans h.flag,?_⟩
  intro l lo hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with prev | rfl
  · exact h.steps l lo prev
  · exact ⟨checks,h.tx.authority hb edge idle⟩

structure ToPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (k : Nat) (z : PlatformState) : Prop where
  branch : Span e sig (Registry.PC.protect (Guarded w e sig)) i x k z
  advance : Advance w e 0x20913c x z
  ready : RunService.Preparing e sig b k z
  counters : Counters z.cpu.external
  control : NicBar.ControlRun 0 false e sig i x k z
  credits : z.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  history : NicBar.RxHistory w e sig b i x k z

structure AtLink (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : NicBar.Ready w e y
  pc : y.cpu.RIP = 0x2091bc
  base : y.cpu.GPR[14] = 0xa8000040
  ring : y.cpu.GPR[15] = 0x1607000
  regs : KeepsRegs NicBar.Rx.scratch x.cpu.GPR y.cpu.GPR
  frame : Frame (NicBar.Rx.Outside w) x.cpu.external y.cpu.external
  rx : RunService.BootRx e sig b j y
  control : NicBar.ControlRun 0 false e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  history : NicBar.RxHistory w e sig b i x j y
  posted : ∃ k z, ToPost w e sig b i x k z ∧ NicBar.Posted w e sig b k z j y

theorem AtLink.sp (out : AtLink w e sig b i x j y) : y.cpu.GPR[4] = x.cpu.GPR[4] :=
  out.regs 4 (by decide) (by decide)

theorem AtLink.bp (out : AtLink w e sig b i x j y) : y.cpu.GPR[5] = x.cpu.GPR[5] :=
  out.regs 5 (by decide) (by decide)

theorem AtLink.frequency (out : AtLink w e sig b i x j y) :
    NanoTime.mhz y.cpu.external = NanoTime.mhz x.cpu.external := by
  have hw := out.ready.cpu.world
  apply NanoTime.freq_frame
  apply out.frame.mono
  intro p hp
  refine ⟨Inputs.stable hw (by grind [Inputs]),?_,?_⟩
  · unfold NicMemory
    rw [nic_addr hw]
    change ¬ DeviceSafe p
    unfold DeviceSafe
    unfold inData at hp
    omega
  · unfold inData at hp
    unfold Window
    omega

theorem AtLink.txFrame (out : AtLink w e sig b i x j y) :
    Frame (Window 0x62a9e4 4) x.cpu.external y.cpu.external := by
  apply out.frame.mono
  intro p hp
  have wide : Window 0x62a9e4 8 p := by unfold Window at *; omega
  have prot := counterProtected out.ready.cpu.world wide
  refine ⟨prot.1,prot.2,?_⟩
  unfold Window at *
  omega

theorem ToPost.link (pre : ToPost w e sig b i x k z)
    (hb : Booted pin w e b) (base : x.cpu.GPR[14] = 0xa8000040)
    (posted : NicBar.Posted w e sig b k z j y) (ring : y.cpu.GPR[15] = 0x1607000)
    (control : NicBar.ControlRun 0 false e sig k z j y)
    (credits : y.nic.dev.ctrl.credits = z.nic.dev.ctrl.credits) :
    AtLink w e sig b i x j y := by
  have regs := (pre.advance.regs.mono (d := NicBar.Rx.scratch)
    (by simp [NicBar.Rx.scratch])).trans posted.keep
  refine ⟨posted.ready,posted.pc,(regs 14 (by decide) (by decide)).trans base,ring,regs,
    (pre.advance.frame.mono fun _ hp => hp.1).trans posted.frame,
    RunService.BootRx.posted posted pre.counters.rxHead,pre.control.trans control,
    credits.trans pre.credits,?_,k,z,pre,posted⟩
  exact posted.quietTx.fold (NicBar.RxHistory w e sig b i x) pre.history
    (fun _ _ _ _ prior edge q => prior.next hb edge q.1 q.2)

end Kernel.Proofs.Direct.NicExec.Queue
