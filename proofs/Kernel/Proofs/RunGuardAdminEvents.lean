import Kernel.Proofs.NicBarAqSignal
import Kernel.Proofs.NicAdminSubmitFirst
import Kernel.Proofs.RunGuardAdminRing
import Kernel.Proofs.DmaRunPollInputs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions Registry FlowCert NicBar NicAdmin.Submit
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k i j h : Nat} {o : StepObs} {cmd : ByteArray}

theorem pollRing (edge : Edge e sig k x y o) (q : PollEdge w e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (ring : EventRing x.nic.dev x.cpu.external 0 false)
    (poll : DmaRun.EarlyPoll x.nic.cfg x.nic.dev x.cpu.external) :
    EventRing y.nic.dev y.cpu.external 0 false := by
  obtain ⟨m,ret,cpu⟩ := q.cpu
  have mem : Frame ControlMem x.cpu.external m :=
    cpu.mono fun _ hp => ControlMem.writable dma hp
  have inputs : Frame DmaRun.InputByte x.cpu.external m := by
    refine cpu.mono fun p hp => .inl ?_
    rw [dma]
    exact DmaRun.input_dma p hp
  exact earlyRing edge ret dma (beginStep x.nic.cfg x.nic.dev m)
    (by rw [q.pre.live.quiet.2.2,List.foldl_nil])
    (poll.frame inputs (mem.mono fun _ hp => .inl hp))
    (ring.frame (mem.mono fun _ hp => .inr (.inr hp)))

theorem firedRing (f : Fired w e sig h cmd i b k x y o)
    (state : EventState 0 false b) (idle : AdminIdle b.nic.dev)
    (run : b.nic.dev.resetting = false) (regs : AdminRegs b.nic.cfg b.cpu.external)
    (head : b.nic.dev.adminHead = h) (bytes : NicAdmin.wire h cmd = NicAdmin.earlyWire h) :
    EventRing y.nic.dev y.cpu.external 0 false := by
  have prior := state.aq (f.pauses.map fun _ _ _ _ _ step => AqQuiet.ofQuiet step.1)
  have same := (idle.quiet f.pauses).1
  have ready : AdminIdle x.nic.dev := same.symm ▸ idle
  have ix : x.nic.dev.adminHead = h := by rw [same,head]
  have eq : (h+1).toUInt32.toNat = x.nic.dev.adminHead+1 := by
    have small := ready.head
    rw [ix]
    have cases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> rfl
  have before : Frame EventPage x.cpu.external (sentRam x h) :=
    (control_store _ _ (off := Reg.aqDb) (by unfold OtherWord; decide)).mono
      fun _ hp => .inr (.inr hp)
  refine earlyBellRing f.issued.edge f.retired prior.state.dma _ f.event eq ready.early
    ready.head (by rw [same,run]) ready.free (f.registers regs state.aenq).1 ?_
    (prior.state.ring.frame before)
  rw [ix,← bytes]
  exact f.wireBytes

end Kernel.Proofs.Direct.RunGuardCold
