import Kernel.Proofs.QueueBootDisableTx
import Kernel.Proofs.NicAdminSubmitPoll
import Kernel.Proofs.NicBarControlRun

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open FlowCert (disableBytes armAdmin)
open NicAdmin (wire AqBytes)
open NicAdmin.Submit (sentRam)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k h : Nat} {up : Bool} {o : StepObs} {m : Ram} {cfg : Ena.Config}

theorem Request.bellTx (pre : Request x.nic.dev)
    (rx : RunService.Active e sig b 0 [] k x) (state : EventState h up x)
    (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some (sentRam x 10))
    (event : o.mmioWrites = [⟨Reg.aqDb,11⟩])
    (regs : AdminRegs x.nic.cfg x.cpu.external)
    (bytes : AqBytes (sentRam x 10) 10 (wire 10 disableBytes)) : TxSame y.nic.dev x.nic.dev := by
  let s := beginStep x.nic.cfg x.nic.dev (sentRam x 10)
  let a := handle s ⟨Reg.aqDb,11⟩
  have ready : x.nic.dev.resetting = false := by
    obtain ⟨_,run⟩ := rx
    exact run.enabled.1
  obtain ⟨armed,admin⟩ := FlowCert.adminHandle s 11 ready state.idle.admin
    (regs.keep (sentRam.config x 10)) pre.openAQ
  have fr : Frame ControlMem (sentRam x 10) a.ram := by
    unfold a
    rw [FlowCert.adminCapture s 11 ready state.idle.admin pre.openAQ]
    exact control_write s _ (off := Reg.aqDb) (by unfold OtherWord; decide)
  refine pre.edgeTxSame rx edge ret a (by rw [event]; rfl) armed admin
    (bytes.frame (by decide) ?_)
  intro p hp
  refine fr p (.inr (.inl ?_))
  change 0x1601000 ≤ p.toNat ∧ p.toNat < 0x1601000+2048 at hp
  unfold Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Request.pollTx (pre : Request x.nic.dev)
    (rx : RunService.Active e sig b 0 [] k x) (_ring : EventRing x.nic.dev x.cpu.external h up)
    (edge : Edge e sig k x y o) (chk : NicAdmin.Submit.PollEdge w e sig k x y o)
    (pending : x.nic.dev.ctrl.adminTail = some 11) (regs : AdminRegs x.nic.cfg x.cpu.external)
    (bytes : AqBytes x.cpu.external 10 (wire 10 disableBytes)) : TxSame y.nic.dev x.nic.dev := by
  obtain ⟨m,ret,cpu⟩ := chk.cpu
  have dma := rx.scheduled.dma
  have mem : Frame ControlMem x.cpu.external m := cpu.mono fun _ hp => hp.writable dma
  have arm : x.nic.dev = armAdmin x.nic.dev 11 := by
    unfold armAdmin
    rw [← pending]
  refine pre.edgeTxSame rx edge ret (beginStep x.nic.cfg x.nic.dev m)
    (by rw [chk.pre.live.quiet.2.2,List.foldl_nil]) arm
    (regs.keep (mem.mono fun _ hp => .inl hp)) (bytes.frame (by decide) ?_)
  intro p hp
  refine mem p (.inr (.inl ?_))
  change 0x1601000 ≤ p.toNat ∧ p.toNat < 0x1601000+2048 at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.NicBar.LinkDisable
