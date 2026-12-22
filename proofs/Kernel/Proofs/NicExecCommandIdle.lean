import Kernel.Proofs.NicExecCommandBetween
import Kernel.Proofs.NicBarControlRun
import Kernel.Proofs.NicBarEventCredit
import Kernel.Proofs.NicAdminSubmitPrepare

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState} {o : StepObs} {h k : Nat}

variable {i j : Nat} {w : InitialWorld} {P : Check}

theorem Between.submit (p : Between h x.nic.dev) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (admin : AdminRegs x.nic.cfg x.cpu.external) (aenq : AenqRegs x.nic.cfg x.cpu.external) :
    Submit.ReadyToSubmit h x :=
  let q := p.quiet
  ⟨dma,p.idle,fun _ => ⟨dma,q.pool,q.receive,admin,aenq,q.read,q.tail,q.pending⟩,
    ⟨dma,⟨q.read,p.idle,q.tail,q.pending⟩,aenq,.inl ⟨q.pool,q.receive⟩⟩⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Between.pay (p : Between 4 x.nic.dev) (state : EventState 0 false x)
    (paid : Credit w e sig 0x209ba6 (.imm 16) 0 k x j y) :
    Between 4 y.nic.dev := by
  obtain ⟨l,b,obs,rfl,path,ret,event⟩ := paid.observed
  have pre := p.through state.dma path fun irq => irq.quiet.tracked.quiet.2.2
  have quiet := path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ irq => irq.quiet
  have here := (state.throughQuiet quiet).1.state
  let a := beginStep b.nic.cfg b.nic.dev
    (store b.cpu.external Reg.aenqHead ((Source.imm 16).value (view b)))
  let ack := setReg a Reg.aenqHead sentinel.toNat
  let t := withCtrl ack {b.nic.dev.ctrl with credits := 0+16}
  have ok : AcceptHead a.nic 0 := ⟨pre.layout.live,here.ring.room,here.ring.used,
    .inl (by change b.nic.dev.ctrl.groups ≠ _; rw [pre.layout.groups (by decide)]; decide)⟩
  have regs : AenqRegs b.nic.cfg a.ram :=
    here.aenq.keep ((control_store b.cpu.external ((Source.imm 16).value (view b))
      (off := Reg.aenqHead) (by unfold OtherWord; decide)).mono fun _ hp => .inl hp)
  have handled : obs.mmioWrites.foldl handle a = t := by
    rw [event,List.foldl_cons,List.foldl_nil]
    exact aenq_handle a ok (by decide) regs
  have same : ack.nic = b.nic.dev :=
    (Service.Shadow.write a (off := Reg.aenqHead) (by decide) sentinel.toNat).1
  apply Between.step ret.edge ret.ram here.dma t handled
  change Between 4 {ack.nic with ctrl := {b.nic.dev.ctrl with credits := 0+16}}
  rw [same]
  exact pre.credit _

end Kernel.Proofs.Direct.NicExec.Admin
