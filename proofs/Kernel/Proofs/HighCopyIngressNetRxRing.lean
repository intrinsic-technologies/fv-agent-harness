import Kernel.Proofs.HighCopyIngressNetRxCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.RunService (GuardedCpu)
open Direct.RunIngress.RxCopy (RingTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k h : Nat} {o : StepObs} {x : View}
  {pkt : RxCompletion} {live : List RxCompletion}

theorem RxHitTick.ring (hw : valid w) (edge : Edge e sig k a c o)
    (s : RxHitTick w e sig b j h pkt live x k a c o) : RingTick e sig b k a c o := by
  rcases s with probe | ⟨_,_,_,decision⟩ | ⟨_,(leaf|copy)|repost⟩
  · have cpu := (RxProbeTick.progress probe hw).guarded
    exact ⟨edge,.inl (cpu.cpu.preserves cpu.empty cpu.register)⟩
  · exact RxDecisionTick.ring hw edge decision
  · have cpu := (rxLeafProgress hw leaf).guarded
    exact ⟨edge,.inl (cpu.cpu.preserves cpu.empty cpu.register)⟩
  · exact copy.ring
  · exact RxRepostTick.ring hw edge repost

theorem RxCallTick.device (hw : valid w) (edge : Edge e sig k a c o)
    (s : RxCallTick w e sig b j k a c o) : RingTick e sig b k a c o ∧
    Direct.HighCert.Backing a.cpu.external c.cpu.external := by
  have passive (cpu : GuardedCpu w e sig k a c o) : RingTick e sig b k a c o ∧
      Direct.HighCert.Backing a.cpu.external c.cpu.external :=
    ⟨⟨edge,.inl (cpu.cpu.preserves cpu.empty cpu.register)⟩,HighCert.replayPresent edge cpu.log⟩
  rcases s with ⟨pre,_⟩|⟨leaf,_⟩|⟨_,⟨probe,_⟩|⟨_,leaf|⟨_,_,hit⟩⟩⟩
  · exact passive (Prefix.passive (b := b) hw pre).1
  · exact passive (rxLeafProgress hw leaf).guarded
  · exact passive (RxProbeTick.progress probe hw).guarded
  · exact passive (rxLeafProgress hw leaf).guarded
  · exact ⟨RxHitTick.ring hw edge hit,(RxHitTick.memory hw edge hit).2⟩

open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant Transfer)

theorem RxCallExit.transfer {ip : Addr}
    (out : RxCallExit w e sig b j ip k c)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j) :
    Transfer (traceWith e sig b) j k := by
  have actual := out.actual
  subst c
  obtain ⟨_,ans⟩ := out.answer
  rintro v (refusal|⟨wait,away⟩) _
  · exact (refusal.2.1 svc).elim
  have ne : v ≠ 0 := by
    intro eq
    subst v
    exact away ⟨ent.src.user.cpu.ready.slot.user.cpl,ent.src.user.cpu.ready.slot.active⟩
  refine ⟨fun user => ?_,fun _ => ⟨?_,wait.2.held (SysTransition.OutsideS.held rxApart out.frame ne)⟩⟩
  · have bad := ans.selected.ready.core.priv.symm.trans user.1
    contradiction
  · refine (ProcessRun.field_load _ v (off := 688) (by decide)).trans ?_
    refine (congrArg UInt32.toBitVec (ans.state v)).trans ?_
    exact (ProcessRun.field_load _ v (off := 688) (by decide)).symm.trans wait.1

end Kernel.Proofs.Direct.SlotModel.NetRow
