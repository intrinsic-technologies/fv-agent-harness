import Kernel.Proofs.SetupPathSpec
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessFilesInitialFrame
import Kernel.Proofs.FsRunReply
import Kernel.Proofs.VisitRefusalQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (ordinaryCallPlan debugProtection)
open SlotModel.Schedule (HeldBytes)
open RunGuardCold.Fresh (FreshKeep)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

theorem framedService : FramedService := by
  intro w e sig b k j l n ip cost m r service call pos plan
  have entry := service.entry
  have phys := ordinaryCallPlan (ProcessSwitch.handlerEntry entry) (debugProtection service.boot)
    plan fun s => .inl s
  obtain ⟨t,d,jt,tl,_,_,path,lo,_,_,out⟩ :=
    ProcessSwitch.byUser phys (fun s => s.priv) rfl entry.here.covered service.lt service.user.1
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call service.boot src.user chk src.registered path
  have ready : RunGuardCold.AnswerReady w e sig b (UserResources w) 0 r t d :=
    RunGuardCold.refusedReady entry.here src call pos
      ⟨path,lo,out.queued,out.conditions,
        ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
          ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
        svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers out.queued⟩
  have ram := service.initial.metadata ((FsRun.TableBytes.queued out.queued).mono fun _ hp => .inl hp)
  have kept : Frame (FreshKeep 0) (traceWith e sig b j).cpu.external d.cpu.external :=
    out.queued.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have peer := FreshKeep.held kept (v := 1) (by decide)
  exact ⟨t,d,by omega,tl,ram,peer.mono (fun _ hp => HeldBytes.ofParked hp),.inl ⟨r,ready⟩⟩

end Kernel.Proofs.Direct.ProcessSetup
