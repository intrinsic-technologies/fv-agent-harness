import Kernel.Proofs.ProcessSetupScalarWrite
import Kernel.Proofs.ProcessSetupVectorSpec
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessFilesReadFrame
import Kernel.Proofs.ProcessFilesInitialFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (RetryNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l n : Nat} {ip : Addr}

theorem serviceRead (tables : DispatchTables) (reply : ServiceReply)
    (sv : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 0) :
    ServiceCut w e sig b j l := by
  have entry := ProcessSwitch.handlerEntry sv.entry
  obtain ⟨c0,front⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => VisitRead.routedRead o nr
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable front.history
    (S := fun t c => Replied w e sig b j 0 ip t c ∧ ProcessFiles.Initial c.cpu.external) (by
    rintro u h ⟨span,_,req,hm,_,_,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    rw [nr] at hd
    have dispatch := tables ent fresh hd mt
    obtain ⟨ready,seg,callR,stk,res,fs,arg,code,_⟩ :=
      readEntry call entry.src pre ent hist rd kc fresh hd mt
    obtain ⟨nb,_,path⟩ := SlotModel.SysTransition.readTrapPlanXKS (C := (0 : Fin 16) ≠ 0)
      (sig := sig) (j := u) call.env ready seg id callR stk res fs arg (by decide) code
    have phys := VisitRead.bodyPlan entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd mt path
      SlotModel.SysTransition.slotStores_dma (SlotModel.SysTransition.slotStores_nic sv.boot.1)
    refine ⟨nb,phys.weaken ?_⟩
    rintro t c ⟨body,secure,mx,post,cs⟩
    refine ⟨readFinish entry.src call pre ent hist rd kc kp dk fresh hd mt body secure mx post cs,
      sv.initial.metadata ((dispatch.mono fun _ hp => .inl hp).trans ?_)⟩
    obtain ⟨_,_,_,_,_,_,_,out,rel,_⟩ := post
    exact (ProcessFiles.readPreserved out).1.trans (rel.direct.mem.mono fun _ hp =>
      FsRun.Records.input (FsRun.TableBytes.records (.inl hp))))
  exact reply sv call (by rw [nr]; unfold RetryNumber; decide) (cost := c0+183+m)
    (by omega) plan

theorem serviceWrite (tables : DispatchTables) (reply : ServiceReply)
    (sv : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 1) :
    ServiceCut w e sig b j l := by
  have entry := ProcessSwitch.handlerEntry sv.entry
  obtain ⟨c0,front⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => VisitWrite.routedWrite o nr
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable front.history
    (S := fun t c => Replied w e sig b j 0 ip t c ∧ ProcessFiles.Initial c.cpu.external) (by
    rintro u h ⟨span,_,req,hm,_,_,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    rw [nr] at hd
    have dispatch := tables ent fresh hd mt
    have pipes := (sv.noRegular 0).channels (FsRun.TableBytes.channels dispatch)
    obtain ⟨ready,seg,wsrc,code⟩ := writeEntry call entry.src pre ent hist rd kc fresh hd mt
    obtain ⟨nb,_,path⟩ := SlotModel.SysTransition.writeTrapPlanSK (C := (0 : Fin 16) ≠ 0)
      (sig := sig) (k := u) call.env sv.boot.1 id wsrc ready seg code
    have body := VisitRead.bodyPlan entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd mt path
      (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_dma hp)
      (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_nic sv.boot.1 hp)
    refine ⟨nb,body.weaken ?_⟩
    rintro t c ⟨ticks,secure,mx,post,cs⟩
    refine ⟨finishOf entry.src call pre ent hist rd kc kp dk fresh hd mt ticks secure mx
      post (fun _ out => writeDone rfl wsrc out) cs,
      sv.initial.metadata ((dispatch.mono fun _ hp => .inl hp).trans ?_)⟩
    obtain ⟨_,_,_,_,_,_,_,out,rel,_⟩ := post
    exact (writeMetadata wsrc out pipes).trans (rel.direct.mem.mono fun _ hp =>
      FsRun.Records.input (FsRun.TableBytes.records (.inl hp))))
  exact reply sv call (by rw [nr]; unfold RetryNumber; decide) (cost := c0+183+m)
    (by omega) plan

end Kernel.Proofs.Direct.ProcessSetup
