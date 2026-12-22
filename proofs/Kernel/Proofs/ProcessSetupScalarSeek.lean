import Kernel.Proofs.ProcessSetupScalarSpec
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessFilesInitialFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.Schedule (HeldBytes)
open NetRun.DenialVisit (ordinaryCallPlan debugProtection)
open ProcessSwitch (handlerEntry byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l n : Nat} {ip : Addr}

theorem serviceSeek (sv : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 6) :
    ServiceCut w e sig b j l := by
  have entry := sv.entry
  obtain ⟨_,_,path⟩ := SlotModel.SysSeek.Replay.seekTyped call entry.src nr
  have phys := ordinaryCallPlan (handlerEntry entry) (debugProtection entry.here.boot) path fun s => s
  obtain ⟨t,d,jt,tl,_,_,_,_,pre,body,len,run⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered sv.lt sv.user.1
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨r,post⟩ := run.post call entry.src pre body len
  have pk : RunGuardCold.Altered.Pick w e sig b j n 0 ip r 1 t d :=
    ⟨entry.here,entry.src,chk,call,post⟩
  have ready := pk.ready (by decide) (run.resources call entry.src pre body post.tables)
  refine ⟨t,d,by omega,tl,sv.initial.metadata (run.keep.mono ?_),
    (run.held (v := 1) (by decide)).mono fun _ hp => HeldBytes.ofParked hp,.inl ⟨r,ready⟩⟩
  intro q hp
  have tab : FsRun.TableBytes q := .inl hp
  refine ⟨tab.records.input,tab.call 0,?_⟩
  unfold FsRun.Metadata Window at hp
  omega

theorem serviceFcntl (sv : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 29) :
    ServiceCut w e sig b j l := by
  have visit := handlerEntry sv.entry
  obtain ⟨_,_,path⟩ := NetRun.DenialVisit.FcntlRow.fcntlTypedKeep visit call nr
  have phys := ordinaryCallPlan visit (debugProtection visit.here.boot) path fun s => s
  obtain ⟨t,d,jt,tl,_,_,⟨r,post,res,_,held⟩,fr⟩ :=
    byUser phys (fun s => s.priv) rfl visit.here.covered sv.lt sv.user.1
  have chk := (visit.log.user visit.src.user.cpu.ready.slot.user.cpl).1
  have pk : RunGuardCold.Altered.Pick w e sig b j n 0 ip r 1 t d :=
    ⟨visit.here,visit.src,chk,call,post⟩
  refine ⟨t,d,by omega,tl,sv.initial.metadata (fr.mono ?_),
    (held 1 (by decide)).mono fun _ hp => HeldBytes.ofParked hp,
    .inl ⟨r,pk.ready (by decide) res⟩⟩
  intro q hp
  have tab : FsRun.TableBytes q := .inl hp
  refine ⟨tab.records.input,tab.call 0,?_⟩
  simp only [FsRun.Metadata,Window,Fin.val_zero] at hp ⊢
  omega

end Kernel.Proofs.Direct.ProcessSetup
