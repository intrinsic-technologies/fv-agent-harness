import Kernel.Proofs.ProcessSetupScalarWrite
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessFilesInitialFrame

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe (FdTables)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRecovery.Close
open SlotModel.FsRecovery.SysClose
open SlotModel.Schedule (HeldBytes)
open NetRun.DenialVisit (ordinaryCallPlan debugProtection)
open ProcessSwitch (handlerEntry byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a d : PlatformState} {k j l n u t : Nat} {ip s dest : Addr} {x v : View}

private theorem closeMetadata (exit : Exit x i s dest n v) (st : Room s 56)
    (fd : FdTables x.ram) (pipes : NoRegular x.ram i) :
    Frame FsRun.Metadata x.ram v.ram := by
  have effect := exit.effect
  split at effect
  · have slot := index_handle fd effect.nz
    rw [number_eq] at slot
    have kind := pipes _ _ slot
    refine Frame.trans ?_ (putMetadata effect.put (nested st) ?_)
    · apply Frame.trans (m' := clear x.ram i (index x))
      · apply (clear_table _ _ _).mono
        intro p hp
        unfold FsRun.Metadata Window at hp
        unfold OutsideTable
        omega
      exact (pair_low st _ _).mono fun _ hp => (FsRun.TableBytes.records (.inl hp)).2
    · have unchanged (o : Fin 128) :
          tag (entryRam x.ram i (index x) s x.regs[5]) o = ofKind x.ram o.val := by
        rw [← tagKind x.ram o]
        unfold tag
        have off := KernelObjects.FdPipe.Linked.fileField_toNat (i := o.val) (off := 4) (by omega)
        apply (entry_objects st x.ram i (index x) x.regs[5]).load
        exact ⟨by omega,by omega,fun _ lo hi => by unfold ObjectArea; omega⟩
      rw [unchanged]
      exact kind
  rw [effect]
  exact .refl _

variable [Kernel.Proofs.NetworkConfig]

private theorem closeRunMetadata (sv : ServiceAt w e sig b k j l)
    (run : CloseRun w e sig b j 0 ip u a t d) :
    Frame FsRun.Metadata (traceWith e sig b j).cpu.external d.cpu.external := by
  obtain ⟨_,_,x,y,_,_,fresh,hd,mt,sel,_,_,_,_,_,_,z,v,_,_,ex,ram,mz⟩ := run.route
  have init := sv.entry.src.resources.tables.frame
    (run.entry.frame.mono fun _ hp => FsRun.Records.input hp)
  have tabs := (handler_tables fresh hd init sel.ready mt).frame (handler_frame fresh hd)
  have pre : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external x.ram :=
    (run.entry.frame.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)).trans
      ((fresh.frame.mono fun _ hp => tables_outside hp 0).trans
        ((handler_frame fresh hd).mono fun _ hp => FsRun.TableBytes.records hp))
  have atX := (sv.noRegular 0).channels (FsRun.TableBytes.channels pre)
  have store : Frame FsRun.TableBytes v.ram z.ram := by
    rw [ram]
    exact write_frame _ _ _
  exact (pre.mono fun _ hp => .inl hp).trans ((closeMetadata ex room tabs.files atX).trans
    ((store.mono fun _ hp => .inl hp).trans (mz.mem.mono fun _ hp =>
      FsRun.Records.input (FsRun.TableBytes.records (.inl hp)))))

theorem serviceClose (sv : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 5) :
    ServiceCut w e sig b j l := by
  have entry := sv.entry
  obtain ⟨_,_,path⟩ := SlotModel.FsRecovery.SysClose.Replay.closeTyped call entry.src nr
  have phys := ordinaryCallPlan (handlerEntry entry) (debugProtection entry.here.boot) path fun s => s
  obtain ⟨t,d,jt,tl,_,_,_,_,pre,body,len,run⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered sv.lt sv.user.1
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨r,post⟩ := run.post call entry.src pre body len nr
  have pk : RunGuardCold.Altered.Pick w e sig b j n 0 ip r 1 t d :=
    ⟨entry.here,entry.src,chk,call,post⟩
  have ready := pk.ready (by decide) (run.resources call entry.src pre body post.tables)
  exact ⟨t,d,by omega,tl,sv.initial.metadata (closeRunMetadata sv run),
    (run.held (v := 1) (by decide)).mono fun _ hp => HeldBytes.ofParked hp,.inl ⟨r,ready⟩⟩

end Kernel.Proofs.Direct.ProcessSetup
