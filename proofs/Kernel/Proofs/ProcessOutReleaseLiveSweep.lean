import Kernel.Proofs.ProcessOutReleaseLiveCleanup
import Kernel.Proofs.ProcessOutReleaseSweep
import Kernel.Proofs.ProcessFilesCloseReady

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.OutReleaseLiveReplay [
  Kernel.Proofs.Direct.LoaderBoundary.Avoids => Kernel.Proofs.Direct.ProcessOutside.Release.Safe,
  Kernel.Proofs.Direct.LoaderBoundary.Avoids.nil => Kernel.Proofs.Direct.ProcessOutside.Release.Safe.nil,
  Kernel.Proofs.Direct.LoaderBoundary.Avoids.mono => Kernel.Proofs.Direct.ProcessOutside.Release.Safe.mono,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert => Kernel.Proofs.Direct.ProcessOutside.Release.Live.Cert,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.done => Kernel.Proofs.Direct.ProcessOutside.Release.Live.Cert.done,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.issue => Kernel.Proofs.Direct.ProcessOutside.Release.Live.Cert.issue,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.bind => Kernel.Proofs.Direct.ProcessOutside.Release.Live.Cert.bind,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.mono => Kernel.Proofs.Direct.ProcessOutside.Release.Live.Cert.mono,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.weaken => Kernel.Proofs.Direct.ProcessOutside.Release.Live.Cert.weaken,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedFrameWord =>
    Kernel.Proofs.Direct.ProcessOutside.Release.frameWord,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.avoid_sites =>
    Kernel.Proofs.Direct.ProcessOutside.Release.Live.sites,
  Kernel.Proofs.Registry.PC.ReapJournal.above => Kernel.Proofs.Direct.ProcessOutside.Release.above,
  Kernel.Proofs.Registry.PC.ReapJournal.cwdWord => Kernel.Proofs.Direct.ProcessOutside.Release.cwd,
  Kernel.Proofs.Registry.PC.ReapJournal.refsWord => Kernel.Proofs.Direct.ProcessOutside.Release.refsWord,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.avoid_fdArea => Kernel.Proofs.Direct.ProcessOutside.Release.fdArea,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.avoid_fileField => Kernel.Proofs.Direct.ProcessOutside.Release.fileStore,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.avoid_pipeField => Kernel.Proofs.Direct.ProcessOutside.Release.pipe,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.avoid_pipeRow => Kernel.Proofs.Direct.ProcessOutside.Release.pipeRow,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.avoid_used => Kernel.Proofs.Direct.ProcessOutside.Release.used,
  Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.avoidStack => Kernel.Proofs.Direct.ProcessOutside.Release.dupStack,
  Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.avoidRef => Kernel.Proofs.Direct.ProcessOutside.Release.dupRef,
  Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Inode.ramfs_inode_put_exact =>
    Kernel.Proofs.Direct.ProcessOutside.Release.Live.inodePut,
  Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.callInode =>
    Kernel.Proofs.Direct.ProcessOutside.Release.Live.callInode
] in
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.sweepExec
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Reap.exitReleaseAvoid
  Kernel.Proofs.Direct.ProcessOutside.Release.Replies.close
  Kernel.Proofs.OutReleaseSplit.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.splitDup

namespace Kernel.Proofs.Direct.ProcessOutside.Release.Live
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AtSchedule raxCell)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open SlotModel.FsRun.Dup2
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {w : InitialWorld} {i : Fin 16} {x y u z t : View} {c : PlatformState}
  {j : Nat} {ip : Addr} {s : TraceStates}

theorem dup (o : Origin s j i ip u) (fresh : Fresh i u y)
    (hd : SlotModel.SysTransition.Handler y 28 0x200cae x) (mt : Matches x (view c))
    (rt : RuntimeTables w (view c).ram) :
    Cert (Widen (ReleaseP (UseSet (view c) i rt.files))) Avoid.OtherSite
      (prologueCost (view c) i + tailCost (view c) i rt.files + 14) (view c)
      (fun t => ∃ z, Dup2Post (view c) i 0x200cae poolWords rt.files z ∧
        Dup2Exit w i (view c) rt.files z ∧ AtSchedule t ∧
        t.ram = memStore z.ram (raxCell i) z.regs[0]) := by
  have body := Kernel.Proofs.OutReleaseLiveReplay.Kernel.Proofs.OutReleaseSplit.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.splitDup
    o fresh hd mt rt
  apply Cert.bind body
  rintro z ⟨post,ex,reply⟩
  exact Cert.weaken reply fun _ result => ⟨z,post,ex,result⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem dupUnique {tables : FdTables x.ram}
    (hz : Dup2Post x i 0x200cae poolWords tables z)
    (ht : Dup2Post x i 0x200cae poolWords tables t) :
    z.ram = t.ram ∧ z.regs[0] = t.regs[0] := by
  rcases hz with ⟨ze,zr⟩ | ⟨a,za,ze,zh,_,_,zax,_,zr⟩ |
    ⟨a,zo,_,za,ze,_,_,zax,_,_,zp,zr⟩
  · rcases ht with ⟨_,tr⟩ | ⟨_,_,te,_⟩ | ⟨_,_,_,_,te,_⟩
    · exact ⟨zr.ram.trans tr.ram.symm,zr.result.trans tr.result.symm⟩
    · exact (te ze).elim
    · exact (te ze).elim
  · rcases ht with ⟨te,_⟩ | ⟨b,tb,_,_,_,_,tax,_,tr⟩ | ⟨_,occ,_⟩
    · exact (ze te).elim
    · refine ⟨?_,zax.trans tax.symm⟩
      rw [zr,tr]
      simp only [emptyRam,frame_body za,file_body za,flags_body za,
        frame_body tb,file_body tb,flags_body tb]
    · exact (occ zh).elim
  rcases ht with ⟨te,_⟩ | ⟨_,_,_,empty,_⟩ | ⟨b,_,_,tb,_,_,_,tax,_,_,tp,tr⟩
  · exact (ze te).elim
  · exact (zo empty).elim
  refine ⟨?_,zax.trans tax.symm⟩
  rw [zr,tr,zp.ram,tp.ram]
  simp only [callRam,frame_body za,file_body za,flags_body za,
    frame_body tb,file_body tb,flags_body tb]

omit [Kernel.Proofs.NetworkConfig] in
theorem execSweep : ExecSweep :=
  @Kernel.Proofs.OutReleaseLiveReplay.Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.sweepExec

omit [Kernel.Proofs.NetworkConfig] in
theorem exitRelease : ExitRelease :=
  @Kernel.Proofs.OutReleaseLiveReplay.Kernel.Proofs.Direct.SlotModel.ProcessRun.Reap.exitReleaseAvoid

end Kernel.Proofs.Direct.ProcessOutside.Release.Live
