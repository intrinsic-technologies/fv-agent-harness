import Kernel.Proofs.ProcessOutReleaseStores
import Kernel.Proofs.ProcessFilesClose
import Kernel.Proofs.ProcessFilesDup

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.OutReleaseSplit [
  Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite => Kernel.Proofs.Registry.PC.Avoid.OtherSite,
  Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert => Kernel.Proofs.Registry.PC.Avoid.OtherCert,
  Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert => Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert,
  Kernel.Proofs.FileCloseReplay.Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Reap.sysCloseAvoid =>
    Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Reap.sysCloseAvoid,
  Kernel.Proofs.FileDupReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.sys_dup2V =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.sys_dup2V
] in
  Kernel.Proofs.Direct.ProcessFiles.closeCert
  Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.splitDup

namespace Kernel.Proofs.Direct.ProcessOutside.Release.Replies
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AtSchedule raxCell stateCell)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false

variable {w : InitialWorld} {i : Fin 16} {x y u : View} {c : PlatformState}
  {j : Nat} {ip : Addr} {s : TraceStates}

omit [Kernel.Proofs.NetworkConfig] in
open SlotModel.FsRecovery.SysClose in
theorem close {U : Fin 4 → Prop} (fresh : Fresh i u y)
    (hd : SlotModel.SysTransition.Handler y 5 0x200cae x) (rt : RuntimeTables w y.ram)
    (ready : memLoad y.ram (stateCell i) 32 = 1) (keep : ∀ q, U q → UsedAt (closedRam x i) q) :
    LeafCert (ReleaseP U) (cost x i 0x123ff18 + 14) x
      (fun z => AtSchedule z ∧ RuntimeTables w z.ram ∧
        ∃ v, Exit x i 0x123ff18 0x200cae poolWords v ∧
          z.ram = memStore v.ram (raxCell i) (result x i)) := by
  have body := Kernel.Proofs.OutReleaseSplit.Kernel.Proofs.Direct.ProcessFiles.closeCert
    fresh hd rt ready keep
  apply AvoidCert.bind body
  rintro v ⟨ex,reply⟩
  apply AvoidCert.weaken reply
  rintro z ⟨sched,tables,ram⟩
  exact ⟨sched,tables,v,ex,ram⟩

open SlotModel.FsRun.Dup2 in
theorem dup (o : Origin s j i ip u) (fresh : Fresh i u y)
    (hd : SlotModel.SysTransition.Handler y 28 0x200cae x) (mt : Matches x (view c))
    (rt : RuntimeTables w (view c).ram) :
    LeafCert (ReleaseP (UseSet (view c) i rt.files))
      (prologueCost (view c) i + tailCost (view c) i rt.files + 14) (view c)
      (fun t => ∃ z, Dup2Exit w i (view c) rt.files z ∧ AtSchedule t ∧
        t.ram = memStore z.ram (raxCell i) z.regs[0]) := by
  have body := Kernel.Proofs.OutReleaseSplit.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.splitDup
    o fresh hd mt rt
  apply AvoidCert.bind body
  rintro z ⟨_,ex,reply⟩
  exact AvoidCert.weaken reply fun _ result => ⟨z,ex,result⟩

end Kernel.Proofs.Direct.ProcessOutside.Release.Replies

copy_replay Kernel.Proofs.OutReleaseReplay [
  Kernel.Proofs.Direct.LoaderBoundary.Avoids => Kernel.Proofs.Direct.ProcessOutside.Release.Safe,
  Kernel.Proofs.Direct.LoaderBoundary.Avoids.nil => Kernel.Proofs.Direct.ProcessOutside.Release.Safe.nil,
  Kernel.Proofs.Direct.LoaderBoundary.Avoids.mono => Kernel.Proofs.Direct.ProcessOutside.Release.Safe.mono,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert => Kernel.Proofs.Direct.ProcessOutside.Release.Cert,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.done => Kernel.Proofs.Direct.ProcessOutside.Release.Cert.done,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.issue => Kernel.Proofs.Direct.ProcessOutside.Release.Cert.issue,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.bind => Kernel.Proofs.Direct.ProcessOutside.Release.Cert.bind,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.mono => Kernel.Proofs.Direct.ProcessOutside.Release.Cert.mono,
  Kernel.Proofs.Direct.LoaderBoundary.AvoidCert.weaken => Kernel.Proofs.Direct.ProcessOutside.Release.Cert.weaken,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedFrameWord =>
    Kernel.Proofs.Direct.ProcessOutside.Release.frameWord,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.avoid_sites =>
    Kernel.Proofs.Direct.ProcessOutside.Release.sites,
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
    Kernel.Proofs.Direct.ProcessOutside.Release.inodePut,
  Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.callInode =>
    Kernel.Proofs.Direct.ProcessOutside.Release.callInode
] in
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.ofilePutAvoid
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.sweepExec
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Reap.exitReleaseAvoid
  Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.finish
  Kernel.Proofs.Direct.ProcessOutside.Release.Replies.close
  Kernel.Proofs.Direct.ProcessOutside.Release.Replies.dup

namespace Kernel.Proofs.Direct.ProcessOutside.Release
set_option autoImplicit false

omit [Kernel.Proofs.NetworkConfig] in
theorem execSweep : ExecSweep :=
  @Kernel.Proofs.OutReleaseReplay.Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.sweepExec

omit [Kernel.Proofs.NetworkConfig] in
theorem exitRelease : ExitRelease :=
  @Kernel.Proofs.OutReleaseReplay.Kernel.Proofs.Direct.SlotModel.ProcessRun.Reap.exitReleaseAvoid

end Kernel.Proofs.Direct.ProcessOutside.Release
