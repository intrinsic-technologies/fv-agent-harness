import Kernel.Proofs.ProcessFilesMkdirAccount
import Kernel.Proofs.ProcessFilesMkdirLabel
import Kernel.Proofs.ProcessFilesMkdirAncestors
import Kernel.Proofs.ProcessFilesMkdirDelta
import Kernel.Proofs.ProcessFilesChmodSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (AtPath Inode generation owner mode nameAt inode parent Path)
open SlotModel.FsRun.Paths
open SlotModel.FsRun.Paths.VisitMkdir.Signed (Allocated)
open SlotModel.FsRun.SysOpen.Effect (CopySemantics)
open ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {i : Fin 16} {j l : Nat} {ip : Addr}
  {z : View} {path : Path}

theorem mkdirUid (arr : Arrived w e sig b j i ip 12 l h)
    (res : MkdirResolved i (view h).regs (view h).ram z) :
    (callerUid i z.ram).toNat =
      (Transport.procField ProcessView.link (traceWith e sig b j) i ProcessView.link.procUidOff).toNat := by
  have role : Inside FsRun.Records (fieldAddr i 700) 4 := by
    unfold Inside
    rw [field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩
  exact congrArg BitVec.toNat (((mkdirRecords res.frame).load (n := 32) role).trans
    ((arr.pathField (off := 700) (by decide) (by decide)).trans
      (ProcessRun.field_load _ i (off := 700) (by decide))))

theorem mkdirPublished (copy : CopySemantics) (arr : Arrived w e sig b j i ip 12 l h)
    (res : MkdirResolved i (view h).regs (view h).ram z)
    (out : Allocated i (view h).regs (view h).ram z (view c))
    (next : nextInode (traceWith e sig b j).cpu.external ≠ 0)
    (named : ProcessPath.Named (traceWith e sig b j).cpu.external path z 0x123fedc 0x629400) :
    ∃ u, AtPath c.cpu.external path u ∧ generation (traceWith e sig b j).cpu.external u = 0 ∧
      owner c.cpu.external u =
        (Transport.procField ProcessView.link (traceWith e sig b j) i ProcessView.link.procUidOff).toNat ∧
      mode c.cpu.external u = 0o40000 + (traceWith e sig b j).cpu.GPR[6].toNat % 512 := by
  obtain ⟨d,name,base,rfl,prev,dir,up,src⟩ := named
  obtain ⟨m,p,x,n,v,prep,_,pos,hi,free,source,clear,names,back,rel⟩ := out
  have before : Frame (Window 0x222ae0 0x206800) (traceWith e sig b j).cpu.external m := by
    refine (arr.scalar.tables.mono ?_).trans (scratchTable prep.scratch)
    intro q hq
    exact .inl (.inr ⟨hq.1,by unfold Window at hq; omega⟩)
  have after : Frame (Window 0x222ae0 0x206800) n c.cpu.external := by
    rw [← back.ram]
    exact rel.mem.mono fun _ hp => inodeInput hp
  have fr := names.frame hi
  have made := Regular.directoryMade pos hi free source clear fr
  obtain ⟨ancestors,same⟩ := mkdirAncestors before made after prev
  have counter : Inside FsRun.Metadata 0x4292e0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro q lo high
    simp only [BitVec.reduceToNat] at lo high
    exact .inr ⟨by omega,by omega⟩
  have toResolver : Frame FsRun.Metadata (traceWith e sig b j).cpu.external z.ram :=
    (arr.scalar.tables.mono fun _ hp => .inl hp).trans
      ((mkdirRecords res.frame).mono fun _ hp => FsRun.TableBytes.records (.inl hp))
  have live : nextInode z.ram ≠ 0 :=
    fun zero => next ((toResolver.load (n := 64) counter).symm.trans zero)
  let u : Inode := ⟨p,hi⟩
  have pass : Fields n c.cpu.external u.val := Fields.table after hi
  have copied : nameAt n u name := mkdirLabel copy hi source clear names src
  have parentEq : parent n u = d.val := (mkdirUp hi source clear fr).trans up.symm
  obtain ⟨id,perm,uid,count⟩ := clear.fields hi fr
  obtain ⟨q,_,_,_,_,_,rfl⟩ := source
  obtain ⟨idArg,modeArg,userArg⟩ := mkdirStoredArgs i z.ram q (view h).regs[2]
  have fresh : generation n u ≠ 0 := by
    rw [generation_read]
    exact fun zero => live ((id.trans idArg).symm.trans zero)
  have linked : ramReadU32 n (inode u + 28) = 1 :=
    UInt32.toBitVec_inj.mp ((nlink_read n u).trans count)
  have different : u ≠ 0 := fun eq => Nat.ne_of_gt pos (congrArg Fin.val eq)
  refine ⟨u,.child ancestors (by rw [← same]; exact dir) different
    (fun zero => fresh (pass.gen.trans zero))
    ((pass.dword 28 (by decide)).symm.trans linked) (pass.parentEq.symm.trans parentEq)
    (pass.name copied),?_,?_,?_⟩
  · rw [generation_read]
    exact (Fields.table before hi).id.trans free
  · have move : inoUid n u.val = inoUid c.cpu.external u.val := pass 20 32 (by decide)
    rw [owner_read,← move]
    exact (congrArg BitVec.toNat (uid.trans userArg)).trans (mkdirUid arr res)
  · rw [← pass.perm,mode_read]
    exact (congrArg BitVec.toNat (perm.trans modeArg)).trans
      ((mkdirModeNat _).trans (by rw [arr.scalar.buf]))

end Kernel.Proofs.Direct.ProcessFiles
