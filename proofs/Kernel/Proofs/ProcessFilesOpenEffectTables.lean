import Kernel.Proofs.ProcessFilesOpenEffectRecovery
import Kernel.Proofs.ProcessFilesOpenEffectResult
import Kernel.Proofs.ProcessFilesMkdirTables
import Kernel.Proofs.ProcessFileRegularLiveFrame
import Kernel.Proofs.ProcessRegularObjectInstall
import Kernel.Proofs.FsSyscallOpenChannels

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.DwordCompare.Write (position)
open SlotModel.FsRecovery.Close (ObjectArea same_file)
open SlotModel.FsRun.SysOpen (openModeW rowKept)
open SlotModel.FsRun.Open
open SlotModel.SysSeek (ReadByte)
open ProcessView.Files (Description Inode)
open OpenResult
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {m n : Ram} {i count k : Nat} {u v : View} {c : PlatformState}
  {p : Fin 16} {d : Fin 32} {rs : Direct.ProcessRun.Regs}

private theorem regularMode (bits : Addr) :
    (openModeW bits).setWidth 32 &&& 0xf000 = 0x8000 := by
  unfold openModeW
  bv_kernel

private theorem replaced (old : Tables m) (occ : Occupied m) (free : inoId m i = 0)
    (rest : Rest m n i) (files : Frame ObjectArea m n)
    (regular : inoId n i ≠ 0 → inoMode n i &&& 0xf000 = 0x8000) : Tables n := by
  constructor
  · intro a live
    by_cases eq : i = a.val
    · left
      rw [← eq]
      apply regular
      rcases live with rfl | active
      · rw [eq] at free
        exact (occ.root free).elim
      exact eq.symm ▸ active
    have f := rest a.val a.isLt eq
    rw [← f.id] at live
    have md : inoMode m a.val = inoMode n a.val := f 16 32 (by decide)
    have len : inoSize m a.val = inoSize n a.val := f 8 64 (by decide)
    unfold Node
    rw [← md,← len]
    exact old.nodes a live
  intro o busy a obj
  have bounds := ofileAddr_bounds o.isLt
  have row : Inside ObjectArea (ofileAddr o.val) 24 :=
    ⟨by omega,by omega,fun _ lo high => ⟨by omega,by omega⟩⟩
  have tag : ofKind n o.val = ofKind m o.val := files.load (n := 32) (row.sub 4 4 (by decide))
  have index : ofObj n o.val = ofObj m o.val := files.load (n := 32) (row.sub 8 4 (by decide))
  have pos : position n o = position m o := files.load (n := 64) (row.sub 16 8 (by decide))
  rw [same_file files] at busy
  rw [index] at obj
  have before := old.rows o busy a obj
  have mode (kind : ofKind m o.val = 1 ∨ ofKind m o.val = 2) :
      inoMode m a.val = inoMode n a.val := by
    have ne : i ≠ a.val := fun eq => occ.file o busy kind a obj (eq ▸ free)
    exact rest a.val a.isLt ne 16 32 (by decide)
  unfold Row
  rw [tag,pos]
  constructor
  · intro reg
    rw [← mode (.inl reg)]
    exact before.1 reg
  intro dir
  rw [← mode (.inr dir)]
  exact before.2 dir

private theorem installedLive (install : InstallSuccess) (hi : i < 256)
    (success : Mode.Success rs u count i p d k v) (old : Tables u.ram) :
    LiveTables v.ram := by
  obtain ⟨hk,h,applyInstall⟩ := install hi success
  constructor
  · intro a live
    rw [h.id] at live
    unfold Node
    rw [h.mode]
    rcases old.nodes a (.inr live) with file | ⟨dir,empty⟩
    · exact .inl file
    refine .inr ⟨dir,?_⟩
    rcases h.size a with eq | ⟨_,zero⟩
    · exact eq.trans empty
    exact zero
  intro o busy a obj live
  rw [h.id] at live
  by_cases eq : o = ⟨k,hk⟩
  · subst o
    have same : a = ⟨i,hi⟩ := Fin.ext (obj.symm.trans h.object)
    subst a
    exact (applyInstall (old.nodes ⟨i,hi⟩ (.inr live))).1
  have fr := h.other o eq
  have row : Inside (Window (0x211d60 + 24*o.val) 24) (ofileAddr o.val) 24 := by
    have addr : (ofileAddr o.val).toNat = 0x211d60 + 24*o.val := FsRun.file_nat o.isLt
    unfold Inside Window
    rw [addr]
    exact ⟨by omega,by omega,fun _ lo high => ⟨lo,high⟩⟩
  have tag : ofKind v.ram o.val = ofKind u.ram o.val := fr.load (n := 32) (row.sub 4 4 (by decide))
  have index : ofObj v.ram o.val = ofObj u.ram o.val := fr.load (n := 32) (row.sub 8 4 (by decide))
  have pos : position v.ram o = position u.ram o := fr.load (n := 64) (row.sub 16 8 (by decide))
  rw [rowKept fr o (fun _ lo high => ⟨lo,by omega⟩)] at busy
  rw [index] at obj
  unfold Row
  rw [tag,pos,h.mode]
  exact old.rows o busy a obj

variable [Kernel.Proofs.NetworkConfig]

theorem openLiveTables (live : AtUser Occupied) (install : InstallSuccess) :
    AtResult LiveTables AtReturn := by
  intro w e sig b j p n ip t c ent call stop initial
  have occ := live ent.start.boot ent.start.covered ent.src.user.cpu.ready.slot.user.cpl
  have old := initial.tables occ
  obtain ⟨_,_,_,_,arr,_,z,v,res,_,ret,vm⟩ := stop
  have start := arr.records.trans (resolveReads res)
  have last : Frame ReadByte v.ram c.cpu.external := vm.mem.mono fun _ hp => hp.input
  rcases ret with early | ⟨y,u,i,d,hs,_,hi,cause,out⟩
  · exact initial.frame (start.trans ((early.ram.mono fun _ hp => readScratch hp).trans last))
  have before := start.trans (splitReads hs)
  have base := old.frame before
  have refs := occ.reads before
  have fresh : Tables u.ram := by
    rcases cause with ⟨_,present⟩ | ⟨_,made⟩
    · rw [present.tail.ram]; exact base
    have init := allocated hs made
    exact replaced (i := i) base refs init.free init.other (creationObjects made)
      (fun _ => by rw [init.mode]; exact regularMode _)
  cases out with
  | full _ _ ex =>
    obtain ⟨a,af,back⟩ := ex
    rw [back.ram] at last
    exact (fresh.frame ((fullReads hi af).trans last)).live
  | ok _ success =>
    exact (installedLive install hi success fresh).frame last
  | undo _ made failure =>
    rcases cause with ⟨_,present⟩ | ⟨_,creation⟩
    · exact (made (by rw [present.tail.created]; decide)).elim
    have init := allocated hs creation
    have files : Frame ObjectArea y.ram c.cpu.external := by
      refine (creationObjects creation).trans ((rollbackObjects hi failure).trans (vm.mem.mono ?_))
      intro q hq
      unfold ObjectArea at hq
      exact FsRun.Records.input ⟨by omega,by omega⟩
    refine (replaced (i := i) base refs init.free (init.other.trans (released hi failure vm).1) files ?_).live
    intro busy
    rw [(rollbackLive hi failure vm busy).1,init.mode]
    exact regularMode _

end Kernel.Proofs.Direct.ProcessFiles.Regular
