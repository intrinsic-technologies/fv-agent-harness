import Kernel.Proofs.ProcessFilesMkdirRow
import Kernel.Proofs.ProcessFilesMkdirFields

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.FsRun.Paths (OtherRecords)
open SlotModel.FsRun.Paths
open SlotModel.FsRun.Paths.VisitMkdir.Signed (CreatedFrom)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {z x : View} {i : Nat} {a : Fin 16} {rs : ProcessRun.Regs}

theorem directoryMade (lo : 0 < i) (hi : i < 256) (free : inoId m i = 0)
    (source : CreatedFrom a rs z m) (clear : MkdirCleared m i x)
    (names : Frame (nameOutside i) (mkdirHeader x.ram i) n) : DirectoryMade m n i := by
  have writes := mkdirWrites hi names
  obtain ⟨empty,holes⟩ := clear.zeros hi writes
  refine ⟨lo,hi,free,?_,?_,empty,holes⟩
  · refine (clear.frame.mono ?_).trans (writes.mono ?_)
    · intro p hp
      refine ⟨FsRun.Records.input hp.1,?_,hp.2.1⟩
      have bound := hp.1.2
      unfold Window
      omega
    · intro p hp
      unfold OtherRecords Window at hp
      unfold mkdirUntouched Window
      omega
  · obtain ⟨d,_,_,_,_,_,rfl⟩ := source
    rw [(clear.fields hi names).2.1,(mkdirStoredArgs a z.ram d rs[2]).2.1]
    suffices ∀ bits : Addr, (mkdirMode bits).setWidth 32 &&& 0xf000 = 0x4000 from this _
    intro bits
    unfold mkdirMode
    bv_kernel

theorem mkdirScratch (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m n) :
    Frame ReadByte m n := by
  refine fr.mono fun p hp => ⟨ReadByte.input hp,?_⟩
  have low : FsRun.Records p := by
    rcases hp with table | offsets
    · exact table.records
    exact ⟨by omega,by omega⟩
  unfold FsRun.Records at low
  unfold pathScratch Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem mkdirPreserved : MkdirPreserved := by
  intro P stable create w e sig b j i n ip t c _ _ stop old
  obtain ⟨_,_,_,_,_,arr,_,_,_,_,_,_,_,res,v,rel,ret⟩ := stop
  have entry := stable arr.records old
  apply stable (rel.mem.mono fun _ hp => ReadByte.input hp)
  rcases ret with ⟨_,_,back⟩ | ⟨_,failed | made⟩
  · rw [back.ram]
    exact stable (mkdirScratch res.frame) entry
  · obtain ⟨_,_,prep,back,_⟩ := failed
    rw [back.ram]
    exact stable (mkdirScratch prep.scratch) entry
  obtain ⟨_,_,_,_,prep,_,pos,hi,free,source,clear,names,back⟩ := made
  rw [back.ram]
  exact create (directoryMade pos hi free source clear (names.frame hi))
    (stable (mkdirScratch prep.scratch) entry)

end Kernel.Proofs.Direct.ProcessFiles.Regular
