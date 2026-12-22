import Kernel.Proofs.ProcessFilesFrame
import Kernel.Proofs.PrepMapSeekReturn

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open SlotModel.DwordCompare.Write (slotWord slotValue position sizeNow)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {x y : PlatformState} {i : Fin 16} {fd : Nat}
  {o : Description} {u : Inode}

theorem file_frame (fr : Frame FsRun.TableBytes x.cpu.external y.cpu.external)
    (held : File x i fd o u) : File y i fd o u := by
  obtain ⟨⟨f,eq,idx,refs⟩,kind,obj⟩ := held
  have slot := FsRun.TableBytes.file o
  have r := LoaderSpan.word32 fr (Transport.openFileAddr link o.val) (fun j h => slot.byte j (by omega))
  have k := LoaderSpan.word32 fr _ ((slot.sub 4 4 (by decide)).byte)
  have p := LoaderSpan.word32 fr _ ((slot.sub 8 4 (by decide)).byte)
  have addr := fr.load (n := 16) ((FsRun.TableBytes.fd i f).sub 0 2 (by decide))
  rw [BitVec.add_zero,(FsRecovery.descriptor_reads _ _ _).1,
    (FsRecovery.descriptor_reads _ _ _).1] at addr
  exact ⟨⟨f,eq,(congrArg BitVec.toNat addr).trans idx,
    fun zero => refs (r.symm.trans zero)⟩,k.symm ▸ kind,(congrArg UInt32.toNat p).trans obj⟩

theorem slot_at (held : File x i fd o u) :
    ∃ f : Fin 32, f.val = fd ∧ slotNumber x.cpu.external i f = o.val+1 := by
  obtain ⟨⟨f,eq,idx,_⟩,_⟩ := held
  exact ⟨f,eq,(FsRun.slot_read _ _ _).trans idx⟩

theorem kind_at (held : File x i fd o u) :
    ofKind x.cpu.external o.val = 1 ∨ ofKind x.cpu.external o.val = 2 := by
  obtain ⟨_,kind,_⟩ := held
  have bound := ofileAddr_bounds o.isLt
  unfold ofKind
  rw [PrepMap.load32 _ (by have addr : (ofileAddr o.val + 4).toNat = (ofileAddr o.val).toNat + 4 := addr_sum _ 4 (by omega); omega)]
  rcases List.mem_cons.mp kind with one | last
  · exact .inl (congrArg UInt32.toBitVec one)
  exact .inr (congrArg UInt32.toBitVec (List.mem_singleton.mp last))

theorem object_at (held : File x i fd o u) :
    (ofObj x.cpu.external o.val).toNat = u.val := by
  have bound := ofileAddr_bounds o.isLt
  unfold ofObj
  rw [PrepMap.load32 _ (by have addr : (ofileAddr o.val + 8).toNat = (ofileAddr o.val).toNat + 8 := addr_sum _ 8 (by omega); omega)]
  exact held.2.2

theorem size_at (held : File x i fd o u) :
    (sizeNow x.cpu.external o).toNat = size x.cpu.external u := by
  rw [sizeNow,object_at held,size_read]

theorem position_at (m : Ram) (o : Description) : (position m o).toNat = offset m o := by
  have bound := ofileAddr_bounds o.isLt
  unfold position
  rw [PrepMap.load64 _ (by have addr : (ofileAddr o.val + 16).toNat = (ofileAddr o.val).toNat + 16 := addr_sum _ 16 (by omega); omega)]
  rfl

theorem choice_at (held : File x i fd o u) (fr : Frame ReadByte x.cpu.external n)
    (tables : KernelObjects.FdPipe.FdTables x.cpu.external) (bal : FsRun.Balanced x.cpu.external)
    {arg : Addr} (eq : arg.toNat = fd) (delta whence : Addr) :
    SlotModel.SysSeek.choose n i arg delta whence =
      SlotModel.SysSeek.classify x.cpu.external o delta whence := by
  obtain ⟨f,v,slot⟩ := slot_at held
  have small : arg.toNat < 32 := by omega
  have same : (⟨arg.toNat,small⟩ : Fin 32) = f := Fin.ext (eq.trans v.symm)
  have num : (slotWord n i f).toNat = o.val + 1 := by
    have field := fr.load (n := 16)
      (((FsRun.TableBytes.fd i f).sub 0 2 (by decide)).mono fun _ hp => .inl hp)
    rw [BitVec.add_zero] at field
    exact (congrArg BitVec.toNat field).trans ((slotValue _ _ _).trans slot)
  rw [SlotModel.SysSeek.choose,dite_eq_left small,same,SlotModel.SysSeek.resolve,
    dite_eq_left (by omega)]
  have index : (⟨(slotWord n i f).toNat - 1, by omega⟩ : Fin 128) = o := Fin.ext (by simp [num])
  rw [index]
  exact SlotModel.SysSeek.classifyRead fr tables bal slot

end Kernel.Proofs.Direct.ProcessFiles
