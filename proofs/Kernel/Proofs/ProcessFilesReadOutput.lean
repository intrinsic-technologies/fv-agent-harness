import Kernel.Proofs.ProcessFilesReadDelivery
import Kernel.Proofs.ProcessFilesReadValue

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysRead (actual inode offset Advanced fresh_stack)
open SlotModel.SysSeek (ReadByte)
open ProcessView.Files (File Description Inode byte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {x h d : PlatformState} {i : Fin 16} {o : Description} {u : Inode} {z : View}

theorem readBytesAt (a : ScalarInput x h) (fr : Frame ReadByte x.cpu.external h.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external h.cpu.external)
    (held : File x i x.cpu.GPR[7].toNat o u) (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (tree : UserState.Tree h.cpu.external i)
    (adv : Advanced i o 0x123fee0 0x200cae (bump (actual (view h) o)) (view h) z)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view d))
    (out : Delivered (view h) o i z.ram) :
    ProcessView.BytesAt d i x.cpu.GPR[6].toNat
      (List.ofFn fun j : Fin (actual (view h) o) =>
        byte x.cpu.external u (ProcessView.Files.offset x.cpu.external o + j.val)) := by
  have pages : Frame (SlotInit.pages i) h.cpu.external d.cpu.external := by
    refine Frame.trans (m' := z.ram) (adv.frame.mono ?_)
      (mt.direct.mem.mono fun q hp => Inputs.tables (UserState.pages_area i q hp))
    intro q hp
    have := UserState.pages_area i q hp
    have stable := fresh_stack.tables hp
    have addr := FsRecovery.reference_nat o.isLt
    have field : (Transport.openFileAddr KernelLinkMap.pinned o.val+16).toNat =
        (Transport.openFileAddr KernelLinkMap.pinned o.val).toNat + 16 := addr_sum _ 16 (by omega)
    unfold BootPT.area at this
    refine ⟨⟨stable,?_⟩,?_⟩
    · intro slot
      have := UserState.slot_high slot
      omega
    · unfold Window
      omega
  have present : Delivered (view h) o i d.cpu.external := out.frame (mt.mem.mono (by
    intro q hp
    have := UserState.slot_high hp
    exact .inr ⟨by omega,by omega⟩))
  intro j hj
  rw [List.length_ofFn] at hj
  obtain ⟨p,addr,hit⟩ := present j hj
  rw [a.buf] at addr
  refine ⟨true,p,(SlotModel.HighCert.address_pages tree pages).mpr addr,?_⟩
  have obj : inode (view h).ram o = u.val := object_at (file_frame a.tables held)
  have off : (offset (view h).ram o).toNat = ProcessView.Files.offset x.cpu.external o :=
    positionAt fr o
  have bound : ProcessView.Files.offset x.cpu.external o + j < (inoSize x.cpu.external u.val).toNat := by
    rw [readLengthAt a fr held,size_read] at hj
    omega
  have idx : (ProcessView.Files.offset x.cpu.external o + j) / 4096 < 2048 := by
    have := fs.size u.val u.isLt
    omega
  rw [obj,off] at hit
  simp only [List.getElem_ofFn]
  rw [← fileByteAt _ _ idx,← fileByteFrame fs u.isLt (rowMeta fr) pool bound]
  exact hit

end Kernel.Proofs.Direct.ProcessFiles
