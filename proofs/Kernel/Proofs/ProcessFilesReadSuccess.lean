import Kernel.Proofs.ProcessFilesReadOutput
import Kernel.Proofs.ProcessFilesSelectedRead

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysRead (actual fresh_stack SelectedRead)
open SlotModel.SysSeek (ReadByte rowRead)
open ProcessView.Files (File Description Inode Read)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {x h d : PlatformState} {i : Fin 16} {o : Description} {u : Inode} {z : View}

theorem readSuccess (a : ScalarInput x h) (fr : Frame ReadByte x.cpu.external h.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external h.cpu.external)
    (held : File x i x.cpu.GPR[7].toNat o u) (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (regular : ofKind x.cpu.external o.val = 1 →
      ProcessView.Files.mode x.cpu.external u &&& 0o170000 = 0o100000)
    (tree : UserState.Tree h.cpu.external i)
    (res : SelectedRead i o 0x123fee0 0x200cae (view h) z)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view d))
    (ok : 0 ≤ d.cpu.GPR[0].toInt) :
    Read x d i x.cpu.GPR[7].toNat x.cpu.GPR[6].toNat x.cpu.GPR[2].toNat d.cpu.GPR[0].toNat := by
  have eq : d.cpu.GPR[0] = z.regs[0] := congrArg (·[0]) mt.regs
  rw [eq] at ok
  rcases res.2 with ⟨kind,post,deliver⟩ | ⟨_,dir⟩
  case inr =>
    rw [dir.back.result] at ok
    exact False.elim ((by decide : ¬ 0 ≤ SlotModel.SysRead.eisdir.toInt) ok)
  rcases readOutcome post with ⟨neg,_⟩ | ⟨mode,ax,adv⟩
  · omega
  have count := SlotModel.SysRead.actual_le (view h) o
  rw [eq,ax,bump,addr_nat (by omega)]
  have tables := (adv.fields fresh_stack).trans
    (mt.direct.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp))
  have len := readLengthAt a fr held
  refine ⟨o,u,held,file_frame (a.tables.trans tables) held,regular ?_,?_,len,
    readAdvanceAt (u := u) fr adv mt (by rw [len]; exact Nat.min_le_right _ _) fs,
    readBytesAt a fr pool held fs tree adv mt (deliver ok)⟩
  · exact (rowRead fr o 4 32 (by decide)).symm.trans kind
  intro bad
  exact mode (BitVec.eq_of_toNat_eq ((modeAt fr o).trans bad))

end Kernel.Proofs.Direct.ProcessFiles
