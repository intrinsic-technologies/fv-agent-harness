import Kernel.Proofs.ProcessFilesReadFrame
import Kernel.Proofs.PrepMapSeekEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysRead (actual inode offset mode Advanced fresh_stack)
open SlotModel.SysSeek (ReadByte rowRead)
open ProcessView.Files (File Description Inode size flags)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x h d : PlatformState} {i : Fin 16} {j t num : Nat} {ip : Addr}
  {o : Description} {u : Inode} {m n : Ram} {z : View}

theorem Arrived.records (a : Arrived w e sig b j i ip num t h) :
    Frame ReadByte (traceWith e sig b j).cpu.external h.cpu.external := by
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,mt⟩ := a
  exact (src.frame.mono fun _ hp => ReadByte.input hp).trans
    ((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => SlotModel.SysSeek.onReads i hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem modeAt (fr : Frame ReadByte m n) (o : Description) :
    (mode n o).toNat = flags m o % 4 := by
  have bound := ofileAddr_bounds o.isLt
  have field : (ofileAddr o.val + 12).toNat = (ofileAddr o.val).toNat+12 :=
    addr_sum _ 12 (by omega)
  change (memLoad n (ofileAddr o.val + bump 12) 32 &&& 3#32).toNat = _
  rw [rowRead fr o 12 32 (by decide),PrepMap.load32 m (by change (ofileAddr o.val + 12).toNat + 4 ≤ _; omega),BitVec.toNat_and]
  change flags m o &&& (2^2 - 1) = flags m o % 2^2
  rw [Nat.and_two_pow_sub_one_eq_mod]

omit [Kernel.Proofs.NetworkConfig] in
theorem positionAt (fr : Frame ReadByte m n) (o : Description) :
    (offset n o).toNat = ProcessView.Files.offset m o :=
  (congrArg BitVec.toNat (rowRead fr o 16 64 (by decide))).trans (position_at m o)

omit [Kernel.Proofs.NetworkConfig] in
theorem rowMeta (fr : Frame ReadByte m n) : MetaAgree m n :=
  MetaAgree.of_agreeOn (FsRun.metadata_agreement (fr.mono fun _ hp => .inl (.inl hp)))
    (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])

omit [Kernel.Proofs.NetworkConfig] in
theorem readLengthAt (a : ScalarInput x h)
    (fr : Frame ReadByte x.cpu.external h.cpu.external)
    (held : File x i x.cpu.GPR[7].toNat o u) :
    actual (view h) o = min (min x.cpu.GPR[2].toNat 4096)
      (size x.cpu.external u - ProcessView.Files.offset x.cpu.external o) := by
  have len : h.cpu.GPR[1] = x.cpu.GPR[2] := a.len
  have pos : ProcessView.Files.offset h.cpu.external o = ProcessView.Files.offset x.cpu.external o :=
    (position_at _ _).symm.trans (positionAt fr o)
  rw [actual_length (file_frame a.tables held),len,pos,size_read,size_read,(rowMeta fr).size u.isLt]

omit [Kernel.Proofs.NetworkConfig] in
theorem readAdvanceAt (fr : Frame ReadByte x.cpu.external h.cpu.external)
    (adv : Advanced i o 0x123fee0 0x200cae (bump (actual (view h) o)) (view h) z)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view d))
    (len : actual (view h) o ≤ size x.cpu.external u - ProcessView.Files.offset x.cpu.external o)
    (fs : RamfsInv FsRun.poolWords x.cpu.external) :
    ProcessView.Files.offset d.cpu.external o =
      ProcessView.Files.offset x.cpu.external o + actual (view h) o := by
  have result : Frame ReadByte z.ram d.cpu.external := mt.direct.mem.mono fun _ hp => ReadByte.input hp
  have pos : offset d.cpu.external o = offset z.ram o := rowRead result o 16 64 (by decide)
  have old : (offset (view h).ram o).toNat = ProcessView.Files.offset x.cpu.external o := positionAt fr o
  have hi := fs.size u.val u.isLt
  rw [size_read] at len
  have limit := (offset (view h).ram o).isLt
  have after : (offset d.cpu.external o).toNat = ProcessView.Files.offset d.cpu.external o :=
    position_at _ _
  rw [← after,pos,adv.off,bump,addr_sum _ _ (by omega),old]

end Kernel.Proofs.Direct.ProcessFiles
