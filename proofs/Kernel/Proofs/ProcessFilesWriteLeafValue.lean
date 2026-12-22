import Kernel.Proofs.ProcessFilesReadValue
import Kernel.Proofs.DwordCompareWriteChange

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.DwordCompare.Write (accessBits appendFlag filePos position finalPos
  noAdvance Written count)
open SlotModel.SysSeek (ReadByte rowRead sizeRead)
open ProcessView.Files (File Inode Description flags offset size)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {x h d : PlatformState} {i : Fin 16} {fd : Nat}
  {o : Description} {u : Inode} {z : View} {v : Addr}

theorem fileChannels (same : FsRun.SameChannels x.cpu.external d.cpu.external)
    (held : File x i fd o u) : File d i fd o u := by
  obtain ⟨⟨f,eq,idx,refs⟩,kind,obj⟩ := held
  have low : ramReadU16 x.cpu.external (Transport.fdAddr ProcessView.link i f) =
      ramReadU16 d.cpu.external (Transport.fdAddr ProcessView.link i f) := by
    rw [FsRun.fd_low,FsRun.fd_low,same.fd]
  exact ⟨⟨f,eq,(congrArg UInt16.toNat low.symm).trans idx,
    fun zero => refs ((same.refs o).trans zero)⟩,(same.kind o) ▸ kind,
    (congrArg UInt32.toNat (same.obj o).symm).trans obj⟩

private theorem accessMask (v : BitVec 32) :
    (v.extractLsb' 0 8 &&& 3 = 0) ↔ (v &&& 3 = 0) := by
  constructor <;> intro h <;> bv_kernel

private theorem appendMask (v : BitVec 32) :
    (v.extractLsb' 8 8 &&& 4 = 0) ↔ (v &&& 0x400 = 0) := by
  constructor <;> intro h <;> bv_kernel

theorem accessAt (fr : Frame ReadByte m n) (allow : accessBits n o ≠ 0) :
    flags m o % 4 ≠ 0 := by
  have low := X86Proofs.Refine.extractLsb'_memLoad n (ofileAddr o.val + 12) (n := 32)
    0 8 (by decide) (by decide) (by decide)
  rw [show BitVec.ofNat 64 (0 / 8) = 0#64 from rfl,BitVec.add_zero] at low
  intro denied
  apply allow
  rw [accessBits,← low,accessMask]
  apply BitVec.eq_of_toNat_eq
  exact (modeAt fr o).trans denied

theorem appendAt (fr : Frame ReadByte m n) (o : Description) :
    appendFlag n o = 0 ↔ flags m o &&& 0x400 = 0 := by
  have byte := X86Proofs.Refine.extractLsb'_memLoad n (ofileAddr o.val + 12) (n := 32)
    8 8 (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc,show (12 : Addr) + BitVec.ofNat 64 (8 / 8) = 13 from rfl] at byte
  have read : memLoad n (ofileAddr o.val + 12) 32 = memLoad m (ofileAddr o.val + 12) 32 :=
    rowRead fr o 12 32 (by decide)
  have bound := ofileAddr_bounds o.isLt
  have field : (ofileAddr o.val + 12).toNat = (ofileAddr o.val).toNat + 12 :=
    addr_sum _ 12 (by omega)
  have zero (a : BitVec 32) : a = 0 ↔ a.toNat = 0 :=
    ⟨congrArg BitVec.toNat,fun h => BitVec.eq_of_toNat_eq h⟩
  rw [appendFlag,← byte,appendMask,read,zero,BitVec.toNat_and,PrepMap.load32 m (by omega)]
  <;> rfl

def base (m : Ram) (o : Description) (u : Inode) : Nat :=
  if flags m o &&& 0x400 ≠ 0 then size m u else offset m o

theorem baseAt (fr : Frame ReadByte x.cpu.external n) (held : File x i fd o u) :
    (filePos n o).toNat = base x.cpu.external o u := by
  have bound : (ofObj x.cpu.external o.val).toNat < 256 := (object_at held).symm ▸ u.isLt
  unfold filePos base
  by_cases app : appendFlag n o = 0
  · rw [ite_eq_left app,ite_eq_right (show ¬ (flags x.cpu.external o &&& 0x400 ≠ 0) from
      fun ne => ne ((appendAt fr o).mp app))]
    exact positionAt fr o
  rw [ite_eq_right app,ite_eq_left (mt (appendAt fr o).mpr app),sizeRead fr bound,size_at held]

theorem positionSum (h : View) (o : Description) (v : Addr)
    (ok : 0 ≤ v.toInt) (fit : (filePos h.ram o).toNat + v.toNat < 2^64) :
    (finalPos h o v).toNat = (filePos h.ram o).toNat + v.toNat := by
  by_cases empty : v = 0
  · subst v
    simp [finalPos,noAdvance]
  have sign : v.msb = false := by
    rw [BitVec.msb_eq_toInt]
    exact decide_eq_false (by omega)
  have advance : noAdvance v = false := by
    simp [noAdvance,sign]
    exact empty
  rw [finalPos,advance,ite_eq_right (by decide : ¬ false = true),
    BitVec.toNat_add,Nat.mod_eq_of_lt fit]

theorem offsetAt {w : World.InitialWorld}
    (fr : Frame ReadByte x.cpu.external h.cpu.external) (held : File x i fd o u)
    (fs : RamfsInv FsRun.poolWords x.cpu.external) (low : offset x.cpu.external o < 2^63)
    (wr : Written w (view h) i 0x123feb0 0x200cae o v z)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view d))
    (ok : 0 ≤ v.toInt) (lim : v.toNat ≤ 4096) :
    offset d.cpu.external o = base x.cpu.external o u + v.toNat := by
  have result : Frame ReadByte z.ram d.cpu.external := mt.direct.mem.mono fun _ hp => ReadByte.input hp
  have pos : position d.cpu.external o = position z.ram o := rowRead result o 16 64 (by decide)
  have start : (filePos (view h).ram o).toNat = base x.cpu.external o u := baseAt fr held
  have fit : (filePos (view h).ram o).toNat + v.toNat < 2^64 := by
    rw [start,base]
    split
    · rw [size_read]
      have := fs.size u.val u.isLt
      omega
    omega
  rw [← position_at,pos,wr.pos,positionSum _ _ _ ok fit,start]

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
