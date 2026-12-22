import Kernel.Proofs.ProcessFilesReadFacts

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode Description byte)
open SlotModel.FsRun.Read (fileByte)
open SlotModel.SysRead
open Direct.PrepCopy.Pipe (buf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {m n : Ram} {i pos : Nat} {u : Inode} {o : Description}
  {x y z r : View} {s ret : Addr}

theorem fileAddress (b : BitVec 32) (h : b ≠ 0) (pos : Nat) :
    FsRun.blockPa b + bump (pos % 4096) =
      c6iMetalLayout.ramfsPool.base + BitVec.ofNat 64 ((b.toNat - 1) * 4096 + pos % 4096) := by
  have positive : 0 < b.toNat := Nat.pos_of_ne_zero (fun zero => h (BitVec.eq_of_toNat_eq zero))
  have pa := FsRun.blockPa_nat b positive
  have base : c6iMetalLayout.ramfsPool.base.toNat = 0x100000000 := rfl
  have := b.isLt
  apply BitVec.eq_of_toNat_eq
  rw [bump,addr_sum _ _ (by omega),addr_sum _ _ (by omega)]
  omega

theorem fileByteAt (m : Ram) (u : Inode) (bound : pos / 4096 < 2048) :
    fileByte m u.val pos = byte m u pos := by
  simp only [fileByte,byte,block_read m u bound]
  by_cases zero : inoBlk m u.val (pos / 4096) = 0
  · simp [zero]
  have posBlock : (inoBlk m u.val (pos / 4096)).toNat ≠ 0 :=
    fun h => zero (BitVec.eq_of_toNat_eq h)
  rw [ite_eq_right zero,ite_eq_right posBlock,fileAddress _ zero]
  rfl

theorem fileByteFrame (fs : RamfsInv FsRun.poolWords m) (hi : i < 256)
    (eq : MetaAgree m n) (pool : Frame c6iMetalLayout.ramfsPool.contains m n)
    (bound : pos < (inoSize m i).toNat) : fileByte n i pos = fileByte m i pos := by
  have := fs.size i hi
  have idx : pos / 4096 < 2048 := by omega
  simp only [fileByte,← eq.blk i _ hi idx]
  split
  · rfl
  rename_i nz
  rw [fileAddress _ nz]
  exact congrArg (fun a : Option UInt8 => a.getD 0)
    (pool _ (poolAddress (pos := pos) (fs.blk _ _ hi idx)))

theorem readWithin (x : View) (o : Description) (h : i < actual x o) :
    (offset x.ram o).toNat + i < (inoSize x.ram (inode x.ram o)).toNat := by
  have off : (request x o).regs[6] = offset x.ram o := by simp [request]
  have mem : (request x o).ram = x.ram := rfl
  unfold actual SlotModel.FsRun.Read.length at h
  rw [off,mem] at h
  omega

def BufferData (x : View) (o : Description) (m : Ram) : Prop :=
  ∀ j, j < actual x o → peek m (buf + bump j) =
    some (fileByte x.ram (inode x.ram o) ((offset x.ram o).toNat + j))

theorem fetchedData (st : Stack s) (src : SlotModel.FsRun.Read.Source w x (inode x.ram o))
    (g : FileReady s ret o x y) (call : FileCall s o y z) (got : FetchedFile s o x z r) :
    BufferData x o r.ram := by
  have same := same_request st g call src.bound
  have off : z.regs[6] = offset x.ram o :=
    same.off.trans (by simp [request])
  have pool : Frame c6iMetalLayout.ramfsPool.contains x.ram z.ram := by
    have := st.hi
    refine (g.frame.mono ?_).trans ((call.frame st).mono ?_)
    all_goals
      intro q hp
      have lo : 0x100000000 ≤ q.toNat := hp.1
      unfold Window
      omega
  intro j hj
  have data := got.read.copied j (by rw [got.length]; exact hj)
  rw [off,fileByteFrame src.fs src.bound (record_agree (after_call st g call)) pool
    (readWithin x o hj)] at data
  exact data

end Kernel.Proofs.Direct.ProcessFiles
