import Kernel.Proofs.ProcessFilesSelect
import Kernel.Proofs.FsSyscallOpenChanOut
import Kernel.Proofs.PrepMapRead

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr_bounds)
open SlotModel.FsRun.Open
open SlotModel.FsRun.SysOpen (frameOfWrites)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {p : Fin 16} {d : Fin 32} {rs : Direct.ProcessRun.Regs}
  {t u v : View} {i count k : Nat} {c : PlatformState}

private theorem initLast (f : OpenArgs.Args) (a : Addr) (low : a.toNat + 24 ≤ 2^30) (m : Ram) :
    let b := OpenArgs.initOpenFile f m a
    memLoad b (a+12) 32 = f.flags ∧ memLoad b (a+16) 64 = 0 := by
  have h12 : (a + 12).toNat = a.toNat + 12 := addr_sum a 12 (by omega)
  have h16 : (a + 16).toNat = a.toNat + 16 := addr_sum a 16 (by omega)
  dsimp only [OpenArgs.initOpenFile]
  constructor
  · rw [read_past _ _ _ _ _ (by unfold Separate; omega),read_back _ _ _ (by decide) (by decide)]
  · exact read_back _ _ _ (by decide) (by decide)

private theorem openFlags (w : Addr) :
    (w.setWidth 32 &&& 0x403).toNat = w.toNat &&& 0x403 := by
  have same : (w.setWidth 32 &&& 0x403).setWidth 64 = w &&& 0x403 := by bv_kernel
  have sameNat := congrArg BitVec.toNat same
  rw [BitVec.toNat_setWidth_of_le (by decide)] at sameNat
  rw [sameNat,BitVec.toNat_and]
  rfl

theorem publishedRow (o : Description) (hi : i < 256) (m : Ram)
    (fr : Frame (Window (0x211d60+24*o.val) 24)
      (OpenArgs.initOpenFile (Mode.arguments u i) m (Transport.openFileAddr link o.val)) n) :
    let a := Transport.openFileAddr link o.val
    ramReadU32 n a ≠ 0 ∧ ramReadU32 n (a+4) ∈ [1,2] ∧
    (ramReadU32 n (a+8)).toNat = i ∧ offset n o = 0 ∧ flags n o = u.regs[3].toNat &&& 0x403 := by
  let a := Transport.openFileAddr link o.val
  have low : a.toNat + 24 ≤ 2^30 := by
    unfold a
    rw [FsRun.file_nat o.isLt]
    omega
  have inside : Inside (Window (0x211d60+24*o.val) 24) a 24 := by
    unfold Inside a
    rw [FsRun.file_nat o.isLt]
    exact ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩
  obtain ⟨refs,kind,obj⟩ := OpenArgs.init_fields (Mode.arguments u i) m a
  obtain ⟨flg,pos⟩ := initLast (Mode.arguments u i) a low m
  have read (j : Nat) (hj : j+4 ≤ 24) :=
    (PrepMap.load32 n (a := a + BitVec.ofNat 64 j)
      (by rw [addr_sum _ _ (by omega)]; omega)).symm.trans
      (fr.load (n := 32) (inside.sub j 4 hj))
  have zero := read 0 (by decide)
  rw [BitVec.add_zero] at zero
  have r : ramReadU32 n a = 1 := UInt32.toBitVec_inj.mp (zero.trans refs)
  have tag := (read 4 (by decide)).trans kind
  have inode := congrArg BitVec.toNat ((read 8 (by decide)).trans obj)
  have last := congrArg BitVec.toNat ((read 12 (by decide)).trans flg)
  have h16 : (a + 16).toNat = a.toNat + 16 := addr_sum a 16 (by omega)
  have start : ramReadU64 n (a+16) = 0 :=
    (PrepMap.load64 n (by omega)).symm.trans ((fr.load (inside.sub 16 8 (by decide))).trans pos)
  refine ⟨fun eq => absurd (r.symm.trans eq) (by decide),?_,?_,congrArg BitVec.toNat start,
    last.trans (openFlags _)⟩
  · dsimp only [Mode.arguments,Mode.kind] at tag
    split at tag
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (UInt32.toBitVec_inj.mp tag))
    · exact List.mem_cons.mpr (.inl (UInt32.toBitVec_inj.mp tag))
  · change (ramReadU32 n (a+8)).toNat = (BitVec.ofNat 32 i).toNat at inode
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at inode
    exact inode

theorem published (hi : i < 256) (post : Mode.Success rs u count i p d k v)
    (endView : Matches v (view c)) :
    c.cpu.GPR[0] = BitVec.ofNat 64 d.val ∧ ∃ o : Description, o.val = k ∧
      File c p d.val o ⟨i,hi⟩ ∧ offset c.cpu.external o = 0 ∧
      flags c.cpu.external o = u.regs[3].toNat &&& 0x403 := by
  obtain ⟨t,af,hk,t2,rdy,cpl⟩ := post
  let o : Description := ⟨k,hk⟩
  let base := FsRecovery.Inode.saved (Mode.stack u) 0x123fec8 u.regs[5]
  let init := OpenArgs.initOpenFile (Mode.arguments u i) base (Transport.openFileAddr link k)
  let row := Window (0x211d60+24*k) 24
  have f1 : Frame row init t.ram := by
    rw [af.ram]
    change Frame row init (Ofile.addRef init i)
    refine frameOfWrites (Ofile.addRefFrame hi init) ?_
    intro q hq r hr
    obtain rfl := List.mem_singleton.mp hr
    have := inodeAddr_bounds hi
    unfold row Window at hq
    exact .inl (by dsimp only; omega)
  have f2 : Frame row t.ram t2.ram := by
    refine frameOfWrites rdy.frame ?_
    intro q hq r hr
    have := (Route.range hi r hr).1
    unfold row Window at hq
    exact .inl (by omega)
  have f3 : Frame row t2.ram v.ram := by
    rw [cpl.ram]
    refine frameOfWrites (Publish.frame _ _ _ _ _) ?_
    intro q hq r hr
    have := Publish.low p d r hr
    unfold row Window at hq
    exact .inr (by omega)
  have f4 : Frame row v.ram c.cpu.external := by
    refine endView.mem.mono ?_
    intro q hq
    unfold row Window at hq
    exact FsRun.Records.input ⟨by omega,by omega⟩
  obtain ⟨refs,kind,obj,pos,flg⟩ := publishedRow (u := u) o hi base
    (((f1.trans f2).trans f3).trans f4)
  have idx : slotNumber v.ram p d = k + 1 := by
    rw [cpl.ram]
    exact Publish.slotRead _ _ _ _ _
  have tables : Frame FsRun.TableBytes v.ram c.cpu.external :=
    endView.mem.mono fun _ h => FsRun.Records.input (FsRun.TableBytes.records h)
  have addr := tables.load (n := 16) ((FsRun.TableBytes.fd p d).sub 0 2 (by decide))
  rw [BitVec.add_zero,(FsRecovery.descriptor_reads _ _ _).1,
    (FsRecovery.descriptor_reads _ _ _).1] at addr
  rw [FsRun.slot_read] at idx
  refine ⟨?_,o,rfl,⟨⟨d,rfl,(congrArg BitVec.toNat addr).trans idx,refs⟩,kind,obj⟩,pos,flg⟩
  change (view c).regs[0] = _
  rw [endView.regs]
  exact cpl.ax

end Kernel.Proofs.Direct.ProcessFiles
