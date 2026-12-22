import Kernel.Proofs.PrepMemoryJoin
import Kernel.Proofs.PrepMapRead
import Kernel.Proofs.PrepParamsResult

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {x y : View}
variable {m r t original : Ram}

theorem low_dword (m : Ram) (a : Addr) (ha : a.toNat + 8 ≤ 2^30) :
    memLoad m a 32 = (memLoad m a 64).setWidth 32 := by
  have ofNat (x : UInt32) : BitVec.ofNat 32 x.toNat = x.toBitVec := by simp
  rw [PrepMap.load32 m (by omega),PrepMap.load64 m ha,ramReadU64,ofNat,ofNat]
  generalize (ramReadU32 m a).toBitVec = lo
  generalize (ramReadU32 m (a+4)).toBitVec = hi
  bv_kernel

def topFrame (p : Addr) := Window 0x123ffa0 0x60 p

theorem top_load {a : Addr} (hf : Frame topFrame m r)
    (lo : 0x123ffa0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    memLoad r a 64 = memLoad m a 64 := by
  apply hf.load
  refine ⟨by omega,by omega,?_⟩
  intro p hp hl
  change p.toNat < a.toNat + 8 at hl
  unfold topFrame Window
  omega

structure FinalStack (w : InitialWorld) (r : Ram) : Prop where
  key : memLoad r 0x123ffa0 64 = bump (w.payload 3).size
  count : memLoad r 0x123ffb0 64 = bump 4
  ret : memLoad r 0x123fff8 64 = 0x20034b

theorem FinalStack.frame (h : FinalStack w m) (hf : Frame topFrame m r) : FinalStack w r :=
  ⟨(top_load hf (by decide) (by decide)).trans h.key,
   (top_load hf (by decide) (by decide)).trans h.count,
   (top_load hf (by decide) (by decide)).trans h.ret⟩

theorem FinalStack.meta (h : FinalStack w m) (hf : Frame (fun p => ¬ metaArea p) m r) :
    FinalStack w r := by
  apply h.frame
  apply hf.mono
  intro p hp
  unfold topFrame Window at hp
  unfold metaArea
  omega

theorem FinalStack.written (h : FinalStack w m) :
    FinalStack w (header (wireRecords w m)) :=
  h.meta (((descriptor_region w).outside m).trans (header_region.outside _))

structure RecordInput (w : InitialWorld) (x : View) : Prop where
  pc : x.pc = 0x20ad28
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  service : x.regs[3] = bump (0x900000+w.elfService.size)
  tools : x.regs[13] = bump (0xb00000+w.elfTools.size)
  controller : x.regs[15] = bump (0xd00000+w.elfController.size)
  stack : FinalStack w x.ram
  bank : Backed x.ram ⟨0x100000,0x3ff00000⟩

structure RecordOutput (w : InitialWorld) (x y : View) : Prop where
  pc : y.pc = 0x20ae31
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  ram : y.ram = header (wireRecords w x.ram)

variable [Kernel.Proofs.NetworkConfig]

structure Output (w : InitialWorld) (l : Loader) (e : PlatformEnv) (original : Ram) (x : View) :
    Prop where
  pc : x.pc = 0x20ae31
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  key : memLoad x.ram 0x123ffa0 64 = bump (bootSecretKeyLen w)
  ret : memLoad x.ram 0x123fff8 64 = 0x20034b
  placed : Placed w l e original x.ram

theorem RecordOutput.finish (hx : RecordInput w x) (hy : RecordOutput w x y)
    (hw : valid w) (h : l.Valid w e m)
    (start : Frame c6iMetalLayout.ramfsPool.contains original m) (params : PrepParams.Result e r)
    (copy : PrepCopy.Copied r x.ram 0x801000 0x123fef8 40)
    (apart : Frame (fun p => away p ∧ ¬ Window 0x801000 40 p) (relocateAll l w m) x.ram) :
    Output w l e original y := by
  refine ⟨hy.pc,hy.sp,hy.bp,?_,?_,?_⟩
  · rw [hy.ram,(key_length hw).1]
    exact hx.stack.written.key
  · rw [hy.ram]
    exact hx.stack.written.ret
  · rw [hy.ram]
    exact Placed.of_records hw h start params.seed params.epoch copy apart

theorem Output.survives (result : Output w l e original x) (h : l.Valid w e m)
    (ip : y.pc = x.pc) (regs : y.regs = x.regs)
    (mem : Frame (fun p => ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)) x.ram y.ram) :
    Output w l e original y := by
  have hf : Frame topFrame x.ram y.ram := by
    apply mem.mono
    intro p hp
    unfold topFrame Window at hp
    omega
  refine ⟨ip.trans result.pc,by rw [regs,result.sp],by rw [regs,result.bp],
    (top_load hf (by decide) (by decide)).trans result.key,
    (top_load hf (by decide) (by decide)).trans result.ret,result.placed.frame ?_⟩
  apply mem.mono
  intro p hp
  have := hp.zone h
  unfold away at this
  omega

end Kernel.Proofs.Direct.PrepMemory
