import Kernel.Proofs.WordCompareOpenTailSites
import Kernel.Proofs.WordCompareOpenTruncate

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv inRegions_head)
open Direct.FsRecovery.Inode (scanCost)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

def pushed (m : Ram) (dest : Addr) := memStore m 0x123fec8 dest

def retWrites : List Prelude.MemoryRegion := [⟨0x123fec8,8⟩]

theorem pushed_frame (m : Ram) (dest : Addr) : RamWriteFrame m (pushed m dest) retWrites :=
  (RamWriteFrame.refl _ _).memStore _ (inRegions_head (by decide))

theorem ret_high : ∀ w ∈ retWrites, 0x629300 ≤ w.start := by
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  decide

theorem pushed_ret (m : Ram) (dest : Addr) : memLoad (pushed m dest) 0x123fec8 64 = dest :=
  read_back _ _ _ (by decide) (by decide)

namespace Cut
variable {x y z : View} {i words : Nat}

structure Called (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x203270
  sp : y.regs[4] = 0x123fec8
  file : y.regs[15] = x.regs[0]
  arg : y.regs[7].setWidth 32 = BitVec.ofNat 32 i
  keep : KeepsRegs [4,7,15] x.regs y.regs
  ram : y.ram = pushed x.ram 0x203ea9

theorem call (pc : x.pc = 0x203e9e) (sp : x.regs[4] = 0x123fed0)
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    Cert 3 x (Called x i) := by
  apply Cert.atPc pc
  slot_step ip203e9e with [Direct.PrepCert.Form.move32X]
  slot_step ip203ea1 with []
  refine Cert.call ip203ea4 0x203270 0x203ea9 (by decide) rfl (by decide) rfl ?_ ?_
  · direct_normalize
    slot_guard [sp]
  direct_normalize
  apply Cert.done
  simp only [sp]
  refine ⟨rfl,by simp,by simp,?_,?_,rfl⟩
  · simpa using ino
  · intro k hk free
    simp at free
    simp (disch := omega)

structure Back (x : View) (words i : Nat) (y : View) : Prop where
  pc : y.pc = 0x203eac
  sp : y.regs[4] = 0x123fed0
  file : y.regs[0] = x.regs[0]
  bp : y.regs[5] = x.regs[5]
  proc : y.regs[14] = x.regs[14]
  flags : y.regs[3] = x.regs[3]
  effects : Truncate.Effects words i (pushed x.ram 0x203ea9) x.regs[5] y.ram

theorem back (h : Called x i y) (g : Truncate.Post y words i z) :
    Cert 1 z (Back x words i) := by
  have result := (g.regs 15 (by decide) (by decide)).trans h.file
  have bp := (g.regs 5 (by decide) (by decide)).trans (h.keep 5 (by decide) (by decide))
  have proc := (g.regs 14 (by decide) (by decide)).trans (h.keep 14 (by decide) (by decide))
  have flags := (g.regs 3 (by decide) (by decide)).trans (h.keep 3 (by decide) (by decide))
  have eff := g.effects
  rw [h.ram,h.keep 5 (by decide) (by decide)] at eff
  apply Cert.atPc g.pc
  slot_step ip203ea9 with []
  apply Cert.done
  exact ⟨rfl,by simpa using g.sp,by simpa using result,by simpa using bp,
    by simpa using proc,by simpa using flags,eff⟩

def cost (m : Ram) (i : Nat) :=
  3 + ((6 + (scanCost (pushed m 0x203ea9) i 2048 + 3)) + 1)

theorem run (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e9e) (sp : x.regs[4] = 0x123fed0)
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    Cert (cost x.ram i) x (Back x words i) := by
  unfold cost
  apply (call pc sp ino).bind
  intro y h
  have inv' : RamfsInv words y.ram := by
    rw [h.ram]
    exact inv.frame_high (pushed_frame _ _) ret_high
  have ret : memLoad y.ram 0x123fec8 64 = 0x203ea9 := by rw [h.ram,pushed_ret]
  have steps := Truncate.run hi hw inv' h.pc h.sp h.arg ret
  rw [h.ram] at steps
  exact steps.bind fun _ => back h

end Cut
end Kernel.Proofs.Direct.SlotModel.FsRun.Open
