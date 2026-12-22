import Kernel.Proofs.ProcRecoveryTableFlow

namespace Kernel.Proofs.Direct.ProcRecovery.Table
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Post (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x206040
  sp : y.regs[4] = s+32
  ax : y.regs[0] = memLoad y.ram 0x629598 64
  count : y.regs[14] = (Count.value y.ram).setWidth 64
  regs : KeepsRegs clobbered x.regs y.regs
  frame : Frame (outside s) x.ram y.ram

variable {s src a : Addr} {x y z t : View} {b : ByteArray}
variable {w : InitialWorld} {r : RoleLoader.Role}

theorem header_area (h : Stack s x) : Inside (outside s) elfEhdrAddr 64 := by
  have := h.low
  have base : elfEhdrAddr.toNat = 0x629580 := rfl
  refine ⟨by omega,by omega,?_⟩
  intro p l u
  unfold outside Window
  omega

theorem Post.header (h : Stack s x) (p : Post s x y) (head : HeaderBytes x.ram b) :
    HeaderBytes y.ram b :=
  FileBytes.copy head fun i hi => p.frame _ ((header_area h).byte i hi)

theorem table_after {m m' : Ram} (h : Stack s x) (fr : Frame (keep s) m m')
    (low : elfPhCount b ≤ 16) (bytes : TableBytes m b) : TableBytes m' b := by
  have := h.low
  have base : elfPhdrsAddr.toNat = 0x6295c0 := rfl
  have area : Inside (keep s) elfPhdrsAddr (56 * elfPhCount b) :=
    ⟨by omega,by omega,fun _ l u bad => by unfold Window at bad; omega⟩
  exact FileBytes.copy bytes fun i hi => fr _ (area.byte i hi)

theorem finishRead (h : Stack s x) (q : Prepared s src x y)
    (copy : Source.Copied s a (length x.ram) y z) (last : Fetch s 0x206040 0x629598 z t) :
    Post s x t := by
  have first := q.frame.mono (keep_outside h)
  have mid := copy.frame.mono (copy_outside h q.caller.limit)
  have final := last.frame.mono (keep_outside h)
  have full := (first.trans mid).trans final
  have entryAt : memLoad t.ram 0x629598 64 = memLoad z.ram 0x629598 64 :=
    final.load ((header_area h).sub 24 8 (by decide))
  have countAt : Count.value t.ram = Count.value x.ram :=
    full.load (n := 16) ((header_area h).sub 56 2 (by decide))
  refine ⟨last.pc,last.sp,last.result.trans entryAt.symm,?_,?_,full⟩
  · rw [countAt]
    exact (last.regs 14 (by decide) (by decide)).trans
      ((copy.regs 14 (by decide) (by decide)).trans q.count)
  · refine q.regs.trans ((copy.regs.mono ?_).trans (last.regs.mono ?_)) <;>
      intro j hj <;> simp at hj <;> simp [clobbered] <;> grind

def steps (m : Ram) := 17 + (Source.cost (length m) + 9)

end Kernel.Proofs.Direct.ProcRecovery.Table
