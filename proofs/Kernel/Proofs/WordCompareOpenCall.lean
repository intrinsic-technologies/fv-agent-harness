import Kernel.Proofs.WordCompareOpenMode
import Kernel.Proofs.WordCompareOpenOfileTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low inRegions_head)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x y z : View} {i : Nat}

def stack (x : View) := memStore (spill x) 0x123fec8 (0x203e75#64)

def writes : List Prelude.MemoryRegion := [⟨0x123fec8,24⟩]

theorem frame (x : View) : RamWriteFrame x.ram (stack x) writes := by
  unfold stack spill writes
  refine ((RamWriteFrame.refl _ _).memStore _ ?_).memStore _ ?_ <;>
    exact inRegions_head (by decide)

theorem back (x : View) : memLoad (stack x) 0x123fec8 64 = 0x203e75 := by
  direct_readback [stack]

theorem descriptor (x : View) : memLoad (stack x) 0x123fed8 64 = x.regs[2] := by
  direct_readback [stack,spill]

structure Args (x y : View) : Prop where
  pc : y.pc = 0x202160
  sp : y.regs[4] = 0x123fec8
  obj : y.regs[6].setWidth 32 = x.regs[15].setWidth 32
  flags : y.regs[2].setWidth 32 = x.regs[3].setWidth 32 &&& 0x403
  keep : KeepsRegs [2,4,6] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fec8 (0x203e75#64)

theorem call (pc : x.pc = 0x203e65) (sp : x.regs[4] = 0x123fed0) :
    Cert 4 x (Args x) := by
  apply Cert.atPc pc
  slot_step ip203e65 with []
  slot_step ip203e67 with [Direct.PrepMemory.andImm32,Direct.UserMap.and_value,zext32_low]
  slot_step ip203e6d with [Direct.PrepCert.Form.move32X]
  refine Cert.call ip203e70 0x202160 0x203e75 (by decide) rfl (by decide) rfl ?_ ?_
  · direct_normalize
    slot_guard [sp]
  direct_normalize
  apply Cert.done
  simp only [sp]
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

structure Entry (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x202160
  sp : y.regs[4] = 0x123fec8
  tag : y.regs[7] = kind (bits x.ram i)
  obj : y.regs[6].setWidth 32 = BitVec.ofNat 32 i
  flags : y.regs[2].setWidth 32 = x.regs[3].setWidth 32 &&& 0x403
  scale : y.regs[12] = BitVec.ofNat 64 (8296*i)
  ino : y.regs[15].setWidth 32 = BitVec.ofNat 32 i
  keep : KeepsRegs [0,2,4,6,7,12,15] x.regs y.regs
  ram : y.ram = stack x

theorem prepare (hi : i < 256) (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i) :
    Cert 13 x (Entry x i) := by
  refine (load hi pc bp ino).bind (m := 8) ?_
  intro a h
  refine (select h.pc).bind (m := 4) ?_
  rintro b ⟨pc',tag,keep,ram⟩
  have sp' := (keep 4 (by decide) (by decide)).trans
    ((h.keep 4 (by decide) (by decide)).trans sp)
  apply (call pc' sp').weaken
  intro y g
  have arg : b.regs[15].setWidth 32 = BitVec.ofNat 32 i := by
    rw [keep 15 (by decide) (by decide),h.ino]
  refine ⟨g.pc,g.sp,?_,g.obj.trans arg,?_,?_,?_,?_,?_⟩
  · rw [g.keep 7 (by decide) (by decide),tag,h.mode]
  · rw [g.flags,keep 3 (by decide) (by decide),h.keep 3 (by decide) (by decide)]
  · rw [g.keep 12 (by decide) (by decide),keep 12 (by decide) (by decide),h.scale]
  · rw [g.keep 15 (by decide) (by decide),arg]
  · intro k hk free
    simp at free
    rw [g.keep k hk (by simp; omega),keep k hk (by simp; omega),
        h.keep k hk (by simp; omega)]
  · rw [g.ram,ram,h.ram]; rfl

theorem Entry.kind (h : Entry x i y) : y.regs[7] = 1 ∨ y.regs[7] = 2 := by
  rw [h.tag]
  unfold Mode.kind
  split <;> simp

theorem Entry.valid (h : Entry x i y) (hi : i < 256)
    (key : bits x.ram i ≠ 0x4000 → i ≠ 2)
    (work : bits x.ram i ≠ 0x4000 → i ≠ 3)
    {nk : Nat} {ksz : Addr}
    (boot : Kernel.Proofs.KernelObjects.Ramfs.SecretInv nk ksz x.ram) : Ofile.Valid y := by
  apply Ofile.valid hi h.kind h.obj
  · intro reg
    apply key
    intro dir
    simp [h.tag,Mode.kind,dir] at reg
  · intro reg
    apply work
    intro dir
    simp [h.tag,Mode.kind,dir] at reg
  · intro reg
    by_cases lo : i < 2
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [h.tag,Mode.kind,bits,boot.root_mode] at reg
        exact absurd reg (by decide)
      · rw [h.tag,Mode.kind,bits,boot.dir_mode] at reg
        exact absurd reg (by decide)
    exact Nat.le_of_not_lt lo

def Post (x : View) (i : Nat) (z : View) :=
  ∃ y, Entry x i y ∧ Ofile.Post y i (firstUnused (stack x) 0 128) z

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode
