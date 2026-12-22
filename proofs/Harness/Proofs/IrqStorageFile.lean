import Harness.Proofs.IrqStoragePhysical

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Channel Ramfs IrqMemory
open Sched (M)
open _root_.JobChannel.Harness (chunkMax)
open _root_.JobChannel.Harness.Workspace (fragment applyEdit)

variable {v : Irq.View} {r : KernelRun} {k l n : Nat} {ret root pa buf asked ans : Word}
  {slot : Fin 16} {d : Harness.Pipe} {idx : Fin 128} {fd : Fin 32} {i : Ramfs.Slot}

theorem IrqMemory.Agree.position {m m' : Ram} (a : Agree m' m) (idx : Fin 128) :
    filePosition m' idx = filePosition m idx := by
  have := ofileAddr_bounds idx
  exact a.load _ _ (by rw [position_val]; omega)

theorem IrqMemory.Agree.offset {m m' : Ram} (a : Agree m' m) (idx : Fin 128) (i : Ramfs.Slot) :
    writePosition m' idx i = writePosition m idx i := by
  have := ofileAddr_bounds idx
  have flag : appendByte m' idx = appendByte m idx :=
    a.load _ _ (by have loc : (ofileAddr idx+13).toNat = (ofileAddr idx).toNat + 13 :=
                       Pipes.small_add (a := ofileAddr idx) (i := 13) (by omega)
                   omega)
  have size : sizeWord m' i = sizeWord m i :=
    BitVec.eq_of_toNat_eq (a.disk.filesystem.size i)
  unfold writePosition
  rw [flag,a.position,size]

structure IrqFileReturn (r : KernelRun) (k l : Nat) (root ret ans : Word) : Prop where
  dest : IrqReached r l root ret
  rsp : irqReg r l 4 = irqReg r k 4+8
  rax : irqReg r l 0 = ans
  saved : ∀ j, callee j → j ≠ 4 → irqReg r l j = irqReg r k j
  preserved : ∀ x : Word, x.toNat < 0x211d60 → (M r l)[x]? = (M r k)[x]?

end JobChannel.HTTPS.Agent.Low
