import Kernel.Proofs.DwordCompareWriteFileReturn

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i p : Fin 16} {s ret v : Addr} {x y : View}
  {k : Fin 128} {n : Nat} {Q R : View → Prop}

theorem Run.direct (proof : Cert n x Q) : Run w x Q :=
  ⟨n,fun _ => .ofDirect proof⟩

structure Regular (x : View) (i : Fin 16) (k : Fin 128) : Prop where
  slot : ∃ d : Fin 32, x.regs[6] = bump d.val ∧ slotNumber x.ram i d = k.val+1
  tag : ofKind x.ram k.val = 1
  allow : accessBits x.ram k ≠ 0
  bound : (ofObj x.ram k.val).toNat < 256
  key : (ofObj x.ram k.val).toNat ≠ 2
  dir : (ofObj x.ram k.val).toNat ≠ 3
  copied : result x i = 0

inductive LowReturn (x : View) (i : Fin 16) (s ret : Addr) (y : View) : Prop
  | stop (v : Addr) (val : v = ebadf ∨ v = epipe ∨ v = 0 ∨ v = block)
      (q : Quick x (s+80) ret v y)
  | fail (bad : result x i ≠ 0) (q : Faulted x s ret y)
  | pipe (p : Fin 16) (live : PipePath i (s+80) ret x p)
      (some : readers x.ram p ≠ 0) (pos : 0 < count x.regs[1]) (room : fits x p)
      (ok : result x i = 0) (q : PipeDone x i p s ret y)

theorem LowReturn.abi (q : LowReturn x i s ret y) :
    ∃ v, ABI x (s+80) ret v y := by
  cases q with
  | stop v _ q => exact ⟨v,q.toReturned.abi⟩
  | fail _ q => exact ⟨_,q.out⟩
  | pipe _ _ _ _ _ _ q => exact ⟨_,q.out⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
