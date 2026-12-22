import Kernel.Proofs.FsRunReadLoop
import Kernel.Proofs.FsRunDirectory

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe

variable {w : InitialWorld} {x z : View} {i n : Nat} {s ret d : Addr}

theorem Source.descriptor (boot : BootState w x.ram)
    (pool : Direct.HighCopy.PoolBacked x.ram)
    (tables : FdTables x.ram) (balance : Balanced x.ram)
    (caller : Fin 16) (fd : Fin 32) (slot : slotNumber x.ram caller fd = n)
    (nz : n ≠ 0) (kind : ofKind x.ram (n-1) = 1)
    (obj : (ofObj x.ram (n-1)).toNat = i) : Source w x i := by
  obtain ⟨hi,ordinary,_⟩ := descriptor_file tables balance caller fd slot nz kind obj
  exact ⟨hi,ordinary,boot.fs,boot.key,pool,boot.pool⟩

theorem Post.exact_count (h : Post x i s ret d z)
    (fit : x.regs[6].toNat + x.regs[1].toNat ≤ (inoSize x.ram i).toNat) :
    z.regs[0] = x.regs[1] := by
  rw [h.ax, length, Nat.min_eq_right (by omega)]
  simp [bump]

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
