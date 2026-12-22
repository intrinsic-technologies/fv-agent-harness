import Kernel.Proofs.UserMapRunPageZero
import Kernel.Proofs.UserMapRunInc
import Kernel.Proofs.UserMapRunReset

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def insertPage (s : Fin 16) (va : Addr) (m : Ram) :=
  memStore m (pte s va) (frameBase s va ||| 0x67)

def installedPage (s : Fin 16) (va : Addr) (m : Ram) :=
  let n := insertPage s va m
  memStore n (countAddr s) (memLoad n (countAddr s) 64 + 1)

structure InstalledPage (s : Fin 16) (va sp : Addr) (x y z : View) : Prop where
  pc : z.pc = 0x205494
  rsp : z.regs[4] = bottom sp + 16
  regs : KeepsRegs mapClobbers x.regs z.regs
  mem : z.ram = installedPage s va y.ram

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem install_page (h : MapCaller s va sp ret x) (a : PageZero s va sp x y) :
    Cert 3 y (InstalledPage s va sp x y) := by
  apply Cert.atPc a.pc
  reg_step ip205485 with [a.phys]
  read_step ip205489 with [a.dest]
  · exact h.small.pte_write s
  reg_step ip20548d with [incMem64,a.proc]
  · exact count_workspace s
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp [mapClobbers] at free
    simp (disch := omega) [eq]

end Kernel.Proofs.Direct.UserMap
