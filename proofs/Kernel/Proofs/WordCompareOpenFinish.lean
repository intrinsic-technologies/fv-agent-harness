import Kernel.Proofs.WordCompareOpenFailed
import Kernel.Proofs.SysTransitionPost
import Kernel.Proofs.WordCompareOpenReturn

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

local notation "lm" => KernelLinkMap.pinned
variable {x y z : View} {rs : Regs} {words i : Nat} {p : Fin 16} {d : Fin 32} {v : Addr}

structure Result (rs : Regs) (v : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  ax : z.regs[0] = v
  bx : z.regs[3] = rs[3]
  bp : z.regs[5] = rs[5]
  r12 : z.regs[12] = rs[12]
  r13 : z.regs[13] = rs[13]
  r14 : z.regs[14] = rs[14]
  r15 : z.regs[15] = rs[15]

theorem Returned.result (h : Returned rs x z) (ax : x.regs[0] = v) : Result rs v z :=
  ⟨h.pc,h.sp,h.ax.trans ax,h.bx,h.bp,h.r12,h.r13,h.r14,h.r15⟩

namespace Mode

inductive Outcome (rs : Regs) (x : View) (words i : Nat) (p : Fin 16) (d : Fin 32)
    (z : View) : Prop where
  | ok {k : Nat} (selected : choice x = some k) (post : Success rs x words i p d k z)
  | full (no : choice x = none) (old : x.regs[13].setWidth 32 = 0) (post : Exhausted rs x i z)
  | undo (no : choice x = none) (made : x.regs[13].setWidth 32 ≠ 0) (post : Failed rs x words i z)

def total (x : View) (i : Nat) : Nat :=
  match choice x with
  | some k => successCost x i k
  | none => if x.regs[13].setWidth 32 = 0 then cost x + 10 else failureCost x i

def value (x : View) (d : Fin 32) : Addr :=
  match choice x with
  | some _ => bump d.val
  | none => -24

theorem Outcome.result (h : Outcome rs x words i p d z) : Result rs (value x d) z := by
  unfold value
  cases h with
  | ok selected post =>
    rw [selected]
    obtain ⟨_,_,_,_,_,g⟩ := post
    exact ⟨g.pc,g.sp,g.ax,g.bx,g.bp,g.r12,g.r13,g.r14,g.r15⟩
  | full no _ post =>
    rw [no]
    obtain ⟨_,g,ret⟩ := post
    exact ret.result g.ax
  | undo no _ post =>
    rw [no]
    obtain ⟨_,_,g,b,ret⟩ := post
    exact ret.result (b.error.trans g.ax)

theorem Outcome.nonblocking (h : Outcome rs x words i p d z) :
    z.regs[0] ≠ KernelObjects.Dispatch.kBlock := by
  rw [h.result.ax,value]
  cases choice x with
  | none =>
    change (-24 : Addr) ≠ KernelObjects.Dispatch.kBlock
    decide
  | some k =>
    change bump d.val ≠ KernelObjects.Dispatch.kBlock
    intro eq
    have number : (bump d.val).toNat = d.val := addr_nat (by omega)
    rw [eq] at number
    change 0x4000000000000000 = d.val at number
    omega

end Mode
end Kernel.Proofs.Direct.SlotModel.FsRun.Open
