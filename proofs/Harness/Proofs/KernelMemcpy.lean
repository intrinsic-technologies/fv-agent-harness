import Harness.Proofs.MemcpyStart

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {pa va : Word} {mem : Ram}
open Pipes
variable {l u : Nat} {P Q : Word → Prop} {w z : Word}
open Loop Transfer
variable {src dst : Nat → Word} {len : Nat} {y : Word}
variable {sp ret : Word}

def copyClobbers : List (BitVec 5) := [0,1,4,7]

theorem memcpy (o : Ordinary r) (h : Reached r k root 0x206e60)
    (map : Mapped r k root) (room : Cell (r.state k).cpu.external (sp-8))
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (batch : Batch (r.state k).cpu.external src dst len)
    (di : reg (stage r k) 7 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (dx : reg (stage r k) 2 = num len) (pos : 0 < len) (cap : len ≤ 4096) :
    let l := k+7+5*len+2
    Reached r l root ret ∧ reg (stage r l) 4 = sp+8 ∧
      (∀ j, j ∉ copyClobbers → reg (stage r l) j = reg (stage r k) j) ∧
      Moved r k l src dst len (StackPart sp) := by
  have save : Pushed r k root 0x206e61 (sp-8) (reg (stage r k) 5) :=
    push o h (by rw [ptr]) room 0x55 (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have nz : reg (stage r (k+1)) 2 ≠ 0 := by
    rw [save.regs 2 (by decide),dx]
    intro eq
    have size := num_small (i := len) (by omega)
    rw [eq] at size
    change 0 = len at size
    omega
  obtain ⟨start,_,dest,cx⟩ := memcpyStart o save.dest nz
  have front : Flow r k (k+7) (StackPart sp) :=
    (Flow.push save (Nat.le_of_eq (stackBelow room))).trans (.plain start.still)
  have ba := batch.grow front
  obtain ⟨prog,mv⟩ := byteLoop o start.dest (map.keep (start.still.high.trans save.high)) ba
    (dest.trans ((save.regs 7 (by decide)).trans di))
    ((start.kept 6 (by decide)).trans ((save.regs 6 (by decide)).trans si)) cx
    ((start.kept 2 (by decide)).trans ((save.regs 2 (by decide)).trans dx)) pos cap (Nat.le_refl len)
  have done : Reached r (k+7+5*len) root 0x206e80 := by
    simpa only [loopPc,Nat.lt_irrefl,↓reduceIte] using prog.dest
  have rbp : Contains (r.state (k+7+5*len)).cpu.external (sp-8) (reg (stage r k) 5) :=
    (Contains.move ⟨save.keep room,save.top⟩ start.still.frame).above
      (Nat.le_refl _) (mv.only ba room.lo)
  have restore : Popped r (k+7+5*len) root 0x206e81 (sp-8) 5 (reg (stage r k) 5) :=
    pop o done ((prog.regs 4 (by decide) (by decide)).trans
      ((start.kept 4 (by decide)).trans save.ptr)) rbp
      0x5d (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have size := top.hi
  have moved := (mv.weaken (Q := StackPart sp) (fun _ => False.elim)).before batch front (by omega)
  have after := (top.above (Nat.le_refl _) (moved.above batch top.lo)).move restore.below
  have back := leave o restore.dest (restore.ptr.trans (BitVec.sub_add_cancel _ _)) after low (by constructor; decide; decide; kernel_rfl)
  refine ⟨back.dest,back.val,?_,moved.after batch (.plain (restore.still.trans back.still)) (by omega)⟩
  intro j outside
  simp only [copyClobbers,List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
  obtain ⟨n0,n1,n4,n7⟩ := outside
  rw [back.other j n4]
  by_cases eq : j = 5
  · subst j
    exact restore.val
  · rw [restore.regs j eq n4,prog.regs j n1 n7,
        start.kept j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨n0,n1,eq⟩),
        save.regs j n4]

end Direct
end JobChannel.HTTPS.Agent.Low
