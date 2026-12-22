import Harness.Proofs.ProbePath
import Harness.Proofs.CopyLocals
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
open Pipes
variable {r : KernelRun} {k l n i : Nat} {root buf sp ret va e : Word}
variable {who : Fin 16} {mem mem' : Ram} {live : Present}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
open _root_.JobChannel.Harness (chunkMax)
variable {write : Bool}

def checkCost (buf : Word) (n : Nat) := 44 + 9 * visits buf n

theorem probeDispatch {cost : Nat} {answer : Word} (o : Ordinary r)
    (a : AtCall r k root 0x205890 ret sp (Roles.procAddr who) buf (num n) (if write then 1 else 0))
    (space : Cell (r.state k).cpu.external (sp-8)) (pos : 0 < n) (cap : n ≤ chunkMax)
    (nw : buf.toNat+n < 2^64)
    (check : Flow r k (k+13) (StackPart sp) →
      Reached r (k+13) root 0x207d00 → reg (stage r (k+13)) 4 = sp →
      Contains (r.state (k+13)).cpu.external sp ret →
      Space (r.state (k+13)).cpu.external sp 1 →
      (reg (stage r (k+13)) 7).setWidth 32 = BitVec.ofNat 32 who.val →
      reg (stage r (k+13)) 6 = buf → reg (stage r (k+13)) 2 = buf + num n →
      (reg (stage r (k+13)) 1).setWidth 32 = (if write then 1 else 0) →
      let l := k+13+cost
      Back r (k+13) l root ret sp ∧ reg (stage r l) 0 = answer ∧
        Flow r (k+13) l (StackPart sp)) :
    let l := k+13+cost
    Back r k l root ret sp ∧ reg (stage r l) 0 = answer ∧ Flow r k l (StackPart sp) := by
  obtain ⟨pc,ptr,top,room,di,si,dx,cx,keep,above,fl⟩ := probeTail o a space pos cap nw
  obtain ⟨done,result,mv⟩ := check fl pc ptr top room di si dx
    (by rw [cx]; cases write <;> rfl)
  exact ⟨⟨done.dest,done.ptr,fun j saved ne => (done.keep j saved ne).trans (keep j saved ne),
    above.trans done.stack⟩,result,fl.trans mv⟩

theorem uaccess_ok_base (o : Ordinary r)
    (a : AtCall r k root 0x205890 ret sp (Roles.procAddr who) buf (num n) (if write then 1 else 0))
    (low : ret.toNat < 2^32) (space : Cell (r.state k).cpu.external (sp-8))
    (row : Row who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k + checkCost buf n
    Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ Flow r k l (StackPart sp) := by
  dsimp only
  rw [show k + checkCost buf n = k+13+(31+9*visits buf n) by unfold checkCost; omega]
  refine probeDispatch (write := write) (cost := 31+9*visits buf n) (answer := 0)
    o a space pos cap (no_wrap span pos) ?_
  intro fl pc ptr top room di si dx cx
  exact check_leaves_base (write := write) o pc ptr top room low di si dx cx
    (row.move (stackStatic fl).frame)
    (keptTables (stackHigh fl (by have := a.cell.hi; omega)).ram sparse) span pos cap

theorem probeReturn (o : Ordinary r)
    (h : AtCall r k root 0x205890 0x2025eb sp (Roles.procAddr who) buf (num n) 1)
    (space : Cell (r.state k).cpu.external (sp-8))
    (row : Row who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    ProbeReturn r k (k+checkCost buf n) root sp ∧ reg (stage r (k+checkCost buf n)) 0 = 0 := by
  obtain ⟨back,zero,fl⟩ := uaccess_ok_base (write := true) o h (by decide)
    space row sparse span pos cap
  exact ⟨⟨back,stackStatic fl,stackHigh fl (by have := h.cell.hi; omega),fun _ => fl.cell⟩,zero⟩

end Transfer
end JobChannel.HTTPS.Agent.Low
