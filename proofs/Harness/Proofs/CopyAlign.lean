import Harness.Proofs.CopyReturn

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

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop atCheckedPC)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

open HybridBytes

theorem copyAlign (o : Ordinary r) (a : CopyBody r entry k ret sp d buf hub n)
    (h : Reached r k root (atOffset d 0x20598f))
    (di : reg (stage r k) 7 = Roles.procAddr who) (cap : n ≤ 4096) :
    CopyBody r entry (k+4) ret sp d buf hub n ∧
    Contains (r.state (k+4)).cpu.external (sp+16) 0xfffffffffffffff2 ∧
    Reached r (k+4) root (if 2^64 ≤ buf.toNat+n then atLoop d 0x205a5f else atOffset d 0x2059a3) ∧
    reg (stage r (k+4)) 7 = Roles.procAddr who ∧ reg (stage r (k+4)) 2 = buf + num n := by
  have m := moveRange o h
  have bp : reg (stage r (k+1)) 5 + 0xffffffffffffffd0 = sp+16 := by
    rw [m.other 5 (by decide),a.bp,BitVec.add_assoc]; rfl
  have start : Flow r k (k+1) (StackPart (sp+24)) := .plain m.still
  have f := writeFault (d := d) o (rebase m.dest (by cases d <;> rfl)) bp (a.room.keep start)
  obtain ⟨b,dx⟩ := copyBounds o f.dest ((f.regs 2).trans (m.val.trans a.bx))
    ((f.regs 3).trans ((m.other 3 (by decide)).trans a.left)) cap
  obtain ⟨_,mid,last,_⟩ := a.room.addr
  have lo := a.room.base.lo
  have store : Flow r (k+1) (k+2) (StackPart (sp+24)) := f.stack (by omega) (by omega)
  have body := a.step ((start.trans store).trans (.plain b.still)) (by
    intro j hj
    rw [b.kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide),f.regs,
      m.other j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide)])
  refine ⟨body,?_,b.dest,?_,dx⟩
  · exact (show Contains (r.state (k+2)).cpu.external (sp+16) 0xfffffffffffffff2 from
      ⟨store.cell (a.room.keep start).answer,f.loaded⟩).move b.still.frame
  · rw [b.kept 7 (by decide),f.regs,m.other 7 (by decide),di]

end Transfer
end JobChannel.HTTPS.Agent.Low
