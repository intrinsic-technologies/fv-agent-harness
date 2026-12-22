import Harness.Proofs.CopyWalk
import Harness.Proofs.ProbePath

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

theorem precheck (o : Ordinary r)
    (a : CopyBody r entry k ret sp d buf hub n)
    (h : Reached r k root (atOffset d 0x20598f))
    (di : reg (stage r k) 7 = Roles.procAddr who)
    (sparse : Sparse (homeOf who) live (r.state entry).cpu.external)
    (row : Row who (r.state entry).cpu.external)
    (topBound : (reg (stage r entry) 4).toNat ≤ 0x1600000)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k+4+10+(31+9*visits buf n)+3
    CopyBody r entry l ret sp d buf hub n ∧
    Reached r l root (atCheckedPC d 0x2059d3) ∧
    reg (stage r l) 7 = Roles.procAddr who := by
  obtain ⟨body,status,test,proc,stop⟩ := copyAlign o a h di cap
  have upper := (span (n-1) (by omega)).2.1
  unfold startVA extent at upper
  rw [ite_eq_right (by omega : ¬2^64 ≤ buf.toNat+n)] at test
  obtain ⟨checked,_,dest,restore⟩ := copyWalk (cost := 31+9*visits buf n) (answer := 0)
    o body test status proc stop (by
      intro flow here ptr top room low idx addr endPtr perm
      have hi := body.room.base.hi
      have old := stackHigh body.flow topBound
      exact check_leaves_base (write := d) o here ptr top room low idx addr endPtr perm
        ((row.move (stackStatic body.flow).frame).move (stackStatic flow).frame)
        (keptTables (stackHigh flow (by omega)).ram (keptTables old.ram sparse))
        span pos cap)
  exact ⟨checked,dest,restore⟩

end Transfer
end JobChannel.HTTPS.Agent.Low
