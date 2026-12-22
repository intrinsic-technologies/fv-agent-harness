import Harness.Proofs.ProbeReturn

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
variable {ret sp : Word} {d : Harness.Pipe} {asked : Word}

open Pipes (actor)

structure Mapping (mem : Ram) (who : Fin 16) (live : Present) : Prop where
  row : Row who mem
  sparse : Sparse (homeOf who) live mem

theorem Mapping.keep (h : Mapping mem who live)
    (low : Static mem' mem) (high : High mem' mem) : Mapping mem' who live :=
  ⟨h.row.move low,keptTables high h.sparse⟩

theorem permissionAt
    (o : Ordinary r)
    (start : MinRead r k l root ret d buf asked)
    (call : Probe r k l root d buf asked)
    (pages : Mapping (r.state k).cpu.external (actor d false) live)
    (span : Span live buf.toNat (takeCount r k d asked))
    (pos : 0 < takeCount r k d asked) :
    let t := l+6+checkCost buf (takeCount r k d asked)
    ProbeReturn r (l+6) t root (reg (stage r l) 4-8) ∧ reg (stage r t) 0 = 0 := by
  have ready := pages.keep (start.over.trans call.over).frame (call.high.trans start.high).ram
  exact probeReturn o (who := actor d false) call.input call.space.rest.fst ready.row
    ready.sparse span pos (Nat.le_trans (Nat.min_le_right _ _) (amount_bound asked))

variable {len : Nat}

theorem permission (h : Syscall r (k+n) root ret d false buf asked) (o : Ordinary r)
    (w : Pipes.Window r k n d) (route : decision r (k+n) d false asked = .copy len)
    (pages : Mapping (r.state (k+n)).cpu.external (actor d false) live)
    (span : Span live buf.toNat len) :
    CheckRule r k n (checkCost buf len) root ret d buf asked ∧
    status r k (checkEnd n (checkCost buf len)) = 0 := by
  obtain ⟨rfl,pos,ne,body⟩ := h.workingRead o w.area w.bound route
  have cnt : 0 < takeCount r (k+n) d asked := by
    have := amount_positive pos
    unfold takeCount
    omega
  constructor
  · intro start call
    have hit := (permissionAt o start call pages span cnt).1
    unfold checkEnd
    rw [←Nat.add_assoc k (n+47) (checkCost _ _)]
    exact hit
  · unfold status checkEnd
    rw [←Nat.add_assoc]
    exact (permissionAt o body (body.probe o) pages span cnt).2

theorem reachesBuffer (h : Syscall r (k+n) root ret d false buf asked) (o : Ordinary r)
    (w : Pipes.Window r k n d) (route : decision r (k+n) d false asked = .copy len)
    (pages : Mapping (r.state (k+n)).cpu.external (actor d false) live)
    (span : Span live buf.toNat len) :
    Checked r (k+n) (k+afterCheck n (checkCost buf len)) root 0x2025fe ret d buf asked := by
  obtain ⟨check,ok⟩ := permission h o w route pages span
  exact (h.probe o w route check).2 ok

end Transfer
end JobChannel.HTTPS.Agent.Low
