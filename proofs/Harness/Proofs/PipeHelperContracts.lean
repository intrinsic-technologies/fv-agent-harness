import Harness.Proofs.PipeBranchDecisions

noncomputable section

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

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}
variable {d : Harness.Pipe} {wr : Bool} {entry depth : Nat} {ret : Word}
variable {addr asked : Word}
variable {high : Word} {len : Nat} {response : Word}
variable {j ticks : Nat}

def checkEnd (n i : Nat) := n+47+i
def afterCheck (n i : Nat) := checkEnd n i+4
def afterRead (n i j len : Nat) := toAt (afterCheck n i) len+5+j
def afterWrite (n j : Nat) := n+40+j

def status (r : KernelRun) (k t : Nat) := reg (stage r (k+t)) 0

def WriteRule (r : KernelRun) (k n j : Nat) (root ret high : Word)
    (d : Harness.Pipe) (addr asked : Word) :=
  Body r (k+n) (k+(n+37)) root 0x202856 ret d true addr asked 14 (stride d) →
  let sp := reg (stage r (k+(n+37))) 4 - 8
  AtCall r (k+(n+40)) root 0x205970 0x202863 sp (process d true) 0x629980 addr
      (num (amount asked)) →
  FromReturn r (k+(n+40)) (k+afterWrite n j) root sp high (amount asked)

def CheckRule (r : KernelRun) (k n i : Nat) (root ret : Word)
    (d : Harness.Pipe) (addr asked : Word) :=
  MinRead r (k+n) (k+(n+41)) root ret d addr asked →
  Probe r (k+n) (k+(n+41)) root d addr asked →
  ProbeReturn r (k+(n+47)) (k+checkEnd n i) root (reg (stage r (k+(n+41))) 4 - 8)

def ReadRule (r : KernelRun) (k n i j : Nat) (root ret high : Word)
    (d : Harness.Pipe) (addr asked : Word) :=
  let l := afterCheck n i
  let size := takeCount r (k+n) d asked
  let sp := reg (stage r (k+l)) 4 - 8
  Checked r (k+n) (k+l) root 0x2025fe ret d addr asked →
  Staged r k l (toAt l size) root d size →
  AtCall r (k+toAt l size+5) root 0x205b90 0x202643 sp (process d false) addr 0x629980 (num size) →
  ToReturn r (k+toAt l size+5) (k+afterRead n i j size) root sp high size

theorem Syscall.write (h : Syscall r (k+n) root ret d true addr asked)
    (o : Ordinary r) (w : Window r k n d)
    (step : decision r (k+n) d true asked = .copy len)
    (copy : WriteRule r k n j root ret high d addr asked) :
    let u := afterWrite n j
    (status r k u = 0 → Sent r k n u root ret high d len) ∧
    (status r k u ≠ 0 → Receipt r k n (u+3) (u+8) root ret 0xfffffffffffffff2 d .idle) := by
  obtain ⟨rfl,pos,fit,body⟩ := h.workingWrite o w.area step
  exact body.send (l := n+37) (u := afterWrite n j) o w pos fit (copy body)

theorem Syscall.probe (h : Syscall r (k+n) root ret d false addr asked)
    (o : Ordinary r) (w : Window r k n d)
    (step : decision r (k+n) d false asked = .copy len)
    (check : CheckRule r k n i root ret d addr asked) :
    (status r k (checkEnd n i) ≠ 0 →
      Receipt r k n (afterCheck n i+7) (afterCheck n i+8) root ret 0xfffffffffffffff2 d .idle) ∧
    (status r k (checkEnd n i) = 0 →
      Checked r (k+n) (k+afterCheck n i) root 0x2025fe ret d addr asked) := by
  obtain ⟨_,_,_,body⟩ := h.workingRead o w.area w.bound step
  have result : Checked r (k+n) (k+afterCheck n i) root
      (checkTarget (status r k (checkEnd n i))) ret d addr asked :=
    body.checked o (check body (body.probe o))
  constructor
  · intro fault
    rw [checkTarget,decide_eq_true fault,ite_eq_left rfl] at result
    apply noTransfer w _ (result.rejected o)
    unfold afterCheck checkEnd
    omega
  · intro ok
    rw [ok,show checkTarget 0 = 0x2025fe by decide] at result
    exact result

theorem Syscall.read (h : Syscall r (k+n) root ret d false addr asked)
    (o : Ordinary r) (w : Window r k n d)
    (step : decision r (k+n) d false asked = .copy len)
    (check : CheckRule r k n i root ret d addr asked)
    (ok : status r k (checkEnd n i) = 0)
    (copy : ReadRule r k n i j root ret high d addr asked) :
    let u := afterRead n i j len
    (status r k u = 0 → Received r k n u root ret high d len) ∧
    (status r k u ≠ 0 → Receipt r k n (u+2) (u+11) root ret 0xfffffffffffffff2 d .idle) := by
  obtain ⟨rfl,pos,ne,_⟩ := h.workingRead o w.area w.bound step
  have body := (h.probe o w step check).2 ok
  exact body.receive (u := afterRead n i j _) o w pos ne (copy body)

end JobChannel.HTTPS.Agent.Low
