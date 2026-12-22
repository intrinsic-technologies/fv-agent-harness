import Harness.Proofs.ProbeRange
import Harness.Proofs.TransferTableOps
import Harness.Proofs.TransferAddressOps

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

def visits (v : Word) (n : Nat) : Nat := if 4096 < v.toNat % 4096 + n then 2 else 1

def following (pos : Nat) := pos / 4096 * 4096 + 4096

theorem nextPage (pos : Nat) :
    num (pos/4096*4096) + 4096 = num (following pos) := num_add _ 4096

theorem lastPage (sp : Span live buf.toNat n) (cap : n ≤ chunkMax)
    (more : following buf.toNat < buf.toNat+n) :
    IsMapped live (following buf.toNat) ∧
    following buf.toNat/4096*4096 = following buf.toNat ∧
    ¬following (following buf.toNat) < buf.toNat+n := by
  change n ≤ 4096 at cap
  have low : buf.toNat ≤ following buf.toNat := by unfold following; omega
  have ok := sp (following buf.toNat - buf.toNat) (by omega)
  rw [Nat.add_sub_of_le low] at ok
  refine ⟨ok,?_⟩
  unfold following
  omega

theorem endWord (v : Word) (n : Nat) : num n + v = num (v.toNat+n) := by
  rw [BitVec.add_comm,←num_add]; simp [num]

variable {kill : List (BitVec 5)}

theorem Block.join (a : Block r k i root p kill) (b : Block r (k+i) j root q kill) :
    Block r k (i+j) root q kill := by
  constructor
  · rw [←Nat.add_assoc]
    exact a.still.trans b.still
  · rw [←Nat.add_assoc]
    exact b.dest
  · intro regNo h
    rw [←Nat.add_assoc]
    exact (b.kept regNo h).trans (a.kept regNo h)

theorem walk (sp : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (h : Reached r k root p) (cursor : BitVec 5) (ready : reg (stage r k) cursor = pageStart buf)
    (step : ∀ {l i}, Reached r l root p →
      High (r.state l).cpu.external (r.state k).cpu.external →
      (∀ j, j ∉ kill → reg (stage r l) j = reg (stage r k) j) → IsMapped live i →
      reg (stage r l) cursor = num (i/4096*4096) →
      Block r l 9 root (if following i < buf.toNat+n then p else q) kill ∧
        reg (stage r (l+9)) cursor = num (following i)) :
    Block r k (9 * visits buf n) root q kill := by
  have active : IsMapped live buf.toNat := by simpa using sp 0 pos
  obtain ⟨first,advance⟩ := step h (fun _ _ => rfl) (fun _ _ => rfl) active ready
  by_cases more : following buf.toNat < buf.toNat+n
  · obtain ⟨active',eq,last⟩ := lastPage sp cap more
    simp only [more,↓reduceIte] at first
    obtain ⟨two,_⟩ := step first.dest first.still.high.ram first.kept active' (by rw [eq,advance])
    simp only [last,↓reduceIte] at two
    rw [show visits buf n = 2 by unfold visits; rw [ite_eq_left (by unfold following at more; omega)]]
    exact first.join two
  · simp only [more,↓reduceIte] at first
    rw [show visits buf n = 1 by unfold visits; rw [ite_eq_right (by unfold following at more; omega)]]
    exact first

end Transfer
end JobChannel.HTTPS.Agent.Low
