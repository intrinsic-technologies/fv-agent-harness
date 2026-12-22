import Kernel.Proofs.FlowCertAdminService
import Kernel.Proofs.FlowCertFollow
import Kernel.Proofs.FlowCertAdminLoops

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def AdminKept (w : InitialWorld) (p : Addr) := Resume.StableByte w p ∨ AdminInput p

variable {w : InitialWorld} {p a src : Addr} {head j : Nat}
variable {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminInput.scratch (hp : AdminInput p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  rw [InterruptFrame.inside]
  unfold AdminInput Window at hp
  omega

def adminPhase (w : InitialWorld) : Phase w where
  pre := AdminQuiet
  kept := AdminKept w
  scratch _ hp := hp.elim (fun h => h.1) AdminInput.scratch
  raise pre s := pre.raise s
  tick := by
    intro e b t c o pre step svc bar
    obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp svc.exactStep
    have eq := RunSecurity.bus_unique hu step
    subst u
    obtain ⟨post,kept⟩ := pre.service e t svc.quiet.2.2
      (bar.mono fun _ hp => hp.bar b.nic.cfg)
    exact ⟨post,fun p hp => hp.elim (fun stable => svc.frame p stable.2)
      (fun input => kept p (.inl input))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem adminInput (head : Nat) (hj : j < 64) :
    AdminInput (Tx.adminSqEntryAddr head + BitVec.ofNat 64 j) := by
  left
  unfold Window
  have base : (Tx.adminSqEntryAddr head).toNat = 0x1601000+64*(head%32) :=
    addr_nat (n := 0x1601000+64*(head%32)) (by omega)
  have bound : (Tx.adminSqEntryAddr head + BitVec.ofNat 64 j).toNat =
      0x1601000+64*(head%32)+j := by
    rw [addr_sum _ _ (by omega),base]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem queueInput (hj : j < 512) : AdminInput (0x1609000#64 + BitVec.ofNat 64 j) := by
  right; left
  unfold Window
  rw [addr_sum _ _ (by simp; omega)]
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem dwordByte (a : Addr) (j : Nat) :
    dword a (j/4) + BitVec.ofNat 64 (j%4) = a + BitVec.ofNat 64 j := by
  rw [dword,BitVec.add_assoc,← BitVec.ofNat_add,Nat.div_add_mod]

omit [Kernel.Proofs.NetworkConfig] in
theorem QueueLoop.byte (h : QueueLoop x 128 y) (hj : j < 512) :
    peek y.ram (0x1609000#64 + BitVec.ofNat 64 j) = some 0 := by
  have cell := h.mem.written (j/4) (Nat.zero_le _) (by omega) (j%4) (by omega)
  rw [dwordByte] at cell
  simpa [storedByte] using cell

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminLoop.byte (h : AdminLoop x src head 16 y) (safe : Inside Workspace src 64)
    (present : Present x.ram) (lo : 4 ≤ j) (hi : j < 64) :
    peek y.ram (Tx.adminSqEntryAddr head + BitVec.ofNat 64 j) =
      peek x.ram (src + BitVec.ofNat 64 j) := by
  have read : Inside Workspace (dword src (j/4)) 4 := safe.sub _ _ (by omega)
  have before := BusMemory.of_present x.ram (dword src (j/4)) 32
    (fun i h => present _ (.inl (read.byte i h))) (j%4) (by omega)
  have after := h.mem.written (j/4) (by omega) (by omega) (j%4) (by omega)
  rw [dwordByte] at before after
  exact after.trans before.symm

omit [Kernel.Proofs.NetworkConfig] in
theorem Dwords.stable {m r : Ram} {first limit i : Nat} {f : Nat → BitVec 32}
    (h : Dwords a first limit f m i r) (inside : Inside Dma a (4*limit)) :
    Frame (Resume.StableByte w) m r := by
  apply h.frame.mono
  intro p hp hit
  unfold Window at hit
  have pos : first < limit := by omega
  exact hp.2 (inside.2.2 p (by omega) (by omega))

end Kernel.Proofs.Direct.FlowCert
