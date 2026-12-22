import Kernel.Proofs.FlowCertAdminPreserve
import Kernel.Proofs.FlowCertHostRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions NicAdmin
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c x y : PlatformState} {head i : Nat} {src : Addr} {o : StepObs}
variable {m n : Ram} {cmd : ByteArray}

def AdminData (p : Addr) := Window 0x1608000 196 p ∨ Window 0x1609000 512 p

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminData.input {p : Addr} (h : AdminData p) : AdminInput p :=
  h.elim (fun a => .inr (.inr a)) (fun a => .inr (.inl a))

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminData.aqWrite (m : Ram) (head off : Nat) {k : Nat} (v : BitVec k)
    (fit : off + k/8 ≤ 64) :
    Frame AdminData m (memStore m (Tx.adminSqEntryAddr head + BitVec.ofNat 64 off) v) := by
  have base : (Tx.adminSqEntryAddr head).toNat = 0x1601000 + 64*(head % 32) :=
    addr_nat (n := 0x1601000 + 64*(head % 32)) (by omega)
  have here := addr_sum (Tx.adminSqEntryAddr head) off (by omega)
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo hi
  unfold AdminData Window at hp
  omega

theorem AdminCopied.data (h : AdminCopied w e src head b c) :
    Frame AdminData b.cpu.external c.cpu.external := by
  rintro p (host|rss)
  · exact h.host p host
  · exact h.rss p rss

theorem AdminCopied.publishThrough (h : AdminCopied w e src head b c) (hh : head < 32)
    (id : BusMemory.ValueAt b.cpu.external (Tx.adminSqEntryAddr head) (BitVec.ofNat 16 head))
    (opcode : peek b.cpu.external (Tx.adminSqEntryAddr head + 2) = some cmd[2]!)
    (body : ∀ j, 4 ≤ j → j < 64 →
      peek b.cpu.external (src + BitVec.ofNat 64 j) = some cmd[j]!)
    (pre : Frame AdminInput c.cpu.external m)
    (post : Frame AdminInput
      (memStore m (Tx.adminSqEntryAddr head + 3) (cmd[3]! ||| 1).toBitVec) n) :
    AqBytes n head (wire head cmd) ∧ Frame AdminData b.cpu.external n := by
  have carried := (pre.storeBoth (Tx.adminSqEntryAddr head + 3) (cmd[3]! ||| 1).toBitVec).trans post
  refine ⟨(h.publish hh id opcode body).frame hh (carried.mono fun _ hp => .inl hp),?_⟩
  refine h.data.trans ((pre.mono fun _ hp => hp.input).trans ?_)
  exact (AdminData.aqWrite m head 3 (cmd[3]! ||| 1).toBitVec (by decide)).trans
    (post.mono fun _ hp => hp.input)

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminData.host (fr : Frame AdminData m n) (data : HostData m) (back : HostBacked m) :
    HostData n ∧ HostBacked n :=
  ⟨data.frame (fr.mono fun _ hp => .inl hp),back.frame (fr.mono fun _ hp => .inl hp)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminData.zero (fr : Frame AdminData m n) (h : RssZero m) : RssZero n := by
  intro j hj
  refine (fr _ (.inr ?_)).trans (h j hj)
  unfold Window
  rw [addr_sum _ _ (by simp; omega)]
  simp only [BitVec.reduceToNat]
  omega

end Kernel.Proofs.Direct.FlowCert
