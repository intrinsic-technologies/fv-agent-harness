import Kernel.Proofs.ConsoleRunStorePlan
import Kernel.Proofs.FlowCertCommand

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf EntryRestore EntryRestore.Rep
open Kernel.Spec.PageTable
open PageStore (dst)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c f : PlatformState} {i j n q : Nat} {nextPC : Addr}
  {v : BitVec 8} {byte : UInt8}

def OutsidePage (w : InitialWorld) (p : Addr) :=
  ¬ Wipe.page.area p ∧ Resume.StableByte w p

omit [Kernel.Proofs.NetworkConfig] in
theorem dst_inj (hn : n < 4096) (hq : q < 4096) : dst n = dst q ↔ n = q := by
  have hi := PageStore.high.hi
  unfold PageStore.dst bump
  rw [addr_eq,addr_sum _ _ (by omega),addr_sum _ _ (by omega)]
  omega

structure Changed (w : InitialWorld) (n : Nat) (byte : UInt8) (b c : PlatformState) : Prop where
  frame : Frame (OutsidePage w) b.cpu.external c.cpu.external
  page : ∀ q < 4096, peek c.cpu.external (dst q) =
    if n = q then some byte else peek b.cpu.external (dst q)

theorem changed (pre : Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    (put : PageStore.Post w e sig i a nextPC (dst n) v j c)
    (post : Frame (Resume.StableByte w) c.cpu.external f.cpu.external)
    (hn : n < 4096) (val : v = byte.toBitVec) : Changed w n byte b f := by
  have fr := put.frame.trans post
  constructor
  · intro p hp
    have neq : dst n ≠ p := fun eq => hp.1 (eq ▸ PageStore.inside hn)
    rw [fr p hp.2,FlowCert.writeOne,ite_eq_right neq,pre p hp.2]
  · intro q hq
    have stable := Wipe.stable (PageStore.inside hq) put.ready.cpu.world
    have raw : UInt8.ofBitVec v = byte := (congrArg UInt8.ofBitVec val).trans rfl
    rw [fr _ stable,FlowCert.writeOne,pre _ stable]
    by_cases eq : n = q
    · rw [ite_eq_left ((dst_inj hn hq).mpr eq),ite_eq_left eq]
      exact congrArg some raw
    · rw [ite_eq_right (mt (dst_inj hn hq).mp eq),ite_eq_right eq]

end Kernel.Proofs.Direct.Console.Payload
