import Harness.Proofs.LibFieldsSpec
import Harness.Proofs.ProcessSlotLoad
import X86Proofs.Program.ReadWrite.Store

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
open _root_.Harness.Spec.ServiceSlot (SlotCPU Word)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ProcessSlotTransport (memLoad_congr)
open Kernel.Spec.Machine (memLoad)
open X86.Machine
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t : SlotCPU} {o p : Object} {off idx : Nat}

theorem Object.extent (current : o.current s) :
    0x100060130 ≤ o.base.toNat ∧ o.base.toNat + o.size ≤ 0x100160390 := by
  cases o with
  | stream | config => decide
  | handshake x =>
    have lo : 0x100060130 ≤ x.toNat := current.2.1
    have hi : x.toNat + 0x528 ≤ 0x100160130 := current.2.2
    exact ⟨lo,Nat.le_trans hi (by decide)⟩

theorem Object.layout (tracked : off ∈ o.tracked) : off % 8 = 0 ∧ off + 8 ≤ o.size := by
  have ok : o.tracked.all (fun n => decide (n % 8 = 0 ∧ n + 8 ≤ o.size)) = true := by
    cases o <;> rfl
  exact of_decide_eq_true (List.all_eq_true.mp ok _ tracked)

theorem Object.address (current : o.current s) (tracked : off ∈ o.tracked) :
    (o.addr off).toNat = o.base.toNat + off := by
  have hi := (Object.extent current).2
  have fit := (Object.layout tracked).2
  rw [Object.addr,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Object.separate (one : o.current s) (two : p.current s) (ne : o ≠ p) :
    o.base.toNat + o.size ≤ p.base.toNat ∨ p.base.toNat + p.size ≤ o.base.toNat := by
  cases o with
  | stream =>
    cases p with
    | stream => exact (ne rfl).elim
    | config => decide
    | handshake _ => exact .inr two.2.2
  | config =>
    cases p with
    | stream => decide
    | config => exact (ne rfl).elim
    | handshake _ => exact .inr (Nat.le_trans two.2.2 (by decide))
  | handshake x =>
    cases p with
    | stream => exact .inl one.2.2
    | config => exact .inl (Nat.le_trans one.2.2 (by decide))
    | handshake y => exact (ne (congrArg Object.handshake (one.1.symm.trans two.1))).elim

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
