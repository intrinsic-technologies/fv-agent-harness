import Harness.Proofs.ServiceMainReject
import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s root o origin : Slot.CPU} {loop : Main.Loop} {ret n : Nat}

structure Buffer (p : Code.Port) (s : Slot.CPU) : Prop where
  area : Slot.Area (p.base s) (p.limit s).toNat
  text : p.fd = 0 → Launch.Machine.textEnd ≤ (p.base s).toNat

theorem headerBuffer (h : Code.Header root s none loop) :
    Buffer .requestHead s := by
  have stack := h.ctx.stack
  constructor
  · change Slot.Area (gpr s 5 + (-46#64)) 5
    right
    rw [h.ctx.base.header]
    omega
  · intro _
    exact h.ctx.storeLow (d := 46) (by decide)

theorem bodyBuffer (h : Code.Body root s none loop n) :
    Buffer .requestData s := by
  have size := h.range.2
  constructor
  · change Slot.Area (gpr s 15) (dword s 12).toNat
    rw [h.query,h.len]
    left
    exact ⟨by decide,Nat.le_trans (Nat.add_le_add_left size _) (by decide)⟩
  · intro _
    change Launch.Machine.textEnd ≤ (gpr s 15).toNat
    rw [h.query]
    decide

theorem failureBuffer (h : Code.Failure.Sending root origin o s ret)
    (bound : (stackPtr origin).toNat + 40 ≤ 0x103ff0000) :
    Buffer .failure s := by
  have distance := h.call.distance
  have above : 0x103ef1000 + 48 ≤ (stackPtr origin).toNat := h.base.high
  have push : (pushAddr o).toNat = (stackPtr o).toNat - 8 :=
    History.Machine.Space.push (n := 8)
      (by unfold History.Machine.Space; omega) (Nat.le_refl _)
  have hi : 0x103ef1000 + 32 ≤ (pushAddr o).toNat := h.high
  constructor
  · change Slot.Area (gpr s 5 + (-8#64)) 5
    right
    rw [h.pending.bp,←BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le]
    · rw [show (8#64).toNat = 8 by rfl]
      omega
    · change 8 ≤ (pushAddr o).toNat
      omega
  · intro impossible
    contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
