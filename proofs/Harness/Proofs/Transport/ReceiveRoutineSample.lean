import Harness.Proofs.Transport.ReceiveRoutineWrites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu Secure Bio
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {root s a b y : Slot.CPU} {env : Environment Slot.Mem} {value : Clock.Reading}
  {ra : Word}

theorem afterSample (finish : FromClock) (h : SavedArgs root s 0x1692 42 ra)
    (saves : Binary.Change root s ((stackPtr root).toNat - 24) (stackPtr root).toNat)
    (back : CertClockBack env s a b y 0x1697 42 (saved root ra) value)
    (access : GlobalAccess root) (limit : ra.toNat < memoryLimit Slot.Mem) (safe : SafeReturn ra) :
    ∃ u, Edges root y u ∧
      Binary.Change root u ((stackPtr root).toNat - 72) (stackPtr root).toNat ∧
      (Back root y u ra ∨ ∃ v, ReceiveCall root v u 41 ra) := by
  have resumed : SavedArgs root y 0x1697 42 ra := by
    refine ⟨back.frame,by rw [back.sp,h.sp],by rw [back.sp,h.dist],
      (back.saved 3 (by decide)).trans h.length,(back.saved 14 (by decide)).trans h.pointer,?_⟩
    intro r ok
    have sub : ∀ r ∈ ([12,13,15] : List Reg), r ∈ preserved := by decide
    exact (back.saved r (sub r ok)).trans (h.kept r ok)
  obtain ⟨u,w,d,branch⟩ := finish resumed ((access.keep saves).keep back.delta) limit safe
  have dist := h.dist
  exact ⟨u,w,(saves.expand (by omega) (Nat.le_refl _)).then
    ((back.delta.expand (by omega) (by omega)).then
      (d.expand (by omega) (Nat.le_refl _))),branch⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
