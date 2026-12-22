import Harness.Proofs.ProcessTransportPollSlide
import Harness.Proofs.ProcessTransportPollAckOps
import Harness.Proofs.ServiceElfClockAsk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable [zone : SiteScope]
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n k : Nat} {vs : List Word} {xs : Bytes}

structure AckCopy (s t : X86.State σ) (n : Nat) (vs : List Word) (xs : Bytes) : Prop where
  frame : Fr t 0xf35 n vs
  path : CertWalk s t
  kept : Kept s t
  sp : stackPtr t = stackPtr s
  moved : Resident t.external 0x10002f320 xs
  writes : ∃ a, Binary.Change s a ((stackPtr s).toNat-16) (stackPtr s).toNat ∧
    Binary.Change a t 0x10002f320 (0x10002f320 + xs.length)

theorem ackCopy [Separate σ] [StackModel σ] (p : Fr s 0xf30 (n+2) vs)
    (dst : gpr s 7 = 0x10002f320) (src : gpr s 6 = bump 0x10002f320 k)
    (count : gpr s 2 = BitVec.ofNat 64 xs.length) (pos : 0 < k)
    (small : k + xs.length ≤ 131072)
    (room : WritableRange s 0x10002f320 xs.length)
    (input : ByteSource s (bump 0x10002f320 k) xs) :
    ∃ t, AckCopy s t (n+2) vs xs := by
  have atCall : At s 0xf30 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨b,call⟩ := atCall.call p.bank.room 0x3f 0xf35 0xfffff10a
    (pinnedf30 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep atCall (opf30 p.wide) ⟨atCall.ip,p.bank.room⟩ (pinnedf30 p.wide)
    (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨pb,desc,exactCall⟩ := Clock.pushedFrame p call
  have spill := saved_change p.bank call.mem
  have regD := (call.keep 7 (by decide)).trans dst
  have regS := (call.keep 6 (by decide)).trans src
  have addr : (gpr b 6).toNat = 0x10002f320 + k := by
    rw [regS,bump,BitVec.toNat_add_of_lt] <;>
      simp only [show (0x10002f320 : Word).toNat = 0x10002f320 by rfl,BitVec.toNat_ofNat] <;> omega
  have lo : (gpr b 6).toNat + xs.length ≤ floor := by unfold floor; omega
  have order : (gpr b 7).toNat < (gpr b 6).toNat := by
    rw [regD,addr]
    change 0x10002f320 < 0x10002f320 + k
    omega
  have bytes : ByteSource b (gpr b 6) xs := by
    rw [regS] at lo ⊢
    exact input.move spill lo (by decide)
  obtain ⟨t,path,h,moved,a,push,copy⟩ := Move.slide pb (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [regD]; exact room.move spill) (by rw [regD]; decide) bytes lo order
    ((call.keep 2 (by decide)).trans count)
  rw [regD] at copy moved
  have step : (stackPtr b).toNat + 8 = (stackPtr s).toNat := desc.rsp
  have high : floor + 8 ≤ (stackPtr b).toNat := pb.bank.free.1
  have first : Binary.Change s a ((stackPtr s).toNat-16) (stackPtr s).toNat :=
    (exactCall.expand (by omega) (Nat.le_refl _)).then (push.expand (by omega) (by omega))
  have top : floor ≤ (stackPtr s).toNat := p.bank.free.low
  have whole : Binary.Change s t 0x10002f320 (stackPtr s).toNat :=
    (first.expand (by unfold floor at high; omega) (Nat.le_refl _)).then (copy.expand (Nat.le_refl _)
      (by change 0x10002f320 + xs.length ≤ _; unfold floor at top; omega))
  have sp : stackPtr t = stackPtr s := by
    rw [h.sp,call.sp,pushAddr,BitVec.sub_add_cancel]
  exact ⟨t,⟨p.next whole (by decide),p.wide,h.ready,h.rip.trans pb.bank.top,
    p.bank.next sp whole (Nat.le_refl _)⟩,CertWalk.cons cert path,
    thenKept (singleKept call.keep) h.saved,sp,moved,a,first,copy⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
