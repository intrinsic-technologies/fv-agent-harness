import Harness.Proofs.ProcessTransportBioEnqueue
import Harness.Proofs.ProcessTransportCertCopy
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.ServiceSecureContract

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open Global
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {bs rest : Bytes}
    {used n cut lo hi k : Nat} {vs : List Word} {ptr : Word}

structure Source (s : X86.State σ) (cut : Nat) (ptr : Word) (bs : Bytes) : Prop where
  data : ByteSource s ptr bs
  low : Secure.arenaAddr.toNat ≤ ptr.toNat
  size : ptr.toNat + bs.length < 2^64
  side : ptr.toNat + bs.length ≤ Secure.connectedAddr.toNat ∨ cut ≤ ptr.toNat

theorem Source.keep (h : Source s cut ptr bs) (ch : Binary.Change s t lo hi)
    (off : hi ≤ Secure.arenaAddr.toNat ∨ Binary.floor ≤ lo ∧ hi ≤ cut) :
    Source t cut ptr bs := by
  refine ⟨?_,h.low,h.size,h.side⟩
  rcases off with left|⟨bottom,top⟩
  · exact h.data.higher ch (Nat.le_trans left h.low) (Nat.le_of_lt h.size)
  rcases h.side with small|big
  · have fits : ptr.toNat + bs.length ≤ Binary.floor :=
      Nat.le_trans small (by decide)
    exact h.data.move (ch.expand bottom (Nat.le_refl _)) fits (by decide)
  · exact h.data.higher ch (Nat.le_trans top big) (Nat.le_of_lt h.size)

theorem roomForCopy (m : GlobalAccess s) {fill : Nat} (cap : fill+n ≤ capacity) :
    WritableRange s (bump sndbuf fill) n ∧
    (bump sndbuf fill).toNat = sndbuf.toNat + fill := by
  have size : sndbuf.toNat + capacity < 2^64 := by decide
  have dst : (bump sndbuf fill).toNat = sndbuf.toNat + fill := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  refine ⟨⟨?_,by rw [dst]; omega,?_⟩,dst⟩
  · rw [dst]
    exact Nat.le_trans (by decide) (Nat.le_add_right _ _)
  · intro i lt
    rw [← bump_add]
    exact (m.sndbuf (i := fill+i) (n := 1) (by omega)).2

theorem copySpace (p : Fr s 0xc8e (k+2) vs) :
    Binary.floor ≤ (stackPtr s).toNat - 16 := by
  have hi : Binary.floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  have next : Binary.floor+8 ≤ (stackPtr s - 8).toNat := p.bank.free.2.2.2.1
  rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)] at next
  change Binary.floor+8 ≤ (stackPtr s).toNat-8 at next
  omega

theorem Pending.piece [Separate σ] [StackModel σ] (h : Pending cfg z bs rest used)
    (copied : n = count used bs.length z.q.buf.length)
    (p : Fr s 0xc8e (k+2) vs) (m : GlobalAccess s)
    (data : Source s cut ptr bs) (below : (stackPtr s).toNat ≤ cut)
    (dst : gpr s 7 = bump sndbuf z.q.buf.length) (src : gpr s 6 = bump ptr used)
    (length : gpr s 2 = BitVec.ofNat 64 n) :
    ∃ t, CertCopied s t 0xc93 (k+2) vs ((bs.drop used).take n) := by
  obtain ⟨cap,inside,_,_,_⟩ := h.progress copied
  have len : ((bs.drop used).take n).length = n := by
    rw [List.length_take,Nat.min_eq_left inside]
  have atS : At s 0xc8e := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,call⟩ := atS.call p.bank.room 0x1f 0xc93 0xfffff38c
    (pinnedc8e p.wide) rfl rfl (by decide)
  obtain ⟨room,eq⟩ := roomForCopy m cap
  have off := data.size
  have done := h.done
  have ss : (bump ptr used).toNat = ptr.toNat + used := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  have upper : sndbuf.toNat + capacity ≤ Secure.arenaAddr.toNat := by decide
  have low := data.low
  have space := copySpace p
  have endArena : Secure.connectedAddr.toNat ≤ Binary.floor := by decide
  rw [List.length_drop] at inside
  have cert := CertStep.ofStep atS (opc8e p.wide) ⟨p.rip,p.bank.room⟩
    (pinnedc8e p.wide) (by decide) (by rw [call.rip]; decide) call.step
  refine certCopyCallApart p call cert (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [dst,len]; exact room
  · rw [src]; exact (data.data.drop done).take n
  · rw [dst,eq]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)
  · rw [dst,src,len,eq,ss]
    have side := data.side
    exact ⟨by omega,.inr (by omega),by omega⟩
  · rw [dst,eq,len]
    have b : sndbuf.toNat + capacity ≤ Binary.floor := by decide
    omega
  · rw [len,length]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
