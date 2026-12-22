import Harness.Proofs.ProcessTransportSendResult
import Harness.Proofs.ProcessTransportCursorQueue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1300000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Network.TCP
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {lo hi : Nat} {cfg : FilterConfig}

def SendArea (lo hi : Nat) : Prop :=
  hi ≤ 0x10002e008 ∨ (0x10002f2c4 ≤ lo ∧ hi ≤ 0x10002f320) ∨ 0x10005f320 ≤ lo

instance (lo hi : Nat) : Decidable (SendArea lo hi) := by
  unfold SendArea
  infer_instance

theorem SendStable.ofChange (d : Binary.Change s t lo hi) (area : SendArea lo hi)
    (rcv : memLoad t.external Global.rcv_nxt 32 = memLoad s.external Global.rcv_nxt 32) :
    SendStable s t := by
  unfold SendArea at area
  have same (x : Word) (bits : Nat)
      (span : 0x10002e008 ≤ x.toNat ∧ x.toNat + bits/8 ≤ 0x10002f2c4) :
      memLoad t.external x bits = memLoad s.external x bits :=
    loadAcross d (by omega) (by omega)
  refine ⟨same Global.lport 16 (by decide),same Global.iss 32 (by decide),
    same Global.rcv_len 64 (by decide),rcv,?_,?_⟩
  · intro q cap h
    have len : Global.snd_len.toNat = 0x10002f2a0 := rfl
    have nxt : Global.snd_nxt.toNat = 0x10002f2bc := rfl
    have una : Global.snd_una.toNat = 0x10002f2c0 := rfl
    have buf : Global.sndbuf.toNat = 0x10002f320 := rfl
    unfold capacity at cap
    exact h.keep cap d (by omega) (by omega) (by omega)
  · intro p h
    have len := same Global.rcv_len 64 (by decide)
    exact ⟨rcv.trans h.rcvNxt,by rw [len]; exact h.size,by rw [len]; exact h.window,
      (same Global.peer_mss 16 (by decide)).trans h.mss,h.pos,h.bound,(same Global.peer_wnd 32 (by decide)).trans h.wnd⟩

theorem SendStable.low (d : Binary.Change s t lo hi) (area : SendArea lo hi)
    (before : hi ≤ Global.rcv_nxt.toNat) : SendStable s t :=
  .ofChange d area (Http.Cpu.loadAbove d Global.rcv_nxt 32 before (by decide))

theorem SendRoute.afterError (h : SendRoute s cfg) (d : Binary.Change s t lo hi)
    (before : hi ≤ config.toNat) : SendRoute t cfg := by
  have keep {x : Word} {bs : Bytes} (b : Resident s.external x bs)
      (lo' : config.toNat ≤ x.toNat) (bound : x.toNat + bs.length ≤ 2^64) :
      Resident t.external x bs := by
    apply b.kept (Nat.le_refl _)
    intro i lt
    apply d.other _ (.inr ?_)
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  refine ⟨keep h.next (by decide) (by change (config+6).toNat + 6 ≤ 2^64; decide),
    keep h.nic (Nat.le_refl _) (by change config.toNat + 6 ≤ 2^64; decide),?_,?_,?_⟩
  · rw [Http.Cpu.loadAbove d (config+12) 32 (Nat.le_trans before (by decide)) (by decide),h.src]
  · rw [Http.Cpu.loadAbove d (config+16) 32 (Nat.le_trans before (by decide)) (by decide),h.dst]
  · rw [Http.Cpu.loadAbove d (config+20) 16 (Nat.le_trans before (by decide)) (by decide),h.port]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
