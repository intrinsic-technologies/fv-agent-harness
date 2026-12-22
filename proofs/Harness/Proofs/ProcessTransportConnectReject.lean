import Harness.Proofs.ProcessTransportConnectWrites
import Harness.Proofs.ProcessTransportConnectFailure
import Harness.Proofs.ProcessTransportConnectRandom
import Harness.Proofs.ProcessTransportConnectModel

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t a b : X86.State σ} {n : Nat} {vs : List Word} {env : Environment σ}

open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture Kernel.Spec.PacketFilter

variable [StackModel σ] [Separate σ] {cfg : FilterConfig} {sock : Socket}

theorem RandomBack.reject (r : RandomBack env s a b t n (pcAt 0x1568 :: vs))
    (short : gpr b 0 ≠ 6) (access : GlobalAccess s)
    (idle : sock.phase = .idle) (ok : Reach cfg sock) :
    ∃ u, CertWalk b u ∧ ReadyToStep u ∧ u.RIP = pcAt 0x1568 ∧
      stackPtr u = stackPtr s + 8 ∧ Kept s u ∧ gpr u 0 = 0xffffffff ∧
      memLoad u.external Global.state 32 = 4 ∧
      Binary.Change t u 0x10002e000 0x10002f2c8 ∧
      (globalEnd + 40 ≤ (stackPtr s).toNat → ConnectWrites s u (stackPtr s).toNat) ∧
      ∀ seed : Seed, Reach cfg (netConnect sock seed) ∧
        (netConnect sock seed).streams = sock.streams ++ [[]] ∧
        (netConnect sock seed).frames = sock.frames := by
  obtain ⟨pad,p⟩ := r.frame
  rw [beq_eq_false_iff_ne.mpr short] at p
  have atT := access.keep r.delta
  obtain ⟨v,h⟩ := failConnect false p (atT.write (by decide)) (atT.write (by decide))
  obtain ⟨u,up,cert,ready,ip,fail,rbx,r14,r15,rbp,kept⟩ :=
    exitFailure h.frame (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨x,dx,dv⟩ := h.writes
  have sp : stackPtr v = stackPtr t := h.keep 4 (by decide)
  have dep := r.depth
  have room := (stackPtr s).isLt
  have top : stackPtr t + 40 = stackPtr s := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega
  refine ⟨u,r.after.join (h.path.join (cert rfl)),ready,ip,?_,?_,fail,
    by rw [up.mem]; exact h.dead,
    ((dx.expand (by decide) (by decide)).then (dv.expand (by decide) (by decide))).then
      (.still up.mem),?_,?_⟩
  · rw [up.rsp,sp,← top,BitVec.add_assoc]; rfl
  · intro j mem
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rbx
    · exact rbp
    · rw [kept 12 (by decide),h.keep 12 (by decide),
        r.saved 12 (by decide) (by decide) (by decide) (by decide)]
    · rw [kept 13 (by decide),h.keep 13 (by decide),
        r.saved 13 (by decide) (by decide) (by decide) (by decide)]
    · exact r14
    · exact r15
  · intro high
    exact (ConnectWrites.stack r.delta (by omega) (Nat.le_refl _)).join
      ((h.protect (by omega : globalEnd ≤ (stackPtr s).toNat)).join (.same up.mem))
  · intro seed
    exact ⟨Reach.next (.connect seed) ok idle,by simp [Socket.streams,netConnect,idle],rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
