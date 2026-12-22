import Harness.Proofs.ProcessTransportPacketChange
import Harness.Proofs.ProcessTransportSendArgs
import Harness.Proofs.ProcessTransportLocals

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 900000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {lo hi l top : Nat} {h : Stamp}

theorem PacketChange.loadGap (d : PacketChange s t lo hi l top) (x : Word) (n : Nat)
    (low : hi ≤ x.toNat) (high : x.toNat + n/8 ≤ l) (small : l ≤ 2^64) :
    memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro i lt
  have bound : i < n/8 := lt
  unfold memByte
  rw [d.gap] <;> rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem StampAt.across (stamp : StampAt s h) (d : PacketChange s t txf.toNat hi l top)
    (low : hi ≤ rcvNext.toNat) (high : rcvNext.toNat+4 ≤ l) (small : l ≤ 2^64) :
    StampAt t h := by
  have len := loadBefore d.toChange rcvLength 64 (by decide) (by decide)
  exact ⟨(loadBefore d.toChange localPort 16 (by decide) (by decide)).trans stamp.port,
    (loadBefore d.toChange txCounter 64 (by decide) (by decide)).trans stamp.id,
    by rw [d.loadGap rcvNext 32 low high small]; exact stamp.ack,
    by rw [len]; exact stamp.size,by rw [len]; exact stamp.window⟩

theorem StampAt.stack (stamp : StampAt s h) (d : Binary.Change s t l top)
    (high : Binary.floor ≤ l) (small : l ≤ 2^64) : StampAt t h :=
  stamp.across (PacketChange.stack d (Nat.le_trans (by decide) high))
    (Nat.le_refl _) (Nat.le_trans (by decide) high) small

theorem Locals.stable {bp : Word} (room : Locals s bp) (d : Binary.Change s t lo hi)
    (upper : hi + 80 ≤ bp.toNat) (off width : Nat)
    (first : width / 8 ≤ off := by decide) (last : off ≤ 80 := by decide) :
    memLoad t.external (localAt bp off) width = memLoad s.external (localAt bp off) width := by
  have addr := room.addr last
  have small := bp.isLt
  exact Http.Cpu.loadAbove d _ _ (by omega) (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
