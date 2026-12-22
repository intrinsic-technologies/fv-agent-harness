import Kernel.Proofs.RunServiceHeldBytes
import Kernel.Proofs.HighCopyArgs
import Kernel.Proofs.HighCopy

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open HighCopy (kva)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m : Ram} {c : RxCompletion} {P : History} {i j n : Nat}
  {x : View} {s ret d : Addr}

def source (c : RxCompletion) : Addr := bump (bufBase c.id + c.metadata.offset.toNat)

theorem Packet.address (pkt : Packet P m c) :
    (source c).toNat = bufBase c.id + c.metadata.offset.toNat := by
  have := pkt.fits
  have := pkt.small
  apply addr_nat
  unfold bufBase
  omega

theorem Packet.range (pkt : Packet P m c) :
    enaRxBufBase ≤ (source c).toNat ∧ (source c).toNat < enaRxBufBase + enaRxBufPoolSize ∧
      (source c).toNat + c.len ≤ enaRxBufBase + enaRxBufPoolSize := by
  change 0x1610000 ≤ _ ∧ _ < 0x1620000 ∧ _ ≤ 0x1620000
  rw [pkt.address]
  have := pkt.fits
  have := pkt.nonempty
  have := pkt.small
  unfold bufBase
  omega

theorem Packet.buffer (pkt : Packet P m c) (hi : i < c.len) :
    RxPost.Buffer c.id (source c + bump i) := by
  have fit := pkt.fits
  have small := pkt.small
  refine ⟨small,?_⟩
  change bufBase c.id ≤ _ ∧ _ < bufBase c.id + 2048
  unfold bump
  have stop : (source c).toNat + i < 2^64 := by rw [pkt.address]; unfold bufBase; omega
  rw [addr_sum _ _ stop,pkt.address]
  omega

theorem Packet.stable (pkt : Packet P m c) (fit : n ≤ c.len) :
    HighCopy.Stable (Held c) (source c) n :=
  fun _ hi _ => .inr (pkt.buffer (Nat.lt_of_lt_of_le hi fit))

theorem Packet.read (pkt : Packet P m c) :
    HighCert.Read m (source c) (source c) c.len := by
  have lo : 0x1610000 ≤ (source c).toNat := pkt.range.1
  have hi : (source c).toNat + c.len ≤ 0x1620000 := pkt.range.2.2
  have inside : Inside HighCert.Dma (source c) c.len :=
    ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  refine ⟨.inr ⟨rfl,inside.mono fun _ h => .inr (.inr (.inl h))⟩,?_⟩
  obtain ⟨f,len,pay,_⟩ := pkt.data
  intro i hit
  rw [source,bump_add,bump,pay i (by omega)]
  rfl

end Kernel.Proofs.Direct.RunService
