import Kernel.Proofs.EgressRunLoads
import Kernel.Proofs.EgressRunGuard
import Kernel.Proofs.EgressRunValidation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open Direct.IngressFilter (Source LoadAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev buf : Addr := Tx.bufferAddr 0

structure Packet (m : Ram) (f : ByteArray) : Prop where
  bound : f.size ≤ 1514
  data : ∀ i : Fin f.size, peek m (buf + bump i.val) = some f[i.val]

variable {a : Addr} {m r : Ram} {x : View} {f : ByteArray} {i : Nat} {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem Packet.cell (h : Packet m f) (hi : i < f.size) : Payload (buf + bump i) := by
  have := h.bound
  have base : buf.toNat = 0x1620000 := rfl
  unfold Payload bump
  rw [addr_sum _ _ (by omega),base]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Packet.frame (h : Packet m f) (fr : Frame Payload m r) : Packet r f :=
  ⟨h.bound,fun i => (fr _ (h.cell i.isLt)).trans (h.data i)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Packet.push (h : Packet m f) (safe : Inside Workspace a 8) (v : Addr) :
    Packet (memStore m a v) f := by
  refine h.frame (Frame.afterWrite m a v (.refl _) ?_ ?_)
  · have := safe.1
    omega
  · exact fun p hp l u => hp.outside (safe.2.2 p l u)

theorem packet_entry (h : Call b f) (bound : f.size ≤ 1514)
    (safe : Inside Workspace ((view b).sp-8) 8) : Packet (entry (view b)).ram f :=
  (show Packet b.cpu.external f from ⟨bound,h.data⟩).push safe 0x209523

omit [Kernel.Proofs.NetworkConfig] in
theorem Packet.byte (h : Packet m f) (hi : i < f.size) :
    peek m (buf + bump i) = some (PacketFilter.byteAt f i) := by
  simp only [PacketFilter.byteAt,hi,↓reduceDIte]
  exact h.data ⟨i,hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Packet.source (h : Packet m f) : Source Payload m buf f.size := by
  refine ⟨⟨rfl,?_,fun i hi => ?_⟩,fun _ hi _ => h.cell hi⟩
  · have base : buf.toNat = 0x1620000 := rfl
    have := h.bound
    refine ⟨by omega,by omega,fun p l u => .inr (.inr (.inl ?_))⟩
    unfold HighCert.Dma
    omega
  · rw [h.byte hi]
    rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Packet.read (h : Packet m f) (hi : i < f.size) :
    ramReadByte m (buf + bump i) = PacketFilter.byteAt f i := by
  change (peek m _).getD 0 = _
  rw [h.byte hi]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Packet.load (h : Packet m f) (hi : i < f.size) :
    memLoad m (buf + bump i) 8 = (PacketFilter.byteAt f i).toBitVec := by
  rw [memLoad_8]
  exact congrArg UInt8.toBitVec (h.read hi)

omit [Kernel.Proofs.NetworkConfig] in
theorem Packet.word (h : Packet m f) (hi : i + 2 ≤ f.size) :
    (memLoad m (buf + bump i) 16).rotateLeft 8 = (loadBe16 f i).toBitVec := by
  apply Direct.EgressRun.rol_network m (buf + bump i) f i (h.source.sub i 2 hi).low.bounds.1
    (h.read (i := i) (by omega))
  rw [BitVec.add_assoc,show bump i + 1 = bump (i+1) from bump_add i 1]
  exact h.read (by omega)

variable {code : List UInt8} {len k : Nat} {dst : BitVec 5} {am : AddrMode} {pc : Addr}
  {Q : View → Prop}

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
