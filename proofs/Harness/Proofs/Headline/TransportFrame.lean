import Harness.Proofs.Headline.TransportLayout
import Harness.Proofs.Headline.Transport

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Harness.Proofs.Headline.Transport

open JobChannel (Bytes)
open JobChannel.Network.TCP JobChannel.Network.Fixture
open Kernel.Spec.PacketFilter Harness.Spec.Headline

theorem packet_reconstructed (cfg : FilterConfig) (h : Stamp) (b : Bytes)
    (out : TransportStreams) (cursor : TcpCursor) (fits : h.size b ≤ 1480) :
    let next := cursorAfter cursor h.syn h.seq.toUInt32 h.port
    (next.count > 0 ∧ h.port = next.source) →
    (h.syn = true → b.length = 0 ∧ next.first = h.seq.toUInt32 + 1) →
    Supplied out (next.count - 1) (h.seq.toUInt32 - next.first).toNat b →
    assembleFrame out cursor (frameLayout (packet cfg h b)) =
      some (next,packet cfg h b) := by
  intro next good handshake part
  have a := assembleFrame_intro out cursor (frameLayout (packet cfg h b)) b
  obtain ⟨port,seq,header,flags⟩ := clear_fields cfg h b
  unfold clearBytes buffer at port seq header flags
  dsimp only at a
  rw [port,seq,header,flags] at a
  have minSize : 54 ≤ 34 + 4 * (h.offset >>> 4).toNat := by
    have := (data_offset h).1
    omega
  have len : 34 + 4 * (h.offset >>> 4).toNat + b.length =
      (frameLayout (packet cfg h b)).length := by
    rw [(data_offset h).2]
    simp only [frameLayout,List.length_mapIdx,packet,buffer_data,List.length_append,
      link_len,tcp_len,Stamp.size]
    omega
  have result := a minSize len good handshake part
  have eq := clear_payload cfg h b
  unfold clearBytes at eq
  rw [eq] at result
  change assembleFrame out cursor (frameLayout (packet cfg h b)) =
    some (next,fixTcpChecksum (buffer (link cfg h (h.size b) ++ blankSegment cfg h b))) at result
  rw [fix_packet cfg h b fits] at result
  exact result

end Harness.Proofs.Headline.Transport
