import Harness.Proofs.Headline.TransportPacket

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Harness.Proofs.Headline.Transport

open JobChannel (Bytes)
open JobChannel.Network.TCP JobChannel.Network.Fixture
open Kernel.Spec.PacketFilter Harness.Spec.Headline

def clearBytes (f : ByteArray) : Bytes := (frameLayout f).map fun b => b.getD 0

private theorem clear_byte (bs : Bytes) (start : 54 ≤ 34 + 4 * (byteAt (buffer bs) 46 >>> 4).toNat)
    (i : Nat) (hi : i < 50) :
    byteAt (buffer (clearBytes (buffer bs))) i = byteAt (buffer bs) i := by
  rw [byte,byte,clearBytes,frameLayout,buffer_data,List.getElem?_map,List.getElem?_mapIdx]
  have keep : ¬ (i = 50 ∨ i = 51 ∨ 34 + 4 * (byteAt (buffer bs) 46 >>> 4).toNat ≤ i) :=
    by omega
  cases bs[i]? with
  | none => rfl
  | some b =>
    change (if i = 50 ∨ i = 51 ∨ 34 + 4 * (byteAt (buffer bs) 46 >>> 4).toNat ≤ i
      then none else some b).getD 0 = b
    rw [ite_eq_right keep] <;> rfl

theorem clear_fields (cfg : FilterConfig) (h : Stamp) (b : Bytes) :
    let f := buffer (clearBytes (packet cfg h b))
    loadBe16 f 34 = h.port ∧ loadBe32 f 38 = h.seq.toUInt32 ∧
    byteAt f 46 = h.offset ∧ byteAt f 47 = h.flags := by
  obtain ⟨port,_,seq,_,header,flags,_⟩ := read_tcp cfg h b
  have start : 54 ≤ 34 + 4 * (byteAt (packet cfg h b) 46 >>> 4).toNat := by
    rw [header,(data_offset h).2]
    omega
  have eq : ∀ i < 50, byteAt (buffer (clearBytes (packet cfg h b))) i =
      byteAt (packet cfg h b) i := clear_byte _ start
  dsimp only
  refine ⟨?_,?_,(eq 46 (by decide)).trans header,(eq 47 (by decide)).trans flags⟩
  · rw [← port,loadBe16,loadBe16,eq 34 (by decide),eq (34+1) (by decide)]
  · rw [← seq,loadBe32,loadBe32,eq 38 (by decide),eq (38+1) (by decide),
      eq (38+2) (by decide),eq (38+3) (by decide)]

private def mask (start i : Nat) (b : UInt8) : Option UInt8 :=
  if i = 50 ∨ i = 51 ∨ start ≤ i then none else some b

private theorem clear_prefix (pre sum rest body : Bytes)
    (p : pre.length = 50) (s : sum.length = 2) :
    let start := 52 + rest.length
    (((pre ++ sum ++ rest ++ body).mapIdx (mask start)).map fun x => x.getD 0).take start =
      pre ++ [0,0] ++ rest := by
  let start := 52 + rest.length
  have before : ((pre.mapIdx (mask start)).map fun x => x.getD 0) = pre := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have keep : ¬ (i = 50 ∨ i = 51 ∨ start ≤ i) := by unfold start; omega
      rw [List.getElem_map,List.getElem_mapIdx]
      simp only [mask,ite_eq_right keep,Option.getD_some]
  have gap : ((sum.mapIdx fun i => mask start (i + pre.length)).map fun x => x.getD 0) =
      ([0,0] : Bytes) := by
    obtain _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ := sum <;> simp at s
    rw [p]
    rfl
  have after : ((rest.mapIdx fun i => mask start (i + (pre ++ sum).length)).map
      fun x => x.getD 0) = rest := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_map,List.getElem_mapIdx]
      have keep : ¬ (i + (pre ++ sum).length = 50 ∨ i + (pre ++ sum).length = 51 ∨ start ≤ i + (pre ++ sum).length) :=
        by rw [List.length_append,p,s]; unfold start; omega
      simp only [mask,ite_eq_right keep,Option.getD_some]
  dsimp only
  rw [List.mapIdx_append,List.mapIdx_append,List.mapIdx_append,List.map_append,
    List.map_append,List.map_append,before,gap,after]
  rw [show 52 + rest.length = (pre ++ ([0,0] : Bytes) ++ rest).length by simp [p]; omega,
    List.take_left]

theorem clear_payload (cfg : FilterConfig) (h : Stamp) (b : Bytes) :
    (clearBytes (packet cfg h b)).take (34 + 4 * (h.offset >>> 4).toNat) ++ b =
      link cfg h (h.size b) ++ blankSegment cfg h b := by
  let pre := link cfg h (h.size b) ++ tcpStart cfg h
  let sum := checksum (pseudo cfg (h.size b) ++ tcpStart cfg h ++ [0,0] ++ tcpEnd h b)
  let rest := [0,0] ++ h.options
  have parts : (packet cfg h b).data.toList = pre ++ sum ++ rest ++ b := by
    simp only [packet,buffer_data,pre,sum,rest,tcp,JobChannel.Network.TCP.insert,
      tcpEnd,List.append_assoc]
  have first : 34 + 4 * (h.offset >>> 4).toNat = 52 + rest.length := by
    rw [(data_offset h).2]
    simp only [rest,List.length_append,List.length_cons,List.length_nil]
    omega
  rw [clearBytes,frameLayout,parts,(read_tcp cfg h b).2.2.2.2.1,first]
  change (((pre ++ sum ++ rest ++ b).mapIdx (mask (52 + rest.length))).map
    fun x => x.getD 0).take (52 + rest.length) ++ b = _
  rw [clear_prefix pre sum rest b (by simp [pre]) (checksum_size _)]
  simp only [pre,rest,blankSegment,tcpEnd,List.append_assoc]

end Harness.Proofs.Headline.Transport
