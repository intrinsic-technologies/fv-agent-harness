import Kernel.Proofs.IngressRunIpNext

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {p pc : Addr} {i id off k : Nat}
  {u : UInt32} {f : ByteArray}

def ipPC (i : Nat) : Addr := if i < 34 then 0x2076a1 else 0x2076bb

def ipRoundPCs : List Addr :=
  [0x2076a1,0x2076a5,0x2076a8,0x2076ab,0x2076b0,0x2076b3,0x2076b6,0x2076b9]

def ipLoopPCs : Nat → List Addr
  | 0 => []
  | k+1 => ipRoundPCs ++ ipLoopPCs k

theorem IpSum.round (s : IpSum x (ipPC i) i u.toBitVec y)
    (src : Header D (ptr id off) x) (h : RunService.Payload x.ram id off f)
    (lo : 54 ≤ f.size) (hi : i+2 ≤ 34) :
    Leaf D ipRoundPCs y (IpSum x (ipPC (i+2)) (i+2) (u + (loadBe16 f i).toUInt32).toBitVec) := by
  have frame := src.frame
  rw [← s.ram] at frame
  have data := (s.keep 6 (by decide) (by decide)).trans src.data
  have ip := s.ip
  rw [ipPC,ite_eq_left (by omega)] at ip
  refine (ipPair frame data ip s.cursor hi).bind (qs := [0x2076b3,0x2076b6,0x2076b9])
    fun _ a => (ipNext D a.ip a.cursor hi).weaken fun _ b => ?_
  refine ⟨b.ip,b.cursor,?_,(s.keep.trans a.keep).trans b.keep,b.ram.trans (a.ram.trans s.ram)⟩
  rw [b.acc,a.acc,s.acc,s.ram,one_byte h (by omega),one_byte h (by omega),
    BitVec.add_assoc,word_bytes]
  rfl

theorem IpSum.loop (s : IpSum x (ipPC i) i u.toBitVec y)
    (src : Header D (ptr id off) x) (h : RunService.Payload x.ram id off f)
    (lo : 54 ≤ f.size) (remaining : i+2*k = 34) :
    Leaf D (ipLoopPCs k) y (IpSum x 0x2076bb 34 (csumAddPairs f i k u).toBitVec) := by
  induction k generalizing i u y with
  | zero =>
    have eq : i = 34 := by omega
    subst i
    exact .done s
  | succ k ih =>
    rw [ipLoopPCs,csumAddPairs]
    exact (s.round src h lo (by omega)).bind fun _ next => ih next (by omega)

def ipSumPCs : List Addr := [0x207699,0x20769c] ++ ipLoopPCs 10

theorem ipSum (src : Header D (ptr id off) x) (h : RunService.Payload x.ram id off f)
    (lo : 54 ≤ f.size) (ip : x.pc = 0x207699) :
    Leaf D ipSumPCs x (IpSum x 0x2076bb 34 (csumAddPairs f 14 10 0).toBitVec) :=
  (ipStart D ip).bind (qs := ipLoopPCs 10) fun _ s =>
    IpSum.loop (u := 0) (i := 14) s src h lo (by decide)

end Kernel.Proofs.Direct.IngressFilter
