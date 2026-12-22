import Kernel.Proofs.PortCodecHexFields
import Kernel.Proofs.PortCodecHexMacLoop

namespace Kernel.Proofs.Direct.Console.Hex
open X86.Machine NicExec Kernel.Spec.Elf Kernel.Spec.PacketFilter Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {online : Bool} {mac : MacAddr}

theorem MacSource.stable {m r : Ram} {i : Nat} {bs : List UInt8}
    (src : MacSource online mac m) (out : Output i bs m r) : MacSource online mac r := by
  intro on j hj
  refine (out.frame _ ?_).trans (src on j hj)
  have addr : (0x62a9c6 + bump j).toNat = 0x62a9c6+j :=
    addr_sum 0x62a9c6 j (by change 0x62a9c6+j < 2^64; omega)
  unfold Window
  omega

theorem RouterSource.stable {m r : Ram} {i : Nat} {bs : List UInt8}
    (src : RouterSource mac m) (out : Output i bs m r) : RouterSource mac r := by
  intro j hj
  refine (out.frame _ ?_).trans (src j hj)
  have addr : (0x20c3c0 + bump j).toNat = 0x20c3c0+j :=
    addr_sum 0x20c3c0 j (by change 0x20c3c0+j < 2^64; omega)
  unfold Window
  omega

private theorem firstCode (online : Bool) (mac : MacAddr) :
    MacCode 0x20a1c0 0x20a1d0 0x20a1fc 0x20a205 (if online then 0x62a9c6 else 0x20c3c6)
      3 false (if online then mac else zeroMac) (MacSource online mac) :=
  ⟨fun ip ax dx hj src => prepareFirst ip ax dx hj src,
    ip20a1d0.writer ip20a1f1,⟨0xbb,ip20a1fc⟩,fun src out => src.stable out⟩

private theorem secondCode (mac : MacAddr) :
    MacCode 0x20a270 0x20a290 0x20a2bc 0x20a2c5 0x123fd19 5 true
      mac (RouterSource mac) := by
  refine ⟨?_,ip20a290.writer ip20a2b1,⟨0xab,ip20a2bc⟩,fun src out => src.stable out⟩
  intro x j ip ax dx hj src
  have h := prepareSecond ip dx hj src
  rw [ax] at h
  exact h

theorem firstMac (ip : x.pc = 0x20a1c0) (ptr : x.regs[14] = Tx.atByte 131)
    (ax : x.regs[0] = if online then 0x62a9c6 else 0x20c3c6) (dx : x.regs[2] = 0)
    (src : online = true → ∀ j, j < 6 →
      peek x.ram (0x62a9c6+bump j) = some (baByte mac.toBytes j)) :
    GuardCert 204 x (Post 0x20a205 131
      (hexMac (if online then mac else zeroMac)).toUTF8.data.toList (Tx.atByte 143)
      x.regs[15] [1,2,6,7,8,9,14] x) := by
  refine ((firstCode online mac).run ip ptr ax dx src (by decide)).weaken fun y r =>
    ⟨r.pc,r.ptr,r.count,?_,r.frame,r.buffer⟩
  intro j hj keep
  by_cases eq : j = 15
  · subst j
    exact r.count
  · apply r.keep j hj
    simp at keep ⊢
    omega

theorem secondMac (ip : x.pc = 0x20a270) (ptr : x.regs[14] = Tx.atByte 156)
    (ax : x.regs[0] = 0x123fd19) (dx : x.regs[2] = 0) (src : RouterSource mac x.ram) :
    GuardCert 216 x (Post 0x20a2c5 156
      (hexMac mac).toUTF8.data.toList (Tx.atByte 168)
      (0x123fd19 - Tx.atByte 166) [1,2,6,7,8,9,14,15] x) :=
  (secondCode mac).run ip ptr ax dx src (by decide)

end Kernel.Proofs.Direct.Console.Hex
