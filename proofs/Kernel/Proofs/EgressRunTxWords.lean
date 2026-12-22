import Kernel.Proofs.ByteFrame
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false

variable {m r : Ram} {p : Nat}

abbrev TxIndices := Window 0x62a9e4 4

structure TxWords (m : Ram) (p : Nat) : Prop where
  head : memLoad m 0x62a9e4 16 = BitVec.ofNat 16 p
  tail : memLoad m 0x62a9e6 16 = BitVec.ofNat 16 p

theorem TxWords.frame (h : TxWords m p) (fr : Frame TxIndices m r) : TxWords r p := by
  have area : Inside TxIndices 0x62a9e4 4 := ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(fr.load (a := 0x62a9e4) (n := 16) (area.sub 0 2 (by decide))).trans h.head,
    (fr.load (a := 0x62a9e6) (n := 16) (area.sub 2 2 (by decide))).trans h.tail⟩

end Kernel.Proofs.Direct.EgressRun
