import Kernel.Proofs.IngressRunTcpRound

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y : View} {id off n i k : Nat} {f : ByteArray} {acc : Word}

def tcpLoopPCs : Nat → List Addr
  | 0 => tailPCs
  | 1 => tailPCs ++ oddPCs
  | k+2 => roundPCs ++ tcpLoopPCs k

theorem tcpLoopSize (k : Nat) :
    (tcpLoopPCs k).length = 20*(k/2) + 4 + 8*(k%2) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k+2 =>
      rw [tcpLoopPCs,List.length_append,show roundPCs.length = 20 by decide,ih k (by omega)]
      omega

theorem Walk.loop (s : Walk D x id off f n 0x207737 i acc y)
    (remaining : i+k = f.size) (bound : f.size ≤ 1514) :
    Leaf D (tcpLoopPCs k) y
      (Walk D x id off f n 0x207794 (f.size - k%2) (bitsLoop f n i k acc))
    := by
  induction k using Nat.strongRecOn generalizing i acc y with
  | ind k ih =>
    match k with
    | 0 =>
      have last := s.lastTest (by omega) (by omega) bound
      rw [ite_eq_left (by omega)] at last
      rw [tcpLoopPCs,bitsLoop]
      rw [show f.size - 0%2 = i by omega]
      exact last
    | 1 =>
      rw [tcpLoopPCs,bitsLoop]
      rw [show f.size - 1%2 = i by omega]
      exact s.lastByte remaining bound
    | k+2 =>
      rw [tcpLoopPCs,bitsLoop]
      rw [show f.size - (k+2)%2 = f.size - k%2 by omega]
      exact (s.pair (by omega) bound).bind fun _ next => ih k (by omega) next (by omega)

end Kernel.Proofs.Direct.IngressFilter
