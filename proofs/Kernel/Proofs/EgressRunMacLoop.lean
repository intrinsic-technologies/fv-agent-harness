import Kernel.Proofs.EgressRunMacBody
import Kernel.Proofs.EgressRunPacket

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Machine X86Proofs
open Direct.IngressFilter (cfgPtr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Arguments (f : ByteArray) (x : View) : Prop where
  packet : Packet x.ram f
  lo : 54 ≤ f.size
  si : x.regs[6] = buf
  di : x.regs[7] = cfgPtr

variable {s : Side} {x y z : View} {f : ByteArray} {a b : Addr} {n k : Nat}

theorem Moved.trans (u : Moved x a y) (v : Moved y b z) : Moved x b z :=
  ⟨v.atPc,u.keep.trans v.keep,v.ram.trans u.ram⟩

theorem Arguments.after (h : Arguments f x) (v : Moved x a y) : Arguments f y :=
  ⟨by rw [v.ram]; exact h.packet,h.lo,(v.keep 6 (by decide) (by decide)).trans h.si,
    (v.keep 7 (by decide) (by decide)).trans h.di⟩

def tailGood (s : Side) (m : Ram) (f : ByteArray) (n : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => if same m f (s.offset n) then tailGood s m f (n+1) k else false

def tailCost (s : Side) (m : Ram) (f : ByteArray) (n : Nat) : Nat → Nat
  | 0 => 2
  | k + 1 => 7 + (if same m f (s.offset n) then tailCost s m f (n+1) k else s.extra)

def exitPc (s : Side) (ok : Bool) : Addr := if ok then s.finish else 0x2066e8

def macGood (s : Side) (m : Ram) (f : ByteArray) : Bool :=
  if same m f s.base then tailGood s m f 0 5 else false

def macCost (s : Side) (m : Ram) (f : ByteArray) : Nat :=
  3 + (if same m f s.base then 2 + tailCost s m f 0 5 else 0)

def Side.start : Side → Addr | .hop => 0x206533 | .nic => 0x206574

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
