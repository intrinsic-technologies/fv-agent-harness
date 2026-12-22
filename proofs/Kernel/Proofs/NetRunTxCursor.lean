import Kernel.Proofs.NetRunTxCursorSites
import Kernel.Proofs.NetRunTxDecision
import Kernel.Proofs.NetRunIndex
import Kernel.Proofs.EgressRunFill
import X86Proofs.Refine.Lemma.Store

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.Guarantees Kernel.Spec.Layout
open Kernel.Proofs.Direct.SlotModel.DwordCompare

variable {p : Nat} {x y z : View} {m : Ram}

def Tail (p : Nat) (m : Ram) := memLoad m 0x62a9e6#64 16 = BitVec.ofNat 16 p

theorem tailArea : Inside Workspace 0x62a9e6 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  change 0x62a9e6 ≤ a.toNat at lo
  change a.toNat < 0x62a9e6+2 at hi
  exact .inl (by omega)

theorem Tail.frame {r : Ram} (old : Tail p m) (fr : Frame Inputs m r) : Tail p r :=
  (fr.load (n := 16) (tailArea.mono fun _ => Workspace.input)).trans old

theorem Tail.byte (h : Tail p m) : memLoad m 0x62a9e6#64 8 = BitVec.ofNat 8 p := by
  have eq := X86Proofs.Refine.extractLsb'_memLoad m 0x62a9e6#64 (n := 16) 0 8
    (by decide) (by decide) (by decide)
  rw [← show (0x62a9e6#64 + BitVec.ofNat 64 (0 / 8)) = 0x62a9e6#64 by rfl,← eq]
  unfold Tail at h
  rw [h,← BitVec.setWidth_eq_extractLsb' (by decide),BitVec.setWidth_ofNat_of_le (by decide)]

structure Selected (p : Nat) (x y z : View) : Prop where
  pc : z.pc = 0x209547
  ptr : 0x1604000#64 + z.regs[0] = Tx.descriptorAtRank p
  call : Caller x z
  mem : z.ram = y.ram

def nextWord (p : Nat) : BitVec 16 :=
  ((BitVec.ofNat 16 p).setWidth 32 + 1#32).setWidth 16

theorem nextWord_eq (p : Nat) : nextWord p = BitVec.ofNat 16 (p+1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nextWord,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def advanced (p : Nat) (m : Ram) := memStore m 0x62a9e6#64 (nextWord p)

theorem advance_tail (p : Nat) (m : Ram) : Tail (p+1) (advanced p m) := by
  unfold Tail advanced
  rw [read_back _ _ _ (by decide) (by decide),nextWord_eq]

theorem advance_frame (p : Nat) (m : Ram) :
    Frame (fun a => ¬ Window 0x62a9e6 2 a) m (advanced p m) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

structure AtBell (p : Nat) (x y z : View) : Prop where
  pc : z.pc = 0x20959b
  rcx : z.regs[1] = 0xa8001040
  eax : z.regs[0].setWidth 32 = (nextWord p).setWidth 32
  call : Caller x z
  mem : z.ram = advanced p y.ram
  tail : Tail (p+1) z.ram

structure Complete (x y z : View) : Prop where
  pc : z.pc = 0x2095e0
  sp : z.regs[4] = 0x123ff18
  len : z.regs[7] = x.regs[2]
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  idx : z.regs[15] = x.regs[15]
  fetch : memLoad z.ram 0x123ff18 64 = 0x200cae
  ram : z.ram = y.ram

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
