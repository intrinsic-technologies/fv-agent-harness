import Kernel.Proofs.ServiceInit

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {m n : Ram} {head tail : Nat}

def Allowed (cmd : ByteArray) : Prop :=
  (field cmd 2 1 = 9 ∧ field cmd 17 1 = 26) ∨
    (field cmd 2 1 = 2 ∧ field cmd 6 1 = 32) ∨
    (field cmd 2 1 = 4 ∧ field cmd 4 2 = 0)

structure CommandAt (head : Nat) (m : Ram) (tail : Nat) : Prop where
  next : advance head tail 32 = some 1
  entry : ∃ cmd, readBytes m (ringEntry enaAqBase 32 64 head) 64 = some cmd ∧ Allowed cmd

def AqRegion (p : Addr) : Prop := 0x1601000 ≤ p.toNat ∧ p.toNat < 0x1601800

theorem CommandAt.frame (h : CommandAt head m tail) (fr : Frame AqRegion m n) :
    CommandAt head n tail := by
  obtain ⟨cmd,rd,legal⟩ := h.entry
  refine ⟨h.next,cmd,Eq.trans (Service.read_agree ?_) rd,legal⟩
  intro j hj
  apply fr
  change 0x1601000 ≤ (BitVec.ofNat 64 (0x1601000 + head%32*64+j)).toNat ∧
    (BitVec.ofNat 64 (0x1601000 + head%32*64+j)).toNat < 0x1601800
  rw [addr_nat (by omega)]
  omega

end Kernel.Proofs.Direct.RunService
