import Kernel.Proofs.Loop
import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.FlowCertQueueReply

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals

variable {cfg : Ena.Config} {m : Ram}

structure CqStack (id : BitVec 16) (m : Ram) : Prop where
  index : memLoad m 0x123fee0 16 = id
  depth : memLoad m 0x123fee2 16 = 256
  clear : memLoad m 0x123fee8 32 = 0

structure SqStack (db : BitVec 32) (m : Ram) : Prop where
  index : memLoad m 0x123fee0 16 = 0
  offset : memLoad m 0x123fee4 32 = db

def QueueCopy (h : Nat) (r m : Ram) :=
  ∀ i < 64, peek m (bump (0x123fed8+i)) = peek r (bump (slot h+i))

variable {r : Ram} {h id db : Nat}

theorem QueueCopy.load (copy : QueueCopy h r m) {off n v : Nat}
    (bytes : Bytes r (slot h + off) (n/8) (Service.Shadow.octets v))
    (size : n % 8 = 0) (hi : off+n/8 ≤ 64) (small : v < 2^n) :
    memLoad m (bump (0x123fed8 + off)) n = BitVec.ofNat n v := by
  apply BusMemory.ValueAt.ram _ size
  intro i lt
  have eq := copy (off+i) (by omega)
  unfold bump at eq ⊢
  rw [← Nat.add_assoc,← Nat.add_assoc,bytes i lt] at eq
  rw [← BitVec.ofNat_add,eq]
  simp only [storedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  rfl

theorem CqReply.stack (rep : CqReply h id r) (copy : QueueCopy h r m) (small : id < 65536) :
    CqStack (BitVec.ofNat 16 id) m :=
  by
    have a := copy.load (n := 16) (off := 8) (v := id) rep.index rfl (by decide) small
    have b := copy.load (n := 16) (off := 10) (v := 256) rep.depth rfl (by decide) (by decide)
    have c := copy.load (n := 32) (off := 16) (v := 0) rep.clear rfl (by decide) (by decide)
    rw [show bump (0x123fed8+8) = 0x123fee0 by decide] at a
    rw [show bump (0x123fed8+10) = 0x123fee2 by decide] at b
    rw [show bump (0x123fed8+16) = 0x123fee8 by decide] at c
    exact ⟨a,b,c⟩

theorem SqReply.stack (rep : SqReply h db r) (copy : QueueCopy h r m) (small : db < 2^32) :
    SqStack (BitVec.ofNat 32 db) m := by
  have a := copy.load (n := 16) (off := 8) (v := 0) rep.index rfl (by decide) (by decide)
  have b := copy.load (n := 32) (off := 12) (v := db) rep.offset rfl (by decide) small
  rw [show bump (0x123fed8+8) = 0x123fee0 by decide] at a
  rw [show bump (0x123fed8+12) = 0x123fee4 by decide] at b
  exact ⟨a,b⟩

theorem CqStack.frame {idx : BitVec 16} (q : CqStack idx r) (fr : Frame (Window 0x123fee0 12) r m) :
    CqStack idx m := by
  have area : Inside (Window 0x123fee0 12) 0x123fee0 12 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(fr.load (a := 0x123fee0) (n := 16) (area.sub 0 2 (by decide))).trans q.index,
    (fr.load (a := 0x123fee2) (n := 16) (area.sub 2 2 (by decide))).trans q.depth,
    (fr.load (a := 0x123fee8) (n := 32) (area.sub 8 4 (by decide))).trans q.clear⟩

end Kernel.Proofs.Direct.FlowCert
