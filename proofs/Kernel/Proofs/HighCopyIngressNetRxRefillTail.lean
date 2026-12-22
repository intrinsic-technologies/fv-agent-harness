import Kernel.Proofs.HighCopyIngressNetRxRefillFlags
import Kernel.Proofs.HighCopyIngressNetRxRefillArgs

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.RunService (counter CounterBytes Counters Words)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {x y : View} {p h : Nat} {P : Addr → Prop} {S : Addr → Form → Prop}

def nextTail (m : Ram) (p : Nat) :=
  memStore m 0x62a9ea#64 ((counter p + 1#32).setWidth 16)

theorem nextTailFrame (m : Ram) (p : Nat) :
    Frame (fun q => ¬ Window 0x62a9ea 2 q) m (nextTail m p) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

theorem increase (stamp : RxStamp S) (ip : x.pc = 0x209878)
    (ecx : x.regs[1].setWidth 32 = counter p) :
    AvoidCert P S 1 x (fun y => y.pc = 0x20987a ∧
      y.regs[1].setWidth 16 = (counter p + 1#32).setWidth 16 ∧
      KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (stamp _ _ ip209878 rfl (fun _ => rfl) rfl) with [ecx]
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj away
  simp at away
  simp [Ne.symm away]

theorem publishTail (stamp : RxStamp S) (free : ∀ q, CounterBytes q → ¬ P q)
    (ip : x.pc = 0x20987a) (cx : x.regs[1].setWidth 16 = (counter p + 1#32).setWidth 16) :
    AvoidCert P S 1 x (fun y => y.pc = 0x209881 ∧ y.regs = x.regs ∧
      y.ram = nextTail x.ram p) := by
  have addr : x.pc + 7 + (0x421169#32).signExtend 64 = 0x62a9ea#64 := by rw [ip]; rfl
  refine AvoidCert.issue (stamp _ _ ip20987a rfl (fun _ => rfl) rfl) ip ?_
    (fun _ => ?_) fun _ => .done ?_
  · change Inside Workspace (x.pc+7+(0x421169#32).signExtend 64) 2
    rw [addr]
    exact RunService.tail_range.mono fun _ => counterWorkspace
  · change Avoids P (Write.store (x.pc+7+(0x421169#32).signExtend 64)
      (x.regs[1].setWidth 16)).journal
    rw [addr]
    exact counterStore RunService.tail_range free _
  · refine ⟨?_,rfl,?_⟩
    · change x.pc+7 = _
      rw [ip]
      rfl
    · change memStore x.ram (x.pc+7+(0x421169#32).signExtend 64) (x.regs[1].setWidth 16) = _
      rw [addr,cx]
      rfl

theorem bellArgs (stamp : RxStamp S) (ip : x.pc = 0x209881)
    (tail : NicBar.Rx.tail x.ram p) :
    AvoidCert P S 2 x (fun y => y.pc = 0x20988d ∧ y.regs[2] = 0xa8001044 ∧
      y.regs[1].setWidth 32 = counter p ∧ KeepsRegs [1,2] x.regs y.regs ∧ y.ram = x.ram) := by
  refine tailRead (next := 0x209888) stamp ip209881 rfl rfl (by decide) rfl ip tail ?_
  slot_avoid_step (stamp _ _ ip209888 rfl (fun _ => rfl) rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp only [Vector.getElem_set,↓reduceIte]
    exact toCount p
  · intro j hj away
    simp at away
    simp [Ne.symm away.1,Ne.symm away.2]

structure AtRxBell (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x20988d
  ptr : y.regs[2] = 0xa8001044
  word : (y.regs[1].setWidth 32).toNat = (h+33)%65536
  keep : KeepsRegs [1,2] x.regs y.regs
  ram : y.ram = nextTail x.ram (h+32)
  counts : Counters y.ram (h+1)

theorem refillTail (stamp : RxStamp S) (free : ∀ q, CounterBytes q → ¬ P q)
    (ip : x.pc = 0x209878) (ecx : x.regs[1].setWidth 32 = counter (h+32))
    (counts : Words x.ram (h+1) (h+32)) : AvoidCert P S 4 x (AtRxBell h x) := by
  refine (increase stamp ip ecx).bind (k := 3) ?_
  rintro y ⟨pc,cx,keep,ram⟩
  refine (publishTail stamp free pc cx).bind (k := 2) ?_
  rintro z ⟨atLoad,regs,mem⟩
  have after : Counters z.ram (h+1) := by
    rw [mem,ram]
    unfold Counters
    rw [show h + 1 + 32 = h + 32 + 1 by omega]
    exact counts.afterTail
  apply (bellArgs stamp atLoad after.tail).weaken
  rintro v ⟨bell,ptr,word,more,eq⟩
  refine ⟨bell,ptr,?_,?_,by rw [eq,mem,ram],by rw [eq]; exact after⟩
  · rw [word]
    have val := RunService.Counters.word after
    have tail := after.tail
    unfold NicBar.Rx.tail at tail
    rw [tail] at val
    exact val
  · intro j hj away
    rw [more j hj away,regs,keep j hj (fun hm => away (by simp at hm ⊢; omega))]

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
