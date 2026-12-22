import Kernel.Proofs.HighCopyIngressNetRxRefillFlags
import Kernel.Proofs.UserCopyOther
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.NicBar.Rx (slot slotInside slotDma Away awayWrite)
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false
openEnaInternals

variable {x y : View} {p off id : Nat} {m : Ram}

def RxStampCopy (S : Addr → Form → Prop) : Prop :=
  ∀ pc op, SlotModel.Site pc op → (pc == 0x202310) = false →
    (∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) →
    (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false → S pc op

def SqSite (pc : Addr) (op : Form) := RefillSite pc op ∧ CopyGuard.Away pc

abbrev SqCode := AvoidCert Away SqSite

theorem sqStoresCopy (ip : x.pc = 0x209834) (ptr : x.regs[13] = 0x1605000)
    (idx : x.regs[2] = index p) (reg : x.regs[14] = bump id)
    (pool : x.regs[1].setWidth 32 = BitVec.ofNat 32 (0x1610000 + id * 2048)) :
    SqCode 4 x (fun y => y.pc = 0x20985b ∧ y.regs = x.regs ∧ y.ram = sqFields x.ram p id) := by
  have a := sqSlot ptr idx 0x1000 0 (by decide)
  have b := sqSlot ptr idx 0x1004 4 (by decide)
  have c := sqSlot ptr idx 0x1008 8 (by decide)
  have d := sqSlot ptr idx 0x100c 12 (by decide)
  apply AvoidCert.atPc ip
  refine AvoidCert.issue ⟨⟨.inr ip209834,by decide,fun _ => rfl,by decide⟩,CopyGuard.away_of_test rfl⟩ rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Direct.FlowCert.Dma (sqAddress x 0x1000) 2
    rw [a]
    exact slotDma p (by decide)
  · change Avoids Away (Write.store (sqAddress x 0x1000) 0x800#16).journal
    rw [a]
    exact sqLog _ (by decide)
  refine AvoidCert.issue ⟨⟨.inr ip20983f,by decide,fun _ => rfl,by decide⟩,CopyGuard.away_of_test rfl⟩ rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Direct.FlowCert.Dma (sqAddress x 0x1004) 2
    rw [b]
    exact slotDma p (by decide)
  · change Avoids Away (Write.store (sqAddress x 0x1004) (x.regs[14].setWidth 16)).journal
    rw [b]
    exact sqLog _ (by decide)
  refine AvoidCert.issue ⟨⟨.inr ip209848,by decide,fun _ => rfl,by decide⟩,CopyGuard.away_of_test rfl⟩ rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Direct.FlowCert.Dma (sqAddress x 0x1008) 4
    rw [c]
    exact slotDma p (by decide)
  · change Avoids Away (Write.store (sqAddress x 0x1008) (x.regs[1].setWidth 32)).journal
    rw [c]
    exact sqLog _ (by decide)
  refine AvoidCert.issue ⟨⟨.inr ip209850,by decide,fun _ => rfl,by decide⟩,CopyGuard.away_of_test rfl⟩ rfl ?_ (fun _ => ?_) fun _ => .done ?_
  · change Inside Direct.FlowCert.Dma (sqAddress x 0x100c) 2
    rw [d]
    exact slotDma p (by decide)
  · change Avoids Away (Write.store (sqAddress x 0x100c) 0#16).journal
    rw [d]
    exact sqLog _ (by decide)
  · refine ⟨rfl,rfl,?_⟩
    change memStore (memStore (memStore (memStore x.ram (sqAddress x 0x1000) 0x800#16)
      (sqAddress x 0x1004) (x.regs[14].setWidth 16))
      (sqAddress x 0x1008) (x.regs[1].setWidth 32)) (sqAddress x 0x100c) 0#16 = _
    rw [a,b,c,d,reg,pool,bump,BitVec.setWidth_ofNat_of_le (by decide)]
    rfl

theorem sqPublishCopy (ip : x.pc = 0x209870) (ptr : x.regs[13] = 0x1605000)
    (idx : x.regs[2] = index p) (flags : x.regs[6].setWidth 8 = BitVec.ofNat 8 (0x3c + phase p 256))
    (mem : x.ram = sqFields m p id) :
    SqCode 1 x (fun y => y.pc = 0x209878 ∧ y.regs = x.regs ∧
      y.ram = Direct.NetRun.rxStored m p id) := by
  have addr := sqSlot ptr idx 0x1003 3 (by decide)
  apply AvoidCert.atPc ip
  refine AvoidCert.issue ⟨⟨.inr ip209870,by decide,fun _ => rfl,by decide⟩,CopyGuard.away_of_test rfl⟩ rfl ?_ (fun _ => ?_) fun _ => .done ?_
  · change Inside Direct.FlowCert.Dma (sqAddress x 0x1003) 1
    rw [addr]
    exact slotDma p (by decide)
  · change Avoids Away (Write.store (sqAddress x 0x1003) (x.regs[6].setWidth 8)).journal
    rw [addr]
    exact sqLog _ (by decide)
  · refine ⟨rfl,rfl,?_⟩
    change memStore x.ram (sqAddress x 0x1003) (x.regs[6].setWidth 8) = _
    rw [addr,flags,mem]
    rfl

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.RunService (counter CounterBytes)
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false
openEnaInternals

variable {x y : View} {p id : Nat}

theorem tailReadCopy {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {Q : View → Prop}
    {pc next : Addr} {d : BitVec 32} (stamp : RxStampCopy S)
    (site : Site pc (Direct.FsRecovery.Form16.read16 1 (.rip d)))
    (ok : (pc == 0x202310) = false) (other : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false)
    (addr : pc + 7 + d.signExtend 64 = 0x62a9ea#64) (succ : pc + 7 = next)
    (ip : x.pc = pc) (tail : NicBar.Rx.tail x.ram p)
    (cont : AvoidCert P S n ⟨next,Vector.set x.regs 1 ((BitVec.ofNat 16 p).setWidth 64),
      x.flags,x.ram⟩ Q) : AvoidCert P S (n+1) x Q := by
  refine .issue (stamp _ _ site ok (fun _ => rfl) other) ip ?_ (fun _ => Avoids.nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 2
    rw [ip,addr]
    exact RunService.tail_range.mono fun _ => RunService.counter_input
  change AvoidCert P S n ⟨x.pc+7,Vector.set x.regs 1
    ((memLoad x.ram (x.pc+7+d.signExtend 64) 16).setWidth 64),x.flags,x.ram⟩ Q
  unfold NicBar.Rx.tail at tail
  rw [ip,addr,succ,tail]
  exact cont

theorem sqStampCopy : RxStampCopy SqSite := by
  intro pc op site ok stable other
  have away := CopyGuard.away_of_test other
  exact ⟨⟨.inl site,beq_eq_false_iff_ne.mp ok,stable,away.1⟩,away⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx

copy_replay Kernel.Proofs.CopyNetSq [
  Kernel.Proofs.Direct.SlotModel.NetRun.Rx.RefillCode => Kernel.Proofs.Direct.SlotModel.NetRun.Rx.SqCode,
  Kernel.Proofs.Direct.SlotModel.NetRun.Rx.RefillSite => Kernel.Proofs.Direct.SlotModel.NetRun.Rx.SqSite,
  Kernel.Proofs.Direct.SlotModel.NetRun.Rx.sqStores => Kernel.Proofs.Direct.SlotModel.NetRun.Rx.sqStoresCopy,
  Kernel.Proofs.Direct.SlotModel.NetRun.Rx.sqPublish => Kernel.Proofs.Direct.SlotModel.NetRun.Rx.sqPublishCopy,
  Kernel.Proofs.Direct.SlotModel.NetRun.Rx.sqStamp => Kernel.Proofs.Direct.SlotModel.NetRun.Rx.sqStampCopy,
  Kernel.Proofs.Direct.SlotModel.NetRun.Rx.tailRead => Kernel.Proofs.Direct.SlotModel.NetRun.Rx.tailReadCopy
] in Kernel.Proofs.Direct.SlotModel.NetRun.Rx.refillDescriptor
