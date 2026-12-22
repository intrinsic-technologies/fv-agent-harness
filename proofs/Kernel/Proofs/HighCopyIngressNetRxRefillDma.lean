import Kernel.Proofs.SlotModelNetRun
import Kernel.Proofs.NicBarRxWrite
import Kernel.Proofs.FsRunChannels
import Kernel.Proofs.LoaderBoundaryAvoid
import Kernel.Proofs.NetRunRxPoll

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

structure RefillSite (pc : Addr) (op : Form) : Prop where
  site : SlotModel.Site pc op ∨ FlowCert.DmaSite pc op
  skip : pc ≠ KernelLinkMap.pinned.execCloexecPc
  stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR
  other : pc ≠ FsRun.lm.rxCopyEntryPc

abbrev RefillCode := AvoidCert Away RefillSite

def sqAddress (x : View) (d : BitVec 32) :=
  x.regs[13] + (x.regs[2] <<< 0) + d.signExtend 64

theorem sqSlot (ptr : x.regs[13] = 0x1605000) (idx : x.regs[2] = index p)
    (d : BitVec 32) (off : Nat) (disp : d.signExtend 64 = bump (4096+off)) :
    sqAddress x d = slot p off := by
  unfold sqAddress
  have fixed : x.regs[13] = 0x1605000#64 := ptr
  rw [fixed,idx,show index p <<< 0 = index p by simp,base,disp,bump_add]
  change bump (0x1605000 + p % 256 * 16 + (4096 + off)) =
    bump (0x1606000 + p % 256 * 16 + off)
  congr 1
  omega

theorem sqLog {n : Nat} (v : BitVec n) (fit : off + n/8 ≤ 16) :
    Avoids Away (Write.store (slot p off) v).journal := by
  have g := slotInside p fit
  have hi := g.1
  have lo : 0x1606000 ≤ (slot p off).toNat := by
    have bounds := Direct.NetRun.rx_bound p
    change 0x1606000 ≤ Direct.NetRun.rxEntry p ∧ Direct.NetRun.rxEntry p + 16 ≤ 0x1607000 at bounds
    unfold slot bump
    rw [addr_nat (by omega)]
    omega
  refine .store (.store ?_ ?_) (fun q hp no => no (g.2.2 q hp.1 hp.2)) (by omega)
  all_goals
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega

def sqFields (m : Ram) (p id : Nat) : Ram :=
  let m := memStore m (slot p 0) 0x800#16
  let m := memStore m (slot p 4) (BitVec.ofNat 16 id)
  let m := memStore m (slot p 8) (BitVec.ofNat 32 (0x1610000 + id * 2048))
  memStore m (slot p 12) 0#16

theorem sqFieldsFrame (m : Ram) (p id : Nat) : Frame Away m (sqFields m p id) :=
  awayWrite (k := p) (off := 12)
    (awayWrite (k := p) (off := 8)
      (awayWrite (k := p) (off := 4)
        (awayWrite (k := p) (off := 0) (.refl _) 0x800#16 (by decide))
        (BitVec.ofNat 16 id) (by decide))
      (BitVec.ofNat 32 (0x1610000 + id * 2048)) (by decide))
    0#16 (by decide)

theorem sqStores (ip : x.pc = 0x209834) (ptr : x.regs[13] = 0x1605000)
    (idx : x.regs[2] = index p) (reg : x.regs[14] = bump id)
    (pool : x.regs[1].setWidth 32 = BitVec.ofNat 32 (0x1610000 + id * 2048)) :
    RefillCode 4 x (fun y => y.pc = 0x20985b ∧ y.regs = x.regs ∧ y.ram = sqFields x.ram p id) := by
  have a := sqSlot ptr idx 0x1000 0 (by decide)
  have b := sqSlot ptr idx 0x1004 4 (by decide)
  have c := sqSlot ptr idx 0x1008 8 (by decide)
  have d := sqSlot ptr idx 0x100c 12 (by decide)
  apply AvoidCert.atPc ip
  refine AvoidCert.issue ⟨.inr ip209834,by decide,fun _ => rfl,by decide⟩ rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Direct.FlowCert.Dma (sqAddress x 0x1000) 2
    rw [a]
    exact slotDma p (by decide)
  · change Avoids Away (Write.store (sqAddress x 0x1000) 0x800#16).journal
    rw [a]
    exact sqLog _ (by decide)
  refine AvoidCert.issue ⟨.inr ip20983f,by decide,fun _ => rfl,by decide⟩ rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Direct.FlowCert.Dma (sqAddress x 0x1004) 2
    rw [b]
    exact slotDma p (by decide)
  · change Avoids Away (Write.store (sqAddress x 0x1004) (x.regs[14].setWidth 16)).journal
    rw [b]
    exact sqLog _ (by decide)
  refine AvoidCert.issue ⟨.inr ip209848,by decide,fun _ => rfl,by decide⟩ rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Direct.FlowCert.Dma (sqAddress x 0x1008) 4
    rw [c]
    exact slotDma p (by decide)
  · change Avoids Away (Write.store (sqAddress x 0x1008) (x.regs[1].setWidth 32)).journal
    rw [c]
    exact sqLog _ (by decide)
  refine AvoidCert.issue ⟨.inr ip209850,by decide,fun _ => rfl,by decide⟩ rfl ?_ (fun _ => ?_) fun _ => .done ?_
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

theorem sqPublish (ip : x.pc = 0x209870) (ptr : x.regs[13] = 0x1605000)
    (idx : x.regs[2] = index p) (flags : x.regs[6].setWidth 8 = BitVec.ofNat 8 (0x3c + phase p 256))
    (mem : x.ram = sqFields m p id) :
    RefillCode 1 x (fun y => y.pc = 0x209878 ∧ y.regs = x.regs ∧
      y.ram = Direct.NetRun.rxStored m p id) := by
  have addr := sqSlot ptr idx 0x1003 3 (by decide)
  apply AvoidCert.atPc ip
  refine AvoidCert.issue ⟨.inr ip209870,by decide,fun _ => rfl,by decide⟩ rfl ?_ (fun _ => ?_) fun _ => .done ?_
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
