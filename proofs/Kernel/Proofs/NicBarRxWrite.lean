import Kernel.Proofs.NicBarRxStores
import Kernel.Proofs.NicBarRxRing
import Kernel.Proofs.FlowCertJournal
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.NicBar.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
open FlowCert
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem tailWorkspace : Inside Workspace 0x62a9ea#64 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  change 0x62a9ea ≤ p.toNat at lo
  change p.toNat < 0x62a9ec at hi
  exact .inl ⟨by omega,by omega⟩

theorem tailInput : Inside Inputs 0x62a9ea#64 2 :=
  tailWorkspace.mono fun _ h => .inl h

def buffer (k : Nat) := bump (enaRxBufBase + k * 2048)
def slot (k off : Nat) := bump (NetRun.rxEntry k + off)
def effectiveSlot (x : View) (d : BitVec 32) :=
  x.regs[15] + (x.regs[2] <<< 0) + d.signExtend 64

def fields (m : Ram) (k : Nat) : Ram :=
  let m := memStore m (slot k 0) 0x800#16
  let m := memStore m (slot k 4) (BitVec.ofNat 16 k)
  let m := memStore m (slot k 8) (BitVec.ofNat 32 (enaRxBufBase + k * 2048))
  memStore m (slot k 12) 0#16

variable {k off len : Nat} {x : View} {m : Ram}

theorem address (hk : k < 32) (base : x.regs[15] = 0x1607000)
    (index : x.regs[2] = bump (k*16)) (d : BitVec 32) (off : Nat)
    (disp : (0x1607000 : Addr) + d.signExtend 64 = bump (enaRxSqBase + off)) :
    effectiveSlot x d = slot k off := by
  unfold effectiveSlot
  rw [base,index,(show bump (k*16) <<< 0 = bump (k*16) by simp),BitVec.add_assoc,BitVec.add_comm (bump (k*16)),
    ← BitVec.add_assoc,disp,bump_add,slot,NetRun.rxEntry,Nat.mod_eq_of_lt (by omega)]
  exact congrArg bump (by omega)

theorem slotInside (k : Nat) (fit : off + len ≤ 16) : Inside RxRing (slot k off) len := by
  have bound := NetRun.rx_bound k
  change 0x1606000 ≤ NetRun.rxEntry k ∧ NetRun.rxEntry k + 16 ≤ 0x1607000 at bound
  unfold Inside slot bump
  rw [addr_nat (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000
  omega

theorem slotDma (k : Nat) (fit : off + len ≤ 16) : Inside Dma (slot k off) len :=
  (slotInside k fit).mono fun _ => RxRing.dma

theorem writeFields (hk : k < 32) (pc : x.pc = 0x209153)
    (base : x.regs[15] = 0x1607000) (index : x.regs[2] = bump (k*16))
    (id : x.regs[1] = bump k) (buf : x.regs[0] = buffer k) :
    GuardPath 4 x (fun y => y = {x with pc := 0x20917a, ram := fields x.ram k}) := by
  have a := address hk base index 0xfffff000 0 (by decide)
  have b := address hk base index 0xfffff004 4 (by decide)
  have c := address hk base index 0xfffff008 8 (by decide)
  have d := address hk base index 0xfffff00c 12 (by decide)
  apply GuardPath.atPc pc
  refine GuardPath.issue (.inr ip209153) rfl ?_ fun _ => ?_
  · change Inside Dma (effectiveSlot x 0xfffff000) 2
    rw [a]; exact slotDma _ (by decide)
  refine GuardPath.issue (.inr ip20915e) rfl ?_ fun _ => ?_
  · change Inside Dma (effectiveSlot x 0xfffff004) 2
    rw [b]; exact slotDma _ (by decide)
  refine GuardPath.issue (.inr ip209167) rfl ?_ fun _ => ?_
  · change Inside Dma (effectiveSlot x 0xfffff008) 4
    rw [c]; exact slotDma _ (by decide)
  refine GuardPath.issue (.inr ip20916f) rfl ?_ fun _ => ?_
  · change Inside Dma (effectiveSlot x 0xfffff00c) 2
    rw [d]; exact slotDma _ (by decide)
  apply GuardPath.done
  change View.mk 0x20917a x.regs x.flags
    (memStore (memStore (memStore (memStore x.ram (effectiveSlot x 0xfffff000) 0x800#16)
      (effectiveSlot x 0xfffff004) (x.regs[1].setWidth 16))
      (effectiveSlot x 0xfffff008) (x.regs[0].setWidth 32))
      (effectiveSlot x 0xfffff00c) 0#16) = _
  rw [a,b,c,d,id,buf,buffer,bump,bump,BitVec.setWidth_ofNat_of_le (by decide),
    BitVec.setWidth_ofNat_of_le (by decide)]
  rfl

theorem writePhase (hk : k < 32) (pc : x.pc = 0x20918f)
    (base : x.regs[15] = 0x1607000) (index : x.regs[2] = bump (k*16))
    (flags : x.regs[7].setWidth 8 = 0x3d) (mem : x.ram = fields m k) :
    GuardPath 1 x (fun y => y = {x with pc := 0x209197,ram := NetRun.rxStored m k k}) := by
  have a := address hk base index 0xfffff003 3 (by decide)
  have phaseVal : (0x3d : BitVec 8) = BitVec.ofNat 8 (0x3c + phase k 256) := by
    rw [phase,Nat.div_eq_of_lt (by omega)] <;> decide
  apply GuardPath.atPc pc
  refine GuardPath.issue (.inr ip20918f) rfl ?_ fun _ => GuardPath.done ?_
  · change Inside Dma (effectiveSlot x 0xfffff003) 1
    rw [a]; exact slotDma _ (by decide)
  change View.mk 0x209197 x.regs x.flags
    (memStore x.ram (effectiveSlot x 0xfffff003) (x.regs[7].setWidth 8)) = _
  rw [mem,a,flags,phaseVal]
  rfl

def Away (p : Addr) : Prop := ¬ RxRing p

theorem awayWrite {n : Ram} {bits : Nat} (h : Frame Away m n)
    (v : BitVec bits) (fit : off + bits / 8 ≤ 16) :
    Frame Away m (memStore n (slot k off) v) := by
  have bound := slotInside k fit
  exact Frame.afterWrite n _ v h (by have := bound.1; omega)
    fun p away lo hi => away (bound.2.2 p lo hi)

theorem fieldsFrame (m : Ram) (k : Nat) : Frame Away m (fields m k) :=
  awayWrite (k := k) (off := 12)
    (awayWrite (k := k) (off := 8)
      (awayWrite (k := k) (off := 4)
        (awayWrite (k := k) (off := 0) (.refl _) 0x800#16 (by decide))
        (BitVec.ofNat 16 k) (by decide))
      (BitVec.ofNat 32 (enaRxBufBase + k * 2048)) (by decide))
    0#16 (by decide)

theorem storedFrame (m : Ram) (k : Nat) : Frame Away m (NetRun.rxStored m k k) :=
  awayWrite (k := k) (off := 3) (fieldsFrame m k) (BitVec.ofNat 8 (0x3c + phase k 256)) (by decide)

end Kernel.Proofs.Direct.NicBar.Rx
