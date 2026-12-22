import Kernel.Proofs.NicBarEmptySites
import Kernel.Proofs.NicBarHeaderIndex

namespace Kernel.Proofs.Direct.NicBar.Empty
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
open EntryRestore.Nic.Link (Output scaled_nat)
open LoaderBoundary.Direction (Guard mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

abbrev op := NicAdmin.read8X 0x41 1 (.sib 15 (some 1) 0 (.d8 4))
def copy (r : Regs) := Vector.set r 1 (Header.word r[0])
def slot (r : Regs) := Vector.set (copy r) 1 (Header.narrow (copy r)[1])
def address (r : Regs) := Vector.set (slot r) 1 (EntryRestore.Nic.Link.scaled (slot r)[1])

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k h : Nat} {o : StepObs} {v : View}

theorem address_keep (r : Regs) : KeepsRegs [1] r (address r) := by
  intro j hj ne
  simp at ne
  simp only [address,slot,copy,Vector.getElem_set_ne _ _ (Ne.symm ne)]

theorem address_index (r : Regs) : (address r)[1].toNat = 64 * (r[0].toNat % 16) := by
  have val : (slot r)[1].toNat = r[0].toNat % 16 := by
    have low (a : BitVec 32) : a &&& 15 = (a.setWidth 4).setWidth 32 := by bv_kernel
    simp only [slot,copy,Header.narrow,Header.word,Vector.getElem_set_self,low,BitVec.toNat_setWidth]
    omega
  have small : (slot r)[1].toNat < 16 := by omega
  rw [address,Vector.getElem_set_self,scaled_nat _ small,val]

theorem indexGuard (ip : v.pc = 0x2093e8) :
    Guard 3 v (Output 0x2093f0 (address v.regs) v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite ip2093e8 (by decide) (by decide))
    (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Guard 2 ⟨0x2093ea,copy v.regs,v.flags,v.ram⟩ _
  refine .issue (mark _ _ _ (payloadSite ip2093ea (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun q => ?_
  let a : View := ⟨0x2093ea,copy v.regs,v.flags,v.ram⟩
  let flags := ((PrepMap.and32Imm8 0xe1 15).eval a q).flags
  change Guard 1 ⟨0x2093ed,slot v.regs,flags,v.ram⟩ _
  exact .issue (mark _ _ _ (payloadSite ip2093ed (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil)
      fun _ => .done ⟨rfl,rfl,rfl⟩

private theorem ea (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[1].toNat = 64 * (h%16)) :
    (view x).ea (.sib 15 (some 1) 0 (.d8 4)) 6 = eventDst h + 4 := by
  have offset : x.cpu.GPR[1] = BitVec.ofNat 64 (64 * (h%16)) :=
    BitVec.eq_of_toNat_eq (index.trans (addr_nat (n := 64 * (h%16)) (by omega)).symm)
  change x.cpu.GPR[15] + (x.cpu.GPR[1] <<< 0) + 4 = _
  rw [base,offset,show BitVec.ofNat 64 (64*(h%16)) <<< 0 = BitVec.ofNat 64 (64*(h%16))
    by simp,← BitVec.ofNat_add]
  rfl

theorem loadGuard (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[1].toNat = 64 * (h%16)) : op.guard (view x) := by
  change Inside FlowCert.Dma ((view x).ea (.sib 15 (some 1) 0 (.d8 4)) 6) 1
  rw [ea base index]
  exact eventReadRange h 4 1 (by decide)

variable [Kernel.Proofs.NetworkConfig]

theorem sampleLoad (load : NicAdmin.LoadWitness w e sig 0x2093f0 op k x y o)
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[1].toNat = 64 * (h%16)) :
    y.cpu.RIP = 0x2093f6 ∧ y.cpu.GPR = Vector.set x.cpu.GPR 1
      ((ramReadByte x.cpu.external (eventDst h + 4)).toBitVec.setWidth 64) := by
  have low : (eventDst h + 4).toNat + 1 ≤ 2^30 := by
    rw [← ea base index]
    exact load.guard.1
  let m : Uart.Bus := ⟨x.cpu.external,0,[],[]⟩
  have value : memLoad x.cpu.external (eventDst h + 4) 8 =
      (ramReadByte x.cpu.external (eventDst h + 4)).toBitVec :=
    (BusMemory.load_ram m _ 8 low).symm.trans (BusMemory.load_byte m _ low)
  refine ⟨load.result.pc.trans (congrArg (fun ip : Addr => ip+6) load.ip),?_⟩
  rw [← value,← ea base index]
  exact load.result.regs

end Kernel.Proofs.Direct.NicBar.Empty
