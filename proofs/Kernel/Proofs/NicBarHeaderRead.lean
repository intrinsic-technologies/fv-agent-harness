import Kernel.Proofs.NicBarEventConsume
import Kernel.Proofs.NicAdminLoad16

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

abbrev ownerOp := NicAdmin.read8X 0x45 0 (.sib 15 (some 2) 0 (.d8 4))
abbrev groupOp := NicAdmin.read16X 0x45 1 (.sib 15 (some 2) 0 .none)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k h : Nat} {pc : Addr} {o : StepObs} {up : Bool}

omit [Kernel.Proofs.NetworkConfig] in
private theorem headerAddress (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16)) :
    x.cpu.GPR[15] + (x.cpu.GPR[2] <<< 0) = eventDst h := by
  have offset : x.cpu.GPR[2] = BitVec.ofNat 64 (64 * (h%16)) :=
    BitVec.eq_of_toNat_eq (index.trans (addr_nat (n := 64 * (h%16)) (by omega)).symm)
  rw [base,offset,show BitVec.ofNat 64 (64*(h%16)) <<< 0 = BitVec.ofNat 64 (64*(h%16))
    by simp,← BitVec.ofNat_add]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem ownerAddress (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16)) :
    (view x).ea (.sib 15 (some 2) 0 (.d8 4)) 6 = eventDst h + 4 :=
  congrArg (fun p : Addr => p + 4) (headerAddress base index)

omit [Kernel.Proofs.NetworkConfig] in
private theorem groupAddress (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16)) :
    (view x).ea (.sib 15 (some 2) 0 .none) 5 = eventDst h := by
  change x.cpu.GPR[15] + (x.cpu.GPR[2] <<< 0) + 0 = _
  exact (congrArg (fun a : Addr => a+0) (headerAddress base index)).trans (BitVec.add_zero _)

omit [Kernel.Proofs.NetworkConfig] in
theorem eventReadRange (h off n : Nat) (size : off + n ≤ 64) :
    Inside FlowCert.Dma (eventDst h + BitVec.ofNat 64 off) n := by
  rw [← eventAddr.dst]
  have bounds := eventBounds h
  unfold Inside eventAddr
  rw [addr_nat (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro a lo hi
  change 0x1600000 ≤ a.toNat ∧ a.toNat < 0x1a00000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ownerGuardAt (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16)) : ownerOp.guard (view x) := by
  change Inside FlowCert.Dma ((view x).ea (.sib 15 (some 2) 0 (.d8 4)) 6) 1
  rw [ownerAddress base index]
  exact eventReadRange h 4 1 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem groupGuardAt (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16)) : groupOp.guard (view x) := by
  change Inside FlowCert.Dma ((view x).ea (.sib 15 (some 2) 0 .none) 5) 2
  rw [groupAddress base index]
  have range := eventReadRange h 0 2 (by decide)
  rwa [show eventDst h + BitVec.ofNat 64 0 = eventDst h from BitVec.add_zero _] at range

theorem ownerLoad (load : NicAdmin.LoadWitness w e sig pc ownerOp k x y o)
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16)) :
    y.cpu.RIP = (pc+6 : Addr) ∧ y.cpu.GPR = Vector.set x.cpu.GPR 8
      ((ramReadByte x.cpu.external (eventDst h + 4)).toBitVec.setWidth 64) := by
  have low : (eventDst h + 4).toNat + 1 ≤ 2^30 := by
    rw [← ownerAddress base index]
    exact load.guard.1
  let m : Uart.Bus := ⟨x.cpu.external,0,[],[]⟩
  have value : memLoad x.cpu.external (eventDst h + 4) 8 =
      (ramReadByte x.cpu.external (eventDst h + 4)).toBitVec :=
    (BusMemory.load_ram m _ 8 low).symm.trans (BusMemory.load_byte m _ low)
  refine ⟨load.result.pc.trans (congrArg (fun ip : Addr => ip+6) load.ip),?_⟩
  rw [← value,← ownerAddress base index]
  exact load.result.regs

theorem groupLoad (load : NicAdmin.LoadWitness w e sig pc groupOp k x y o)
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16)) :
    y.cpu.RIP = (pc+5 : Addr) ∧ y.cpu.GPR = Vector.set x.cpu.GPR 9
      ((ramReadU16 x.cpu.external (eventDst h)).toBitVec.setWidth 64) := by
  have low : (eventDst h).toNat + 2 ≤ 2^30 := by
    rw [← groupAddress base index]
    exact load.guard.1
  let m : Uart.Bus := ⟨x.cpu.external,0,[],[]⟩
  have value : memLoad x.cpu.external (eventDst h) 16 =
      (ramReadU16 x.cpu.external (eventDst h)).toBitVec :=
    (BusMemory.load_ram m _ 16 low).symm.trans (BusMemory.load_u16 m _ low)
  refine ⟨load.result.pc.trans (congrArg (fun ip : Addr => ip+5) load.ip),?_⟩
  rw [← value,← groupAddress base index]
  exact load.result.regs

theorem EventState.readStep {op : Form} (state : EventState h up x)
    (wit : NicAdmin.LoadWitness w e sig pc op k x y o) :
    ControlRun h up e sig k x (k+1) y := by
  have step := state.quiet wit.edge wit.retired wit.tracked.quiet.2.2 (.refl _)
  exact (ControlRun.start state).next wit.edge step.1

omit [Kernel.Proofs.NetworkConfig] in
theorem loadedNat {n : Nat} (v : BitVec n) (fits : n ≤ 64) :
    (v.setWidth 64).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth_of_le fits]

theorem EventState.sampledOwner (state : EventState h up x)
    (wit : NicAdmin.LoadWitness w e sig pc ownerOp k x y o)
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16))
    (busy : y.cpu.GPR[8].toNat % 2 ≠ h/16%2) :
    h < y.nic.dev.ctrl.produced ∧
      (y.cpu.GPR[8].setWidth 8).toNat =
        (ramReadByte y.cpu.external (eventDst h + 4)).toNat := by
  have regs := (ownerLoad wit base index).2
  have sample : y.cpu.GPR[8].toNat = (ramReadByte x.cpu.external (eventDst h + 4)).toNat := by
    rw [regs,Vector.getElem_set_self]
    exact loadedNat (ramReadByte x.cpu.external (eventDst h + 4)).toBitVec (by decide)
  have used : h < x.nic.dev.ctrl.produced := by
    apply state.ring.owner.mp
    rw [← sample]
    unfold eventPhase
    omega
  have run := state.readStep wit
  refine ⟨(run.slot used).1,?_⟩
  rw [(run.header state used).1,BitVec.toNat_setWidth,sample]
  exact Nat.mod_eq_of_lt (ramReadByte x.cpu.external (eventDst h + 4)).toBitVec.isLt

end Kernel.Proofs.Direct.NicBar
