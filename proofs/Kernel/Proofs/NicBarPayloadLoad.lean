import Kernel.Proofs.NicBarPayload
import Kernel.Proofs.NicAdminLoadSites
import Kernel.Proofs.NicAdminLoadPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
open EntryRestore.Nic.Link (bit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k p : Nat} {pc store join : Addr} {o : StepObs}

theorem PayloadStore.frame (out : PayloadStore w e sig store join i x j y) :
    Frame (fun a => Resume.StableByte w a ∧ ¬ Window 0x123ffa4 4 a)
      x.cpu.external y.cpu.external := by
  refine Frame.trans ?_ (out.stable.mono fun _ h => h.1)
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp.2 ⟨lo,hi⟩

abbrev payloadOp := NicAdmin.load32X 0x41 2 (.sib 15 (some 7) 0 (.d8 0x10))

omit [Kernel.Proofs.NetworkConfig] in
private theorem payloadAddress (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[7].toNat = 64 * (p%16)) :
    (view x).ea (.sib 15 (some 7) 0 (.d8 0x10)) 5 = eventDst p + 16 := by
  have offset : x.cpu.GPR[7] = BitVec.ofNat 64 (64 * (p%16)) := by
    exact BitVec.eq_of_toNat_eq (index.trans (addr_nat (n := 64 * (p%16)) (by omega)).symm)
  change x.cpu.GPR[15] + (x.cpu.GPR[7] <<< 0) + 16 = _
  rw [base,offset,show BitVec.ofNat 64 (64*(p%16)) <<< 0 = BitVec.ofNat 64 (64*(p%16))
    by simp,← BitVec.ofNat_add]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem payloadGuardAt (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[7].toNat = 64 * (p%16)) : payloadOp.guard (view x) := by
  change Inside FlowCert.Dma ((view x).ea (.sib 15 (some 7) 0 (.d8 0x10)) 5) 4
  rw [payloadAddress base index,← show BitVec.ofNat 64 16 = 16 by rfl,← eventAddr.dst]
  have bounds := eventBounds p
  unfold Inside eventAddr
  rw [addr_nat (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro a lo hi
  change 0x1600000 ≤ a.toNat ∧ a.toNat < 0x1a00000
  omega

theorem payloadLoad (load : NicAdmin.LoadWitness w e sig pc payloadOp k x z o)
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[7].toNat = 64 * (p%16)) :
    z.cpu.RIP = (pc + 5 : Addr) ∧
    z.cpu.GPR = Vector.set x.cpu.GPR 2
      ((ramReadU32 x.cpu.external (eventDst p + 16)).toBitVec.setWidth 64) := by
  have low : (eventDst p + 16).toNat + 4 ≤ 2^30 := by
    rw [← payloadAddress base index]
    exact load.guard.1
  let m : Uart.Bus := ⟨x.cpu.external,0,[],[]⟩
  have word : memLoad x.cpu.external (eventDst p + 16) 32 =
      (ramReadU32 x.cpu.external (eventDst p + 16)).toBitVec :=
    (BusMemory.load_ram m _ 32 low).symm.trans (BusMemory.load_dword m _ low)
  refine ⟨load.result.pc.trans (congrArg (fun ip : Addr => ip+5) load.ip),?_⟩
  rw [← word,← payloadAddress base index]
  exact load.result.regs

theorem payloadBit (load : NicAdmin.LoadWitness w e sig pc payloadOp k x z o)
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[7].toNat = 64 * (p%16)) :
    bit z.cpu.GPR = (ramReadU32 x.cpu.external (eventDst p + 16) &&& 1).toBitVec := by
  rw [bit,(payloadLoad load base index).2,Vector.getElem_set_self,UInt32.toBitVec_and]
  have low (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  rw [low]
  rfl

theorem payloadSource (load : NicAdmin.LoadWitness w e sig pc payloadOp k x z o)
    (out : PayloadStore w e sig (pc+5) (pc+11) (k+1) z j y)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) i k)
    (site : (pc = 0x209256 ∧ x.cpu.GPR[3].toNat = p) ∨
      (pc = 0x20939e ∧ x.cpu.GPR[0].toNat = p))
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[7].toNat = 64 * (p%16))
    (used : p < x.nic.dev.ctrl.produced) (room : x.nic.dev.ctrl.produced ≤ p+16)
    (group : ramReadU16 x.cpu.external (eventDst p) = 0)
    (flags : ramReadByte x.cpu.external (eventDst p + 4) = (eventPhase p).toUInt8)
    (up : bit z.cpu.GPR = 1) :
    ∃ u t, i ≤ u ∧ u < k ∧ k < t ∧ j = t+1 ∧
      LinkThrough (traceWith e sig b) (obsWith e sig b) i u p (p+1) ∧
      Consumed (traceWith e sig b) t p := by
  have word : ramReadU32 x.cpu.external (eventDst p + 16) &&& 1 = 1 :=
    UInt32.toBitVec_inj.mp ((payloadBit load base index).symm.trans up)
  obtain ⟨covered,atZ,_⟩ := load.edge.actual actual cov
  have regs := (payloadLoad load base index).2
  obtain ⟨t,lt,after,consumed⟩ := out.consumed (p := p) atZ covered (by
    rcases site with ⟨rfl,count⟩|⟨rfl,count⟩
    · exact .inl ⟨rfl,rfl,by simp [regs,count]⟩
    · exact .inr ⟨rfl,rfl,by simp [regs,count]⟩) (by simp [regs,base]) (by simp [regs,index]) up
  subst x
  obtain ⟨u,lo,hi,event⟩ := history.up used room group flags word
  exact ⟨u,t,lo,hi,Nat.lt_of_succ_lt lt,after,event.start lo,consumed⟩

end Kernel.Proofs.Direct.NicBar
