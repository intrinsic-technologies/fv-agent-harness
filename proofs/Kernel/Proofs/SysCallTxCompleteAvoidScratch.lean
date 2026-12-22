import Kernel.Proofs.SysCallTxCompleteBudget
import Kernel.Proofs.RegistryPCMx
import Kernel.Proofs.LoaderBoundaryAvoid
import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.SysCallTxCompleteEntry

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.NicAdmin.Probe (Budget borrow)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x u y z : View}

theorem avoidScratch (hK : ∀ q, K q → ¬ Window 0x123fec8 0x50 q) (a : Addr)
    (lo : 0x123fec8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff18) (v : Addr) :
    Avoids K (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp k
    exact hK p k (by unfold Window at hp ⊢; omega)

theorem framedA (hK : ∀ q, K q → ¬ Window 0x123fec8 0x50 q)
    (pc : z.pc = 0x2095e0) (sp : z.regs[4] = 0x123ff18) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 8 z (Framed z) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip2095e0 rfl unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact avoidScratch hK _ (by decide) (by decide) _
  slot_avoid_step (mark _ _ ip2095e1 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip2095e4 rfl unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact avoidScratch hK _ (by decide) (by decide) _
  slot_avoid_step (mark _ _ ip2095e6 rfl unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact avoidScratch hK _ (by decide) (by decide) _
  slot_avoid_step (mark _ _ ip2095e8 rfl unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact avoidScratch hK _ (by decide) (by decide) _
  slot_avoid_step (mark _ _ ip2095ea rfl unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact avoidScratch hK _ (by decide) (by decide) _
  slot_avoid_step (mark _ _ ip2095ec rfl unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact avoidScratch hK _ (by decide) (by decide) _
  slot_avoid_step (mark _ _ ip2095ed rfl unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact avoidScratch hK _ (by decide) (by decide) _
  apply AvoidCert.done
  refine ⟨by simp,by simp,by simp,?_,by simp [saved]⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem decidedA (ip : y.pc = 0x209616) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 5 y (fun w =>
      w.pc = (if condHolds 4 (StatusFlags.ofRFLAGS y.flags) =
          (memLoad y.ram 0x62a9e5#64 8 &&& 1 == 0) then 0x209627 else 0x209644) ∧
      (∀ j (hj : j < 32), j ≠ 0 → j ≠ 1 → w.regs[j] = y.regs[j]) ∧ w.ram = y.ram) := by
  have al : Kernel.Proofs.Registry.PC.Avoid.Cert K 1 y (fun v => v.pc = 0x209619 ∧
      v.regs = Vector.set y.regs 0 (mergeGPR 8 (setccSpec (condHolds 4 (StatusFlags.ofRFLAGS y.flags)))
        y.regs[0]) ∧ v.flags = y.flags ∧ v.ram = y.ram) := by
    refine AvoidCert.issue (mark _ _ ip209616 rfl unchanged) ip trivial (fun _ => .nil)
      fun _ => .done ⟨?_,rfl,rfl,rfl⟩
    change y.pc + BitVec.ofNat 64 3 = _
    rw [ip]
    decide
  refine al.bind (k := 4) fun a ha => ?_
  obtain ⟨apc,aregs,aflags,aram⟩ := ha
  have hi : Kernel.Proofs.Registry.PC.Avoid.Cert K 1 a (fun v => v.pc = 0x209620 ∧ v.regs = a.regs ∧
      v.ram = a.ram ∧
      condHolds 4 (StatusFlags.ofRFLAGS v.flags) = (memLoad a.ram 0x62a9e5#64 8 &&& 1 == 0)) := by
    refine AvoidCert.issue (mark _ _ ip209619 rfl unchanged) apc ?_ (fun _ => .nil) fun q => ?_
    · change Inside Inputs (a.pc+7+(0x4213c5#32).signExtend 64) 1
      rw [apc,hiAddr]
      exact hiInside
    change AvoidCert K _ 0 ⟨a.pc+7,a.regs,(testSpec (oracleBit (oracleSkip q.oracle 464))
      (memLoad a.ram (a.pc+7+(0x4213c5#32).signExtend 64) 8) (1 : UInt8).toBitVec).store a.flags,
      a.ram⟩ _
    rw [apc,hiAddr]
    refine .done ⟨(show (0x209619 : Addr) + 7 = 0x209620 by decide),rfl,rfl,?_⟩
    rw [StatusFlags.ofRFLAGS_store]
    rfl
  refine hi.bind (k := 3) fun b hb => ?_
  obtain ⟨bpc,bregs,bram,bz⟩ := hb
  have cl : Kernel.Proofs.Registry.PC.Avoid.Cert K 1 b (fun v => v.pc = 0x209623 ∧
      v.regs = Vector.set b.regs 1 (mergeGPR 8 (setccSpec (condHolds 4 (StatusFlags.ofRFLAGS b.flags)))
        b.regs[1]) ∧ v.flags = b.flags ∧ v.ram = b.ram) := by
    refine AvoidCert.issue (mark _ _ ip209620 rfl unchanged) bpc trivial (fun _ => .nil)
      fun _ => .done ⟨?_,rfl,rfl,rfl⟩
    change b.pc + BitVec.ofNat 64 3 = _
    rw [bpc]
    decide
  refine cl.bind (k := 2) fun c hc => ?_
  obtain ⟨cpc,cregs,_,cram⟩ := hc
  have cj : Kernel.Proofs.Registry.PC.Avoid.Cert K 2 c (fun v =>
      v.pc = (if c.regs[0].setWidth 8 = c.regs[1].setWidth 8 then 0x209627 else 0x209644) ∧
      v.regs = c.regs ∧ v.ram = c.ram) := by
    refine AvoidCert.issue (mark _ _ ip209623 rfl unchanged) cpc trivial (fun _ => .nil)
      fun _ => ?_
    change AvoidCert K _ 1 ⟨c.pc+2,c.regs,(cmpSpec (c.regs[0].setWidth 8)
      (c.regs[1].setWidth 8)).store c.flags,c.ram⟩ _
    rw [cpc]
    refine AvoidCert.jcc (mark _ _ ip209625 rfl unchanged) 0x209644 0x209627 (by decide +kernel)
      rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
    simp only [StatusFlags.ofRFLAGS_store,neq_branch]
    simp
  refine cj.weaken fun w hw => ?_
  obtain ⟨wpc,wregs,wram⟩ := hw
  have r0 : c.regs[0].setWidth 8 = setccSpec (condHolds 4 (StatusFlags.ofRFLAGS y.flags)) := by
    rw [cregs,bregs,aregs]
    simp [X86Proofs.setWidth_mergeGPR8]
  have r1 : c.regs[1].setWidth 8 = setccSpec (memLoad y.ram 0x62a9e5#64 8 &&& 1 == 0) := by
    rw [cregs,bz,aram]
    simp [X86Proofs.setWidth_mergeGPR8]
  refine ⟨?_,?_,?_⟩
  · rw [wpc,r0,r1]
    simp only [setcc_eq]
  · intro j hj n0 n1
    rw [wregs,cregs,bregs,aregs]
    simp [Ne.symm n0,Ne.symm n1]
  · rw [wram,cram,bram,aram]

theorem budgetA (ip : x.pc = 0x20962c) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 5 x (Budget 0x20965d 0x20963e 13 1 x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (mark _ _ ip20962c rfl unchanged) with [UserMap.sub64,Form.sub_value]
  slot_avoid_step (mark _ _ ip20962f rfl unchanged) with [NicAdmin.Probe.budgetSub,Form.sub_value]
  slot_avoid_step (mark _ _ ip209633 rfl unchanged) with [PrepCert.Form.setByte,PrepParams.byteWrite]
  slot_avoid_step (mark _ _ ip209636 rfl unchanged) with [IngressFilter.cmpRax]
  refine AvoidCert.jcc (mark _ _ ip20963c rfl unchanged) 0x20965d 0x20963e (by decide +kernel) rfl
    (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · dsimp only
    split <;> simp
  · simp [show (13 : Fin 32).val = 13 by rfl,PrepParams.low_byte,borrow]
  · simp [show (13 : Fin 32).val = 13 by rfl]
  · intro j hj ne
    change j ∉ [0,1,2,13] at ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.2]

theorem retryA (ip : x.pc = 0x20963e) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 2 x (fun y => (y.pc = 0x209610 ∧ x.regs[1].setWidth 8 = 0 ∨
        y.pc = 0x209642 ∧ x.regs[1].setWidth 8 ≠ 0) ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (mark _ _ ip20963e rfl unchanged) with [Form.test8,Form.legacyByte]
  refine AvoidCert.jcc (mark _ _ ip209640 rfl unchanged) 0x209610 0x209642 (by decide +kernel) rfl
    (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  dsimp only
  split
  · rename_i h
    left
    refine ⟨rfl,?_⟩
    simpa [zf8,byte1] using h
  · rename_i h
    right
    refine ⟨rfl,?_⟩
    simpa [zf8,byte1] using h

theorem jmpOutA (ip : x.pc = 0x209642) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 1 x (fun y => y.pc = 0x20965d ∧ y.regs = x.regs ∧
      y.ram = x.ram) :=
  AvoidCert.jump (mark _ _ ip209642 rfl unchanged) 0x20965d (by decide +kernel) (by decide) ip
    (.done ⟨rfl,rfl,rfl⟩)

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
