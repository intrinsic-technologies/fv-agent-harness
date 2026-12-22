import Kernel.Proofs.VisitTxFilterCarry
import Kernel.Proofs.VisitTxFilterBranch
import Kernel.Proofs.IngressRunLengths
import Kernel.Proofs.VisitTxFilterSites

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Direct.IngressFilter (Word carry shr_value)

variable {w : InitialWorld} {x : View} {v : Word}

def foldCost (v : Word) : Nat := 2 + 6 * rounds v

theorem abovePc (v : Word) (loop stop : Addr) :
    (if condHolds 7 (cmpSpec ((v &&& 0xffff#32) + (v >>> 16)) 0xffff) then loop else stop) =
      if 65535 < (carry v).toNat then loop else stop := by
  rw [BitVec.add_comm]
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [Direct.PrepParams.cmp_ja,decide_eq_true_eq] <;> rfl

theorem belowPc (v : Word) (stop loop : Addr) :
    (if condHolds 2 (cmpSpec v 65536) then stop else loop) =
      if v.toNat < 65536 then stop else loop := by
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [Direct.PrepParams.cmp_jb,decide_eq_true_eq] <;> rfl

theorem foldRun {acc : View → Word} {loop stop : Addr} {rs : List Nat}
    (start : Run w 2 x (fun y =>
      y.pc = (if v.toNat < 65536 then stop else loop) ∧ acc y = v ∧
      KeepsRegs rs x.regs y.regs ∧ y.ram = x.ram))
    (body : ∀ (y : View) (u : Word), y.pc = loop → acc y = u → Run w 6 y (fun z =>
      z.pc = (if 65535 < (carry u).toNat then loop else stop) ∧ acc z = carry u ∧
      KeepsRegs rs y.regs z.regs ∧ z.ram = y.ram)) :
    Run w (foldCost v) x (fun y =>
      y.pc = stop ∧ acc y = carry (carry v) ∧
      KeepsRegs rs x.regs y.regs ∧ y.ram = x.ram) := by
  unfold foldCost rounds
  refine start.bind ?_
  rintro a ⟨pa,va,ka,ma⟩
  by_cases short : v.toNat < 65536
  · rw [ite_eq_left short] at pa ⊢
    rw [carryShort v short,carryShort v short]
    exact .done ⟨pa,va,ka,ma⟩
  rw [ite_eq_right short] at pa ⊢
  by_cases again : 65535 < (carry v).toNat
  · rw [ite_eq_left again]
    refine (body a v pa va).bind (k := 6) ?_
    rintro b ⟨pb,vb,kb,mb⟩
    rw [ite_eq_left again] at pb
    refine (body b (carry v) pb vb).weaken ?_
    rintro c ⟨pc,vc,kc,mc⟩
    have bound := carryBound v
    rw [ite_eq_right (by omega : ¬ 65535 < (carry (carry v)).toNat)] at pc
    exact ⟨pc,vc,(ka.trans kb).trans kc,mc.trans (mb.trans ma)⟩
  · rw [ite_eq_right again]
    refine (body a v pa va).weaken ?_
    rintro b ⟨pb,vb,kb,mb⟩
    rw [ite_eq_right again] at pb
    rw [carryShort (carry v) (by omega)]
    exact ⟨pb,vb,ka.trans kb,mb.trans ma⟩

theorem ipFoldStep (ip : x.pc = 0x2066b0) (sum : x.regs[0].setWidth 32 = v) :
    Run w 6 x (fun y =>
      y.pc = (if 65535 < (carry v).toNat then 0x2066b0 else 0x2066c4) ∧
      y.regs[0].setWidth 32 = carry v ∧ KeepsRegs [0,11] x.regs y.regs ∧ y.ram = x.ram) := by
  have low : (x.regs[0].setWidth 16).setWidth 32 = v &&& 0xffff#32 := by
    rw [← sum,← lowWord,BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32)]
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip2066b0 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066b3 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066b7 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066ba rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066bd rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip2066c2 0x2066b0 0x2066c4 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.UserAlloc.shr32X,Direct.ProcRecovery.movzx16,
      Direct.PrepMap.add32X,Direct.Form.cmp3D,Direct.PrepPci.cmpEax,
      StatusFlags.ofRFLAGS_store,shr_value,BitVec.setWidth_setWidth_of_le,low,sum]
    rw [Direct.IngressFilter.narrow16]
    exact abovePc v _ _
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.UserAlloc.shr32X,Direct.ProcRecovery.movzx16,
      Direct.PrepMap.add32X,Direct.Form.cmp3D,Direct.PrepPci.cmpEax,
      shr_value,BitVec.setWidth_setWidth_of_le,low,sum]
    rw [Direct.IngressFilter.narrow16]
    exact BitVec.add_comm (v &&& 0xffff#32) (v >>> 16)
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepCert.Form.move32X,Direct.UserAlloc.shr32X,Direct.ProcRecovery.movzx16,
      Direct.PrepMap.add32X,Direct.Form.cmp3D,Direct.PrepPci.cmpEax,Ne.symm ne.1,Ne.symm ne.2]

theorem ipFold (ip : x.pc = 0x2066a9) (sum : x.regs[0].setWidth 32 = v) :
    Run w (foldCost v) x (fun y =>
      y.pc = 0x2066c4 ∧ y.regs[0].setWidth 32 = carry (carry v) ∧
      KeepsRegs [0,11] x.regs y.regs ∧ y.ram = x.ram) := by
  refine foldRun (acc := fun z => z.regs[0].setWidth 32) (loop := 0x2066b0)
    ?_ (fun _ _ => ipFoldStep)
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip2066a9 rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip2066ae 0x2066c4 0x2066b0 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,.refl _ _,rfl⟩)
  · direct_regs [Direct.Form.cmp3D,Direct.PrepPci.cmpEax,StatusFlags.ofRFLAGS_store,sum]
    exact belowPc v _ _
  · exact sum

theorem tcpFoldStep (ip : x.pc = 0x206770) (sum : x.regs[1].setWidth 32 = v) :
    Run w 6 x (fun y =>
      y.pc = (if 65535 < (carry v).toNat then 0x206770 else 0x206782) ∧
      y.regs[1].setWidth 32 = carry v ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  have low : (x.regs[1].setWidth 16).setWidth 32 = v &&& 0xffff#32 := by
    rw [← sum,← lowWord,BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32)]
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip206770 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206772 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206775 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206778 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip20677a rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip206780 0x206770 0x206782 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · direct_regs [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,
      Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,Direct.PrepMap.cmpImm32,
      StatusFlags.ofRFLAGS_store,shr_value,BitVec.setWidth_setWidth_of_le,low,sum]
    rw [Direct.IngressFilter.narrow16]
    exact abovePc v _ _
  · direct_regs [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,
      Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,Direct.PrepMap.cmpImm32,
      shr_value,BitVec.setWidth_setWidth_of_le,low,sum]
    rw [Direct.IngressFilter.narrow16]
    exact BitVec.add_comm (v &&& 0xffff#32) (v >>> 16)
  · intro j hj ne
    simp at ne
    direct_regs [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,
      Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,Direct.PrepMap.cmpImm32,Ne.symm ne.1,Ne.symm ne.2]

theorem tcpFold (ip : x.pc = 0x206768) (sum : x.regs[1].setWidth 32 = v) :
    Run w (foldCost v) x (fun y =>
      y.pc = 0x206782 ∧ y.regs[1].setWidth 32 = carry (carry v) ∧
      KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  refine foldRun (acc := fun z => z.regs[1].setWidth 32) (loop := 0x206770)
    ?_ (fun _ _ => tcpFoldStep)
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip206768 rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip20676e 0x206782 0x206770 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,.refl _ _,rfl⟩)
  · direct_regs [Direct.PrepMap.cmpImm32,StatusFlags.ofRFLAGS_store,sum]
    exact belowPc v _ _
  · exact sum

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
