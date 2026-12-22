import Kernel.Proofs.NicBarNetTxStop
import Kernel.Proofs.SysCallTxCompleteAvoidScratch
import Kernel.Proofs.SysCallTxCompleteAvoidCompletion
import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.WordCompareSlot
import Kernel.Proofs.NetRunDestroyClear
import Kernel.Proofs.NetRunDestroyEntry

namespace Kernel.Proofs.Direct.SlotModel.NetRun.StopKept
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Registry.PC.Journal (above)
open Kernel.Proofs.Direct.NetRun.Destroy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View}

theorem beginK (ip : x.pc = 0x20a050) (sp : x.regs[4] = 0x123fed8) :
    Kernel.Proofs.Registry.PC.Journal.Cert 3 x (fun y => y.pc = 0x20a05b ∧
      y.regs[4] = 0x123fe50 ∧ y.regs[5] = 0x123fed0 ∧
      y.ram = memStore x.ram 0x123fed0 x.regs[5]) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (mark _ _ Destroy.ip20a050 rfl unchanged) with [sp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a051 rfl unchanged) with []
  slot_avoid_step (mark _ _ Destroy.ip20a054 rfl unchanged) with [Direct.Form.subImm32]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_⟩ <;> simp <;> decide

theorem sqClearK (ip : x.pc = 0x20a05b) (bp : x.regs[5] = 0x123fed0) :
    Kernel.Proofs.Registry.PC.Journal.Cert 8 x
      (fun y => y = ⟨0x20a09b,x.regs,x.flags,Destroy.cleared .sq 0x123fe90 x.ram⟩) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (mark _ _ Destroy.ip20a05b rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a063 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a06b rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a073 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a07b rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a083 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a08b rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a093 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  apply AvoidCert.done
  simp only [Destroy.cleared,patches,List.drop,List.foldr_cons,List.foldr_nil,Patch.write,BitVec.reduceAdd]
  rfl

theorem cqClearK (ip : x.pc = 0x20a0c1) (bp : x.regs[5] = 0x123fed0) :
    Kernel.Proofs.Registry.PC.Journal.Cert 8 x
      (fun y => y = ⟨0x20a101,x.regs,x.flags,Destroy.cleared .cq 0x123fe90 x.ram⟩) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (mark _ _ Destroy.ip20a0c1 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a0c9 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a0d1 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a0d9 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a0e1 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a0e9 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a0f1 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ Destroy.ip20a0f9 rfl unchanged) with [bp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  apply AvoidCert.done
  simp only [Destroy.cleared,patches,List.drop,List.foldr_cons,List.foldr_nil,Patch.write,BitVec.reduceAdd]
  rfl

theorem ip20a0bd : Site 0x20a0bd (PrepMap.test32 0xc0) :=
  ⟨SlotModel.PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20a0bf : Site 0x20a0bf (Form.jcc 4 0x61) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

private theorem zeroTestK (af : Bool) (a : BitVec 32) :
    condHolds 4 (testSpec af a a) = true ↔ a = 0 := by
  change (a &&& a == 0) = true ↔ _
  rw [BitVec.and_self]
  simp

theorem sqResultK (pc : x.pc = 0x20a0bd) :
    Kernel.Proofs.Registry.PC.Journal.Cert 2 x (fun y =>
      y.pc = (if x.regs[0].setWidth 32 = 0 then 0x20a122 else 0x20a0c1) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.issue (mark _ _ ip20a0bd rfl unchanged) rfl trivial (fun _ => .nil)
    (fun q => ?_)
  change AvoidCert _ _ 1 ⟨0x20a0bf,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine AvoidCert.jcc (mark _ _ ip20a0bf rfl unchanged) 0x20a122 0x20a0c1 (by decide +kernel)
    (by decide) (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,zeroTestK]

theorem eioK (ip : x.pc = 0x209667) (sp : x.regs[4] = 0x123fee0)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Kernel.Proofs.Registry.PC.Journal.Cert 10 x (fun z => ∃ y, TxComplete.Epi y z ∧
      y.regs[3] = 0xfffffffffffffffb ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (mark _ _ TxComplete.ip209667 rfl unchanged) with []
  refine AvoidCert.weaken (TxComplete.epilogueA (K := Kernel.Proofs.Registry.PC.Journal.kept) rfl ?esp ?eret) ?epost
  case esp => simp [sp]
  case eret => exact ret
  case epost => exact fun _ e => ⟨_,e,by simp,rfl⟩

theorem ip209420 : Site 0x209420 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209421 : Site 0x209421 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209424 : Site 0x209424 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209425 : Site 0x209425 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem stopPushK (pc : x.pc = 0x209420) (sp : x.regs[4] = 0x123fed8) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 x (fun y => y.pc = 0x209426 ∧
      y.regs[4] = 0x123fec0 ∧ y.regs[5] = 0x123fed0 ∧ y.regs[3] = x.regs[3] ∧
      y.regs[7] = x.regs[7] ∧ y.ram = NetRun.Stop.runStack x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip209420 rfl unchanged) with [sp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip209421 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip209424 rfl unchanged) with [sp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip209425 rfl unchanged) with [sp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [NetRun.Stop.runStack]

theorem ip209430 : Site 0x209430 (PrepMap.test32 0xff) :=
  ⟨SlotModel.PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209432 : Site 0x209432 (Form.jcc 4 0x15) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209434 : Site 0x209434 (WordCompare.imm8 (.rip 0x4215a4) 11) :=
  ⟨SlotModel.WordCompare.imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.WordCompare.imm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem stopJeK (pc : x.pc = 0x209430) (arg : x.regs[7] = 1) :
    Kernel.Proofs.Registry.PC.Journal.Cert 2 x (fun y => y.pc = 0x209434 ∧ y.regs = x.regs ∧
      y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.issue (mark _ _ ip209430 rfl unchanged) rfl trivial (fun _ => .nil)
    (fun q => ?_)
  change AvoidCert _ _ 1 ⟨0x209432,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[7].setWidth 32) (x.regs[7].setWidth 32)).store x.flags,x.ram⟩ _
  have hz : condHolds 4 (testSpec (oracleBit q.oracle)
      (x.regs[7].setWidth 32) (x.regs[7].setWidth 32)) = false := by
    change (x.regs[7].setWidth 32 &&& x.regs[7].setWidth 32 == 0) = false
    rw [arg]
    decide
  refine AvoidCert.jcc (mark _ _ ip209432 rfl unchanged) 0x209449 0x209434 (by decide +kernel)
    (by decide) (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,hz]
  rfl

theorem ip20943c : Site 0x20943c (Form.jcc 5 0x3d) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20943e : Site 0x20943e (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,Form.add8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209442 : Site 0x209442 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209443 : Site 0x209443 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209444 : Site 0x209444 (Form.jmp32 0xc07) :=
  ⟨Form.jmp32_ok _,Form.jmp32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20947b : Site 0x20947b (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,Form.add8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20947f : Site 0x20947f (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209480 : Site 0x209480 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209481 : Site 0x209481 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

variable {y : View} {r : Regs}

theorem destroyTailK (pc : y.pc = 0x20943e) (sp : y.regs[4] = 0x123fec0)
    (h : NetRun.Stop.RunSaved r y.ram) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 y (NetRun.Stop.Popped r 0x20a050 0x123fed8 y) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip20943e rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip209442 rfl unchanged) with [sp]
  · exact (TxComplete.stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip209443 rfl unchanged) with [sp]
  · exact (TxComplete.stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jump (mark _ _ ip209444 rfl unchanged) 0x20a050 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  all_goals try simp
  · exact h.bx
  · exact h.bp

theorem skipTailK (pc : y.pc = 0x20947b) (sp : y.regs[4] = 0x123fec0)
    (h : NetRun.Stop.RunSaved r y.ram) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 y (NetRun.Stop.Popped r 0x209667 0x123fee0 y) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip20947b rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip20947f rfl unchanged) with [sp]
  · exact (TxComplete.stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip209480 rfl unchanged) with [sp]
  · exact (TxComplete.stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.retTo (mark _ _ ip209481 rfl unchanged) 0x209667 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact (TxComplete.stack8 (by decide) (by decide)).mono fun _ => Workspace.input
  · exact h.ret
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  all_goals try simp
  · exact h.bx
  · exact h.bp

end Kernel.Proofs.Direct.SlotModel.NetRun.StopKept

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.NetRun.Destroy.finish_call
end Kernel.Proofs.Registry.PC.Journal
