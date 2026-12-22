import Kernel.Proofs.NicBarNetTxStopKept
import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.SysCallTxCompleteLeaf
import Kernel.Proofs.NetRunDestroyCall

namespace Kernel.Proofs.Registry.PC.TxStopJournal
open Direct Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids AvoidCert)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NetRun.Destroy
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.NetRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev kept := Widen Journal.kept
abbrev Cert := Avoid.OtherCert kept

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := PhysicalJournal.above lo hi

leaf_replay Kernel.Proofs.Registry.PC.Journal keeping Kernel.Proofs.Registry.PC.Journal.kept for
  empty Cert.silent Cert.done Cert.bind Cert.weaken

leaf_journal_at Kernel.Proofs.Registry.PC.TxStopJournal Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.beginK
leaf_journal_at Kernel.Proofs.Registry.PC.TxStopJournal Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.sqClearK
leaf_journal_at Kernel.Proofs.Registry.PC.TxStopJournal Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.cqClearK
leaf_journal_at Kernel.Proofs.Registry.PC.TxStopJournal Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.sqResultK
leaf_journal_at Kernel.Proofs.Registry.PC.TxStopJournal Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.stopPushK
leaf_journal_at Kernel.Proofs.Registry.PC.TxStopJournal Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.stopJeK
leaf_journal_at Kernel.Proofs.Registry.PC.TxStopJournal Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.destroyTailK
leaf_journal_at Kernel.Proofs.Registry.PC.TxStopJournal Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.skipTailK
leaf_journal_at Kernel.Proofs.Registry.PC.TxStopJournal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.NetRun.Destroy.finish_call

end Kernel.Proofs.Registry.PC.TxStopJournal

namespace Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Direct.NetRun.Destroy
open Kernel.Proofs.Registry.PC.TxStopJournal (above)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem sqSetupK {x : View} (ip : x.pc = 0x20a05b) (bp : x.regs[5] = 0x123fed0) :
    Kernel.Proofs.Registry.PC.TxStopJournal.Cert 10 x (fun y => y = ⟨0x20a0a6,x.regs,x.flags,prepared .sq 0x123fe90 x.ram⟩) := by
  refine (Kernel.Proofs.Registry.PC.TxStopJournal.sqClearK ip bp).bind (m := 2) ?_
  rintro _ rfl
  slot_avoid_step (markOther _ _ Destroy.ip20a09b rfl unchanged rfl) with [Form.legacyStoreImm8,bp]
  · exact DwordCompare.Area.inside ⟨by decide,by decide⟩
  · exact above (by decide) (by decide)
  slot_avoid_step (markOther _ _ Destroy.ip20a09f rfl unchanged rfl) with [Form.legacyStoreImm32,Direct.Form.legacyStoreImm32,View.ea,bp]
  · exact DwordCompare.Area.inside ⟨by decide,by decide⟩
  · exact above (by decide) (by decide)
  apply AvoidCert.done
  simp only [Destroy.cleared,prepared,patches,List.drop,List.foldr_cons,List.foldr_nil,Patch.write,
    BitVec.reduceAdd]
  rfl

theorem cqSetupK {x : View} (ip : x.pc = 0x20a0c1) (bp : x.regs[5] = 0x123fed0) :
    Kernel.Proofs.Registry.PC.TxStopJournal.Cert 10 x (fun y => y = ⟨0x20a10b,x.regs,x.flags,prepared .cq 0x123fe90 x.ram⟩) := by
  refine (Kernel.Proofs.Registry.PC.TxStopJournal.cqClearK ip bp).bind (m := 2) ?_
  rintro _ rfl
  slot_avoid_step (markOther _ _ Destroy.ip20a101 rfl unchanged rfl) with [Form.legacyStoreImm16,bp]
  · exact DwordCompare.Area.inside ⟨by decide,by decide⟩
  · exact above (by decide) (by decide)
  slot_avoid_step (markOther _ _ Destroy.ip20a107 rfl unchanged rfl) with [Form.legacyStoreImm8,bp]
  · exact DwordCompare.Area.inside ⟨by decide,by decide⟩
  · exact above (by decide) (by decide)
  apply AvoidCert.done
  simp only [Destroy.cleared,prepared,patches,List.drop,List.foldr_cons,List.foldr_nil,Patch.write,
    BitVec.reduceAdd]
  rfl

theorem callSqK {x : View} (ip : x.pc = 0x20a05b) (bp : x.regs[5] = 0x123fed0) (sp : x.regs[4] = 0x123fe50) :
    Kernel.Proofs.Registry.PC.TxStopJournal.Cert 15 x (Destroy.AtAdmin .sq 0x123fe90 x) := by
  have push : x.regs[4] - 8#64 = 0x123fe48 := by rw [sp]; decide
  refine (sqSetupK ip bp).bind (m := 5) ?_
  rintro _ rfl
  slot_avoid_step (markOther _ _ Destroy.ip20a0a6 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ Destroy.ip20a0aa rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ Destroy.ip20a0ae rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ Destroy.ip20a0b3 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ Destroy.ip20a0b8 rfl unchanged rfl) 0x209d70 0x20a0bd
    (by decide) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [push]; exact TxComplete.stack8 (by decide) (by decide)
  · rw [push]; exact above (by decide) (by decide)
  rw [push]
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_,by simp,by simp,?_,rfl⟩
  · simp [bp]
  · simp [bp]
  · intro j hj keep
    simp at keep
    obtain ⟨h₁,h₂,h₄,h₆,h₇⟩ := keep
    simp [Ne.symm h₁,Ne.symm h₂,Ne.symm h₄,Ne.symm h₆,Ne.symm h₇]

theorem callCqK {x : View} (ip : x.pc = 0x20a0c1) (bp : x.regs[5] = 0x123fed0) (sp : x.regs[4] = 0x123fe50) :
    Kernel.Proofs.Registry.PC.TxStopJournal.Cert 15 x (Destroy.AtAdmin .cq 0x123fe90 x) := by
  have push : x.regs[4] - 8#64 = 0x123fe48 := by rw [sp]; decide
  refine (cqSetupK ip bp).bind (m := 5) ?_
  rintro _ rfl
  slot_avoid_step (markOther _ _ Destroy.ip20a10b rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ Destroy.ip20a10f rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ Destroy.ip20a113 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ Destroy.ip20a118 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ Destroy.ip20a11d rfl unchanged rfl) 0x209d70 0x20a122
    (by decide) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [push]; exact TxComplete.stack8 (by decide) (by decide)
  · rw [push]; exact above (by decide) (by decide)
  rw [push]
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_,by simp,by simp,?_,rfl⟩
  · simp [bp]
  · simp [bp]
  · intro j hj keep
    simp at keep
    obtain ⟨h₁,h₂,h₄,h₆,h₇⟩ := keep
    simp [Ne.symm h₁,Ne.symm h₂,Ne.symm h₄,Ne.symm h₆,Ne.symm h₇]

theorem ripK {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {d : BitVec 32} {v : BitVec 8} (site : SlotModel.Site pc (WordCompare.imm8 (.rip d) v))
    (ok : (pc == 0x202310) = false) (other : (pc == 0x205b90) = false)
    (a next : Addr) (value : BitVec 16)
    (hd : pc + 8 + d.signExtend 64 = a) (hf : pc + 8 = next) (hv : v.signExtend 16 = value)
    (ip : x.pc = pc) (safe : Inside Direct.Inputs a 2)
    (cont : Kernel.Proofs.Registry.PC.TxStopJournal.Cert n
      {x with pc := next, flags := (cmpSpec (memLoad x.ram a 16) value).store x.flags} Q) :
    Kernel.Proofs.Registry.PC.TxStopJournal.Cert (n+1) x Q := by
  refine .issue (markOther _ _ site ok unchanged other) ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Direct.Inputs (x.pc + 8 + d.signExtend 64) 2
    rw [ip,hd]; exact safe
  · change Kernel.Proofs.Registry.PC.TxStopJournal.Cert n
      {x with pc := x.pc + 8, flags := (cmpSpec (memLoad x.ram (x.pc + 8 + d.signExtend 64) 16) (v.signExtend 16)).store x.flags} Q
    rw [ip,hd,hf,hv]; exact cont

theorem cmpJ209434 {n : Nat} {Q : View → Prop} {x : View} (ip : x.pc = 0x209434)
    (cont : Kernel.Proofs.Registry.PC.TxStopJournal.Cert n
      {x with pc := 0x20943c, flags := (cmpSpec (memLoad x.ram 0x62a9e0 16) 11).store x.flags} Q) :
    Kernel.Proofs.Registry.PC.TxStopJournal.Cert (n+1) x Q :=
  ripK SlotModel.NetRun.StopKept.ip209434 rfl rfl 0x62a9e0 0x20943c 11 (by decide +kernel) rfl rfl ip (by direct_bounds) cont

theorem branchK {y : View} {r : Regs} (pc : y.pc = 0x209434) (sp : y.regs[4] = 0x123fec0)
    (h : NetRun.Stop.RunSaved r y.ram) :
    Kernel.Proofs.Registry.PC.TxStopJournal.Cert 6 y (fun z =>
      (memLoad y.ram 0x62a9e0 16 = 11 ∧ NetRun.Stop.Popped r 0x20a050 0x123fed8 y z) ∨
      (memLoad y.ram 0x62a9e0 16 ≠ 11 ∧ NetRun.Stop.Popped r 0x209667 0x123fee0 y z)) := by
  refine cmpJ209434 pc ?_
  refine AvoidCert.jcc (markOther _ _ SlotModel.NetRun.StopKept.ip20943c rfl unchanged rfl) 0x20947b 0x20943e
    (by decide +kernel) (by decide) (by decide) rfl ?_
  have cond5 : ∀ f : StatusFlags, condHolds (5#4) f = !f.ZF := fun f => by cases f; rfl
  by_cases eq : memLoad y.ram 0x62a9e0 16 = 11
  · refine AvoidCert.weaken (Kernel.Proofs.Registry.PC.TxStopJournal.destroyTailK ?dpc ?dsp ?dsv)
      (fun _ p => Or.inl ⟨eq,p.pc,p.sp,p.bx,p.bp,p.ram⟩)
    case dpc =>
      simp [StatusFlags.ofRFLAGS_store,cond5,cmpSpec_ZF]
      exact eq
    case dsp => exact sp
    case dsv => exact h
  · refine AvoidCert.weaken (Kernel.Proofs.Registry.PC.TxStopJournal.skipTailK ?spc ?ssp ?ssv)
      (fun _ p => Or.inr ⟨eq,p.pc,p.sp,p.bx,p.bp,p.ram⟩)
    case spc =>
      simp [StatusFlags.ofRFLAGS_store,cond5,cmpSpec_ZF]
      exact eq
    case ssp => exact sp
    case ssv => exact h

theorem eioK {x : View} (ip : x.pc = 0x209667) (sp : x.regs[4] = 0x123fee0)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Kernel.Proofs.Registry.PC.TxStopJournal.Cert 10 x (fun z => ∃ y, TxComplete.Epi y z ∧
      y.regs[3] = 0xfffffffffffffffb ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ TxComplete.ip209667 rfl unchanged rfl) with []
  refine AvoidCert.weaken (TxComplete.Leaf.epilogueA (K := Kernel.Proofs.Registry.PC.TxStopJournal.kept)
    rfl ?esp ?eret) ?epost
  case esp => simp [sp]
  case eret => exact ret
  case epost => exact fun _ e => ⟨_,e,by simp,rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf
