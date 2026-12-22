import Kernel.Proofs.VisitTxSendQueue
import Kernel.Proofs.SysCallTxCompleteLeaf

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Returns
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Layout
open Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Direct.SlotModel.DwordCompare
open Direct.SlotModel.NetRun.Send
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option pp.structureInstances false

variable {a ret : Addr} {x y z : View} {r : Regs} {v : Addr}

abbrev Code := Direct.NetRun.DenialVisit.LeafCert Direct.Inputs

theorem txExit (pc : x.pc = 0x2095b8) (sp : x.regs[4] = a) (area : Area a 32)
    (target : ret.toNat < 2^30) (h : TxSaved r a ret x.ram) :
    Code 4 x (TxRestored r (a+32) ret x) := by
  have src := area.inside.mono (fun _ => Workspace.input)
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip2095b8 rfl unchanged rfl) with [sp]
  slot_avoid_step (markOther _ _ ip2095bc rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 8 8 (by decide)
  slot_avoid_step (markOther _ _ ip2095bd rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 16 8 (by decide)
  refine AvoidCert.retTo (markOther _ _ ip2095be rfl unchanged rfl) ret target rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact src.sub 24 8 (by decide)
  · exact h.fetch
  apply AvoidCert.done
  refine ⟨rfl,by simp [BitVec.add_assoc],?_,?_,by simp,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.bp
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem txTail (pc : x.pc = 0x2095a0) (sp : x.regs[4] = a) (area : Area a 32)
    (h : TxSaved r a ret x.ram) : Code 4 x (TxRestored r (a+24) 0x2095e0 x) := by
  have src := area.inside.mono (fun _ => Workspace.input)
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip2095a0 rfl unchanged rfl) with [sp]
  slot_avoid_step (markOther _ _ ip2095a4 rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 8 8 (by decide)
  slot_avoid_step (markOther _ _ ip2095a5 rfl unchanged rfl) with [BitVec.add_assoc]
  · exact src.sub 16 8 (by decide)
  refine AvoidCert.jump (markOther _ _ ip2095a6 rfl unchanged rfl) 0x2095e0 (by decide +kernel) (by decide) rfl (.done ?_)
  refine ⟨rfl,by simp,?_,?_,by simp,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.bp
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem leave (ip : y.pc = 0x2095b8) (sp : y.regs[4] = 0x123ff00)
    (saved : TxSaved x.regs 0x123ff00 0x200cae y.ram)
    (idx : y.regs[15] = x.regs[15]) (ax : y.regs[0] = v) :
    Code 4 y (fun z => Exit x v z ∧ z.ram = y.ram) := by
  refine (Returns.txExit ip sp txArea (by decide) saved).weaken ?_
  intro z ret
  exact ⟨⟨ret.pc,ret.sp,ret.bx,ret.bp,(ret.keep 15 (by decide) (by decide)).trans idx,
    ret.value.trans ax⟩,ret.ram⟩

theorem filterDenied (h : Caller x y) (ip : y.pc = 0x2095bf) :
    Code 6 y (fun z => Exit x 0xfffffffffffffff3 z ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ ip2095bf rfl unchanged rfl) with []
  refine AvoidCert.jump (markOther _ _ ip2095c6 rfl unchanged rfl) 0x2095b8 (by decide +kernel) (by decide) rfl ?_
  exact Returns.leave (x := x) rfl (by simpa using h.sp) h.saved (by simpa using h.idx) (by simp)

theorem budgetDenied (h : Caller x y) (ip : y.pc = 0x2095c8) :
    Code 6 y (fun z => Exit x 0xffffffffffffffe4 z ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ ip2095c8 rfl unchanged rfl) with []
  refine AvoidCert.jump (markOther _ _ ip2095cf rfl unchanged rfl) 0x2095b8 (by decide +kernel) (by decide) rfl ?_
  exact Returns.leave (x := x) rfl (by simpa using h.sp) h.saved (by simpa using h.idx) (by simp)

theorem budgetBranch (ip : y.pc = 0x209534) :
    Code 2 y (fun z => z.pc = (if y.regs[0] = 0 then 0x2095c8 else 0x20953d) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ ip209534 rfl unchanged rfl) with []
  refine AvoidCert.jcc32 (markOther _ _ ip209537 rfl unchanged rfl) 0x2095c8 0x20953d (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rw [Direct.Form.test_equal]
  simp

theorem exhausted (h : Caller x y) (ip : y.pc = 0x209534) (empty : y.regs[0] = 0) :
    Code 8 y (fun z => Exit x 0xffffffffffffffe4 z ∧ z.ram = y.ram) := by
  refine (Returns.budgetBranch ip).bind (k := 6) ?_
  rintro z ⟨pc,regs,mem⟩
  exact (Returns.budgetDenied (h.same regs mem) (pc.trans (ite_eq_left empty))).weaken
    fun _ ret => ⟨ret.1,ret.2.trans mem⟩

theorem toComplete (ip : y.pc = 0x20959d) (h : Caller x y) :
    Code 5 y (Complete x y) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ ip20959d rfl unchanged rfl) with []
  let a : View := ⟨0x2095a0,Vector.set y.regs 7 y.regs[3],y.flags,y.ram⟩
  refine (Returns.txTail (x := a) rfl ?_ txArea h.saved).weaken ?_
  · simpa [a] using h.sp
  intro z t
  refine ⟨t.pc,t.sp,?_,t.bx,t.bp,?_,?_,t.ram⟩
  · exact (t.keep 7 (by decide) (by decide)).trans (by simpa [a] using h.bx)
  · exact (t.keep 15 (by decide) (by decide)).trans (by simpa [a] using h.idx)
  · rw [t.ram]
    exact h.saved.fetch

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Returns
