import Kernel.Proofs.FamilyExecCommitArgs
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {x : View} {i : Fin 16} {m : Ram} {ptr : Addr} {argc total k : Nat}

structure ExecEnvRegs (i : Fin 16) (ptr : Addr) (m : Ram) (total k : Nat) (x : View) : Prop
    extends ExecCounts i ptr m k total x where
  term : x.regs[1] = bump (k+1)

structure ExecEnvLoop (i : Fin 16) (ptr : Addr) (m : Ram) (total k : Nat) (x : View) : Prop
    extends ExecEnvRegs i ptr m total k x where
  pc : x.pc = if k = total then 0x20190d else 0x2018f0

theorem execArgTerm (h : ExecArgEnd i ptr m argc total x) (le : argc ≤ total)
    (bound : total ≤ 32) :
    PhysicalJournal.Cert 4 x (fun y => ExecEnvRegs i ptr m total argc y ∧
      y.pc = if argc = total then 0x20190d else 0x2018e6) := by
  have cell := execVectorCell (k := argc+1) (by omega)
  have scale := execVectorScale (k := argc+1) (by omega)
  have wide := execVecWide (k := argc+1) (by omega)
  have branch : (if condHolds 3 (cmpSpec (BitVec.ofNat 32 argc) (BitVec.ofNat 32 total))
      then 0x20190d#64 else 0x2018e6#64) =
        if argc = total then 0x20190d#64 else 0x2018e6#64 := by
    rw [Direct.PrepParams.cmp_jae,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show total < 2^32 by omega),Nat.mod_eq_of_lt (show argc < 2^32 by omega)]
    simp [show total ≤ argc ↔ argc = total by omega]
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018d4 rfl unchanged rfl)
    with [h.term,execVecNarrow,wide]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018d6 rfl unchanged rfl)
    with [scale]
  · exact cell.inside
  · exact cell.avoid _
  slot_avoid_step (markOther _ _ SlotModel.DwordCompare.ip2018e2 rfl unchanged rfl)
    with [Direct.PrepMap.cmpReg32,h.count,h.sumEq,execVecNarrow]
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip2018e4 rfl unchanged rfl)
    0x20190d 0x2018e6 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply AvoidCert.done
  exact ⟨⟨⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptrEq⟩,cell.store _ h.frame,by simpa using h.count,by simpa using h.sumEq⟩,
    by simpa using h.term⟩,branch⟩

theorem execEnvStart (h : ExecEnvRegs i ptr m total argc x) (pc : x.pc = 0x2018e6)
    (lt : argc < total) (bound : total ≤ 32) :
    PhysicalJournal.Cert 2 x (ExecEnvLoop i ptr m total argc) := by
  have wide := execVecWide (k := total) (by omega)
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018e6 rfl unchanged rfl)
    with [h.sumEq,execVecNarrow,wide]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018e8 rfl unchanged rfl) with [Direct.Form.nop]
  apply AvoidCert.done
  exact ⟨⟨⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptrEq⟩,h.frame,by simpa using h.count,by simp⟩,by simpa using h.term⟩,
    by simp [Nat.ne_of_lt lt]⟩

theorem execEnvStep (lt : k < total) (bound : total ≤ 32)
    (h : ExecEnvLoop i ptr m total k x) :
    PhysicalJournal.Cert 7 x (ExecEnvLoop i ptr m total (k+1)) := by
  have pc : x.pc = 0x2018f0 := by rw [h.pc,ite_eq_right (Nat.ne_of_lt lt)]
  have next : (BitVec.ofNat 32 (k+1) + 1#32).setWidth 64 = bump (k+1+1) := by
    change (BitVec.ofNat 32 (k+1) + BitVec.ofNat 32 1).setWidth 64 = _
    rw [← BitVec.ofNat_add,execVecWide (by omega)]
  have cell := execVectorCell (k := k+1+1) (by omega)
  have src := execVectorScale (k := k) (by omega)
  have dst := execVectorScale (k := k+1+1) (by omega)
  have eq : bump total = bump (k+1) ↔ k+1 = total := by
    rw [bump,bump,addr_eq,addr_nat (by omega),addr_nat (by omega)]
    omega
  have branch : (if condHolds 5 (cmpSpec (bump total) (bump (k+1)))
      then 0x2018f0#64 else 0x20190d#64) =
        if k+1 = total then 0x20190d#64 else 0x2018f0#64 := by
    rw [neq_branch]
    by_cases he : k+1 = total
    · simp [he]
    · simp [mt eq.mp he,he]
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018f0 rfl unchanged rfl)
    with [h.term,execVecNarrow,next]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018f2 rfl unchanged rfl)
    with [h.count,src]
  · exact execOffsetRead (by omega)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018fa rfl unchanged rfl) with [h.ptrEq]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2018fd rfl unchanged rfl) with [dst]
  · exact cell.inside
  · exact cell.avoid _
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201905 rfl unchanged rfl) with [h.count,bump_next]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201908 rfl unchanged rfl) with [h.sumEq]
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip20190b rfl unchanged rfl)
    0x2018f0 0x20190d (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply AvoidCert.done
  exact ⟨⟨⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptrEq⟩,cell.store _ h.frame,by simp,by simpa using h.sumEq⟩,
    by simp⟩,branch⟩

def execEnvCost (argc total : Nat) := 4 + if argc = total then 0 else 2 + 7*(total-argc)

theorem execEnv (h : ExecArgEnd i ptr m argc total x) (le : argc ≤ total)
    (bound : total ≤ 32) :
    PhysicalJournal.Cert (execEnvCost argc total) x (ExecEnvLoop i ptr m total total) := by
  unfold execEnvCost
  refine AvoidCert.bind (execArgTerm h le bound) ?_
  rintro y ⟨regs,ip⟩
  by_cases same : argc = total
  · subst argc
    rw [ite_eq_left rfl] at ip ⊢
    exact .done ⟨regs,by simp [ip]⟩
  rw [ite_eq_right same] at ip ⊢
  refine AvoidCert.bind (execEnvStart regs ip (by omega) bound) ?_
  intro z first
  exact AvoidCert.iterate (i := argc) (limit := total) (cost := 7) (ExecEnvLoop i ptr m total)
    (fun lt st => execEnvStep lt bound st) (total-argc) (by omega) first

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
