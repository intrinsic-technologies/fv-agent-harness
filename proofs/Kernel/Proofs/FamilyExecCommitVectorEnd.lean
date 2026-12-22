import Kernel.Proofs.FamilyExecCommitEnv

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {x : View} {i : Fin 16} {m : Ram} {ptr : Addr} {argc envc total : Nat}

structure ExecVectorEnd (i : Fin 16) (ptr : Addr) (m : Ram) (total : Nat) (x : View) : Prop
    extends ExecVecRegs i ptr x where
  pc : x.pc = 0x20193f
  words : x.regs[1] = bump (total+5)
  frame : Frame ExecStackLocal m x.ram

theorem execVectorNulls (h : ExecEnvLoop i ptr m total total x) (bound : total ≤ 32) :
    PhysicalJournal.Cert 8 x (ExecVectorEnd i ptr m total) := by
  have pc : x.pc = 0x20190d := by simp [h.pc]
  have cell2 := execVectorCell (k := total+2) (by omega)
  have cell3 := execVectorCell (k := total+3) (by omega)
  have cell4 := execVectorCell (k := total+4) (by omega)
  have scale2 := execVectorScale (k := total+2) (by omega)
  have scale3 := execVectorScale (k := total+3) (by omega)
  have scale4 := execVectorScale (k := total+4) (by omega)
  have wide2 := execVecWide (k := total+2) (by omega)
  have wide3 := execVecWide (k := total+3) (by omega)
  have wide4 := execVecWide (k := total+4) (by omega)
  have next2 : bump (total+1) + 1#64 = bump (total+2) := bump_next _
  have next3 : bump (total+1) + 2#64 = bump (total+3) := bump_add _ 2
  have next4 : bump (total+1) + 3#64 = bump (total+4) := bump_add _ 3
  have next5 : (BitVec.ofNat 32 (total+1) + 4#32).setWidth 64 = bump (total+5) := by
    change (BitVec.ofNat 32 (total+1) + BitVec.ofNat 32 4).setWidth 64 = _
    rw [← BitVec.ofNat_add,execVecWide (by omega)]
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20190d rfl unchanged rfl)
    with [Direct.Form.lea32,Direct.PrepMap.lea32,leaSpec,h.term,next2,execVecNarrow,wide2]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201910 rfl unchanged rfl)
    with [Direct.Form.lea32,Direct.PrepMap.lea32,leaSpec,h.term,next3,execVecNarrow,wide3]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201913 rfl unchanged rfl)
    with [execVecNarrow,wide2]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201915 rfl unchanged rfl) with [scale2]
  · exact cell2.inside
  · exact cell2.avoid _
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201921 rfl unchanged rfl)
    with [Direct.Form.lea32,Direct.PrepMap.lea32,leaSpec,h.term,next4,execVecNarrow,wide4]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201924 rfl unchanged rfl) with [scale3]
  · exact cell3.inside
  · exact cell3.avoid _
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201930 rfl unchanged rfl)
    with [Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,
      Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm,Direct.Form.ImmMode.reg,Direct.Form.ImmMode.byte,
      byteRegGpr,h.term,execVecNarrow,next5]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201933 rfl unchanged rfl) with [scale4]
  · exact cell4.inside
  · exact cell4.avoid _
  apply AvoidCert.done
  exact ⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,by simpa using h.ptrEq⟩,
    rfl,by simp,cell4.store _ (cell3.store _ (cell2.store _ h.frame))⟩

def execVectorCost (argc envc : Nat) :=
  execArgCost argc + (execEnvCost argc (argc+envc) + 8)

theorem execVectorEnd (pc : x.pc = 0x201881) (regs : ExecVecRegs i ptr x)
    (a : memLoad x.ram 0x210b10 32 = BitVec.ofNat 32 argc)
    (e : memLoad x.ram 0x210b14 32 = BitVec.ofNat 32 envc) (bound : argc + envc ≤ 32) :
    PhysicalJournal.Cert (execVectorCost argc envc) x (ExecVectorEnd i ptr x.ram (argc+envc)) := by
  unfold execVectorCost
  refine AvoidCert.bind (execArgs pc regs a e bound) ?_
  intro y args
  exact AvoidCert.bind (execEnv args (by omega) bound) fun _ h => execVectorNulls h bound

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
