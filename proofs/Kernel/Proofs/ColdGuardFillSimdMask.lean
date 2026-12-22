import Kernel.Proofs.ColdGuardFillSimdPair
import X86Proofs.Instructions.Movmsk.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open Fx (Action Sets Uniform)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

theorem write32 (r : BitVec 5) (v : BitVec 32) :
    Uniform (Write_GPR (size := 32) r v) := by
  intro s h
  refine ⟨_,_,.done () (t := {s with GPR := Vector.set s.GPR (gprIndex r) (v.setWidth 64)})
    ⟨rfl,rfl,.refl _,id⟩,?_⟩
  intro z
  exact writeGPR32_run (Fx.overlay s z) r v (h.mode.of_cs_lma_eq rfl rfl)

def signMask : Pair :=
  ⟨Instructions.PMOVMSKB_GPR32_MMXq,Instructions.PMOVMSKB_GPR32_XMMdq⟩

theorem signMask_mm (ip : Addr) (c : Instruction_Context) (reg rm : BitVec 3) :
    Sets ip (signMask.mm ip c reg rm) := by
  change Sets ip (Instructions.PMOVMSKB_GPR32_MMXq ip c reg rm)
  unfold Instructions.PMOVMSKB_GPR32_MMXq
  refine (Uniform.readMMX rm).thenSets (fun v => ?_)
  iterate 4 apply reject
  apply cr0
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  apply Sets.setTOP
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.lift (movmsk_mmx_operation (Runtime.BitSlice.get v 0 64))).bind (fun w => ?_)
  exact (write32 (dest c reg) w).bind (fun _ => Uniform.tagZero)

theorem signMask_xx {s : BusCpu} {c : Instruction_Context} (legacy : Prefix.Legacy s c)
    (ip : Addr) (reg rm : BitVec 3) : Sets ip (signMask.xx ip c 3 reg rm) := by
  change Sets ip (Instructions.PMOVMSKB_GPR32_XMMdq ip c 3 reg rm)
  unfold Instructions.PMOVMSKB_GPR32_XMMdq
  refine (Uniform.lift (calculateRM_run_of_mod3 rm c legacy.1.1.2.2.2.1)).thenSets (fun r => ?_)
  refine (Uniform.readXMM r 128 (by decide) (by decide)).thenSets (fun v => ?_)
  iterate 3 apply reject
  apply cr4
  apply cr0
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  exact (Uniform.lift (movmsk_operation 8 (by decide) v)).bind (write32 (dest c reg))

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr}
  {c : Instruction_Context} {n j : Nat} {keep : Bool}

theorem d7 : Dispatch 0xd7 (getMod (signMask.select false)) :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeD7 s t ip c hr hm fetch

theorem replayD7 (op : Opcode i s true c ip 0xd7 n j keep) (d : DecoderState inst i s) :
    PathReplay i s := by
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  rcases signMask.selected false d7 op d with done | ⟨k,reg,rm,mm|xx⟩
  · exact done
  · exact (signMask_mm _ c reg rm).replay op d next k mm
  · exact (signMask_xx op.legacy _ reg rm).replay op d next k xx

end Kernel.Proofs.Direct.UserInstr.Packed
