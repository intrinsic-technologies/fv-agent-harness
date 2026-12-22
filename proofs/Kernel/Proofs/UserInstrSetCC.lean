import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import X86Proofs.Step.Decode.Legacy1Opcode90
import X86Proofs.Instructions.Setcc.Operation

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {i : Fin 16} {s : BusCpu}

theorem StackRun.setcc (cond : BitVec 4) (k : BitVec 8 → SM Unit)
    (tail : StackRun i s (k (setccSpec (condHolds cond (StatusFlags.ofRFLAGS s.RFLAGS))))) :
    StackRun i s (Instructions.Operations.SETcc cond >>= k) := by
  obtain ⟨r,regs,o,ev,ops,hc,f,run⟩ := tail
  refine ⟨r,regs,o,ev,ops,hc,f,fun z hz => ?_⟩
  have flags : z.RFLAGS = s.RFLAGS := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  refine (specM_bind_run _ _ (setcc_operation z cond)).trans ?_
  rw [flags]
  exact run z hz

variable [inst : Bindings] {n : Nat} {c : Instruction_Context} {ip : Addr}

namespace MoveStep

theorem setccReg (d : UserInstr.DecoderState inst i s) (can : UserInstr.Canonical ip)
    (rm : BitVec 3) (opc : BitVec 8) :
    MoveStep i s n (Instructions.SETO_GPR8 ip c rm opc) := by
  unfold Instructions.SETO_GPR8
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.setcc _ _ ?_
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.byte _ _ _)

theorem setccMem (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) (opc : BitVec 8) :
    MoveStep i s n (Instructions.SETO_MEMb ip c mod rm opc) := by
  unfold Instructions.SETO_MEMb
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next p _ (can p adv) ?_
  refine StackRun.setcc _ _ ?_
  exact StackRun.store (h.next p) hs (w := 8) (.inl rfl) _ false

end MoveStep

end Kernel.Proofs.Direct.UserAccess

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

theorem Opcode.setCC [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x90,0x91,0x92,0x93,0x94,0x95,0x96,0x97,0x98,0x99,0x9a,0x9b,0x9c,0x9d,0x9e,0x9f]) :
    PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_1_Opcode_90 ip c x) ?_ ?_ ?_
  · exact fun z v => decodeLegacy1_run_of_setccOpcode _ _ _ _ op.legacy.1.1.2.1
      (d.mode.after v j) x hit (op.read z v)
  · intro z t e read
    unfold Decode_Legacy_1_Opcode_90
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.setccReg (n := k) (c := c) d
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 0 3) x),?_⟩
    intro z t read mode f
    exact decodeLegacy1Opcode90_run_of_register z t ip c x b hm mode f read
  refine ⟨_,.inl (fun k => MoveStep.setccMem (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 0 3) hm x),?_⟩
  intro z t read mode f
  exact decodeLegacy1Opcode90_run_of_memory z t ip c x b hm mode f read

end Kernel.Proofs.Direct.UserInstr
