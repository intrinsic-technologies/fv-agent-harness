import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import X86Proofs.Step.Escape
import X86Proofs.Step.Decode.Legacy1Opcode40
import X86Proofs.Instructions.Cmov.Operation

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {i : Fin 16} {s : BusCpu} {w : Int}

theorem StackRun.cmov (width : MoveWidth w) (a b : Runtime.Bits w) (cc : BitVec 4)
    (k : Runtime.Bits w → SM Unit)
    (tail : StackRun i s (k (cmovSpec (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)) a b))) :
    StackRun i s (Instructions.Operations.CMOVcc w a b cc >>= k) := by
  obtain ⟨r,regs,o,ev,ops,hc,f,run⟩ := tail
  refine ⟨r,regs,o,ev,ops,hc,f,fun z hz => ?_⟩
  have flags : z.RFLAGS = s.RFLAGS := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  refine (specM_bind_run _ _ ?_).trans (run z hz)
  rw [← flags]
  rcases width with rfl | rfl | rfl | rfl
  · exact cmov_operation z 8 (.inl rfl) a b cc
  · exact cmov_operation z 16 (.inr (.inl rfl)) a b cc
  · exact cmov_operation z 32 (.inr (.inr (.inl rfl))) a b cc
  · exact cmov_operation z 64 (.inr (.inr (.inr rfl))) a b cc

variable [inst : Bindings] {n : Nat} {c : Instruction_Context} {ip : Addr}

namespace MoveStep

theorem cmovReg (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) (op : BitVec 8) :
    MoveStep i s n (Instructions.CMOVO_GPRv_GPRv ip c reg rm op) := by
  unfold Instructions.CMOVO_GPRv_GPRv
  refine wide d.mode _ (.inr legacy.operand) _ ?_
  intro x
  refine wide d.mode _ (.inr legacy.operand) _ ?_
  intro y
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.cmov (.inr legacy.operand) x y _ _ ?_
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.wide _ (.inr legacy.operand) _)

theorem cmovMem (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (op : BitVec 8) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.CMOVO_GPRv_MEMv ip c mod reg rm op) := by
  unfold Instructions.CMOVO_GPRv_MEMv
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine wide d.mode _ (.inr legacy.operand) _ ?_
  intro x
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine loadWidth h hs (.inr legacy.operand) .Memory_Read (.inl rfl)
    false (by simp) extra.off p (can p adv) _ ?_
  intro y
  refine StackRun.cmov (.inr legacy.operand) x y _ _ ?_
  exact GprOnly.stack (h.load.next p) (.wide _ (.inr legacy.operand) _)

end MoveStep
end Kernel.Proofs.Direct.UserAccess

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

theorem Opcode.cmovCC [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x40,0x41,0x42,0x43,0x44,0x45,0x46,0x47,0x48,0x49,0x4a,0x4b,0x4c,0x4d,0x4e,0x4f]) :
    PathReplay i s := by
  have mem : x ∈ cmovOpcodes := hit
  refine op.moveRM d (Decode_Legacy_1_Opcode_40 ip c x) ?_ ?_ ?_
  · exact fun z v => decodeLegacy1_run_of_cmovOpcode _ _ _ _ op.legacy.1.1.2.1
      (d.mode.after v j) x mem (op.read z v)
  · intro z t e read
    unfold Decode_Legacy_1_Opcode_40
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => UserAccess.MoveStep.cmovReg (n := k) (c := c) d op.legacy
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3)
        (b.extractLsb' 0 3) x),?_⟩
    intro z t read mode f
    exact decodeLegacy1Opcode40_run_of_register z t ip c x b hm mode f read
  refine ⟨_,.inl (fun k => UserAccess.MoveStep.cmovMem (n := k) (ip := BitVec.add ip 2#64)
    d extra op.legacy (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3)
    (b.extractLsb' 0 3) x hm),?_⟩
  intro z t read mode f
  exact decodeLegacy1Opcode40_run_of_memory z t ip c x b hm mode f read

end Kernel.Proofs.Direct.UserInstr
