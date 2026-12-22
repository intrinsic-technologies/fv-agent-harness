import Kernel.Proofs.UserInstrOpcode
import Kernel.Proofs.UserInstrPaths
import X86Proofs.Instructions.Fwait.Operation
import X86Proofs.Instructions.Fwait.Generated.Fwait.Decode
import X86Proofs.Step.X87

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000
set_option backward.isDefEq.lazyWhnfCore false

def fxPrimary : List (BitVec 8) :=
  [0x9b,0xd8,0xd9,0xda,0xdb,0xdc,0xdd,0xde,0xdf]

namespace Fx
def mf : Prefix.Error := .raised (.Exception_Info ⟨MF_Exception,0,0⟩)

def waitOut (s : BusCpu) (ip : Addr) : BusCpu :=
  {s with
    Next_IP := ip
    oracle := oracleSkip s.oracle 4
    FP87_Status := fswCCOracle s.FP87_Status s.oracle}

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep : Bool}

omit inst in
theorem pending (s : BusCpu) (cr : s.CR0 = 0x80010033) (es : fswES s.FP87_Status ≠ 0) :
    FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions.run s = (.error mf,s) := by
  have ne : (X86.CR0.NE : Runtime.SpecM X86.Exception BusCpu _).run s = (.ok 1#1,s) := by
    change (Except.ok (s.CR0.extractLsb' 5 1),s) = _
    rw [cr]
    rfl
  unfold FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
  refine (specM_bind_run _ _ (fp87StatusES_run s)).trans ?_
  simp only [beq_eq_false_iff_ne.mpr es,Bool.false_eq_true,↓reduceIte]
  exact (specM_bind_run _ _ ne).trans rfl

private theorem decode (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (mode : In64BitMode s) (env : Walk.PlatformControls inst) :
    (Decode_Legacy_0_Opcode_9B ip c).run s =
      (Instructions.FWAIT (BitVec.add ip 1#64) c).run s := by
  unfold Decode_Legacy_0_Opcode_9B
  decoder_select s mode (features env s) [] (selectLegacy0Opcode9B_run_of_fwait c)
  simp only [Int.reduceBEq, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

omit inst in
theorem wait_run (s : BusCpu) (ip : Addr) (c : Instruction_Context) (cr : s.CR0 = 0x80010033) :
    (Instructions.FWAIT ip c).run s =
      if c.lock_prefix_present then (.error Prefix.ud,s)
      else if fswES s.FP87_Status = 0 then (.ok (),waitOut s ip) else (.error mf,s) := by
  have mp : (X86.CR0.MP : Runtime.SpecM X86.Exception BusCpu _).run s = (.ok 1#1,s) := by
    rw [cr0MP_run,cr]
    rfl
  have ts : (X86.CR0.TS : Runtime.SpecM X86.Exception BusCpu _).run s = (.ok 0#1,s) := by
    change (Except.ok (s.CR0.extractLsb' 3 1),s) = _
    rw [cr]
    rfl
  unfold Instructions.FWAIT
  cases lock : c.lock_prefix_present
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (specM_bind_run _ _ mp).trans ?_
    refine (specM_bind_run _ _ ts).trans ?_
    change (FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions >>= fun _ =>
      (modify ({ · with Next_IP := ip }) >>= fun _ => Instructions.Operations.FWAIT) :
        Runtime.SpecM X86.Exception BusCpu Unit).run s = _
    split
    · rename_i es
      refine (specM_bind_run _ _ (checkPending_run s es)).trans ?_
      spec_bind_rfl
      exact fwait_operation {s with Next_IP := ip} es
    · rename_i es
      exact specM_bind_run_error _ _ (pending s cr es)
  · rfl

theorem wait_decode (op : Opcode i s false c ip 0x9b n j keep)
    (mode : Prefix.Mode s) (env : Walk.PlatformControls inst) (cr : s.CR0 = 0x80010033)
    (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some (if c.lock_prefix_present then (.error Prefix.ud,afterFetches z j)
        else if fswES s.FP87_Status = 0 then (.ok (),waitOut (afterFetches z j) (BitVec.add ip 1#64))
        else (.error mf,afterFetches z j)) := by
  have m := mode.after v j
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcode9B _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m,decode _ _ _ m env]
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact congrArg some (wait_run _ _ _ cr)

end Fx
end Kernel.Proofs.Direct.UserInstr
