import Kernel.Proofs.FxStateUserInstrControl
import Kernel.Proofs.FxStateUserInstrStatus
import X86Proofs.Core.X87Mem

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

local macro "uniform_load" : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.im
  | with_reducible exact Uniform.empty 7 (by decide)
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)))

theorem Uniform.fld (x : BitVec 80) (idx : BitVec 3) (mem : Bool) :
    Uniform (Instructions.Operations.FLD x idx mem) := by
  unfold Instructions.Operations.FLD FP87_Status.setC0 FP87_Status.setC1
    FP87_Status.setC2 FP87_Status.setC3 FP87_Status.setSF
  simp only [stdZero_eq_pure (size := 6) (by decide),pure_bind]
  refine (Uniform.empty (Runtime.Unsigned idx) (unsigned_range idx rfl)).bind (fun _ => ?_)
  uniform_load

theorem Uniform.fldConvert (x : BitVec 80) (den : Bool) :
    Uniform (Instructions.Operations.FLD_Convert x den) := by
  unfold Instructions.Operations.FLD_Convert FP87_Status.setC0 FP87_Status.setC1
    FP87_Status.setC2 FP87_Status.setC3 FP87_Status.setSF
  simp only [stdZero_eq_pure (size := 6) (by decide),pure_bind,classify_eq,liftM_ok]
  by_cases sn : fp87Class x = .FP87_Class_SNaN
  · simp only [beq_iff_eq,sn,↓reduceIte,quietizeNaN_eq _ sn,liftM_ok,pure_bind]
    uniform_load
  · simp only [beq_iff_eq,sn,↓reduceIte]
    uniform_load

theorem Uniform.pushResult {m : Action (F80_Type × Bool)} {last : Action Unit}
    (load : Uniform m) (finish : Uniform last) :
    Uniform (do
      let (result,write) ← m
      if write then
        FP87.Push
        ST_write 0 result
      last) := by
  refine load.bind ?_
  rintro ⟨v,wr⟩
  refine Uniform.ite _ (fun _ => ?_) (fun _ => finish)
  exact Uniform.push.bind (fun _ => (Uniform.writeSTi 0 (by decide) v).bind (fun _ => finish))

variable [inst : Bindings]

theorem Sets.fld (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FLD_ST0_X87 ip c m r b op) := by
  unfold Instructions.FLD_ST0_X87
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.st (Runtime.Unsigned b) (unsigned_range b rfl).2).thenSets (fun src => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  exact Uniform.pushResult (Uniform.fld src (Runtime.sliceInclusive b 2 0) false)
    (Uniform.record env op (modRM m r b))

theorem ModByte.fld {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
    {n j k : Nat} {b : BitVec 8} {keep : Bool}
    (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (md : b.extractLsb' 6 2 = 3) (reg : b.extractLsb' 3 3 = 0) :
    PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  refine Sets.replay (Sets.fld env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
    (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xd9) op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeD9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact decodeLegacy0OpcodeD9_run_of_r0_register _ _ ip c b md reg (d.mode.after v k)
    (features env _) (read z v)

end Kernel.Proofs.Direct.UserInstr.Fx
