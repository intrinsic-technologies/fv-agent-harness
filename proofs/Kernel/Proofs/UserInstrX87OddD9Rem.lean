import Kernel.Proofs.UserInstrX87OddRem
import Kernel.Proofs.UserInstrX87OddD9SqrtScaleReplay
import Kernel.Proofs.UserInstrX87OddSlice

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem Uniform.fswC3 : Uniform (FP87_Status.C3 : Action _) := by
  unfold FP87_Status.C3
  exact Uniform.getThen _ (fun _ _ => rfl) (fun _ => Uniform.pure _)

theorem Uniform.fswC0 : Uniform (FP87_Status.C0 : Action _) := by
  unfold FP87_Status.C0
  exact Uniform.getThen _ (fun _ _ => rfl) (fun _ => Uniform.pure _)

theorem Uniform.fswCC (v : Runtime.Bits 4) : Uniform (FP87_Status.setCC v : Action _) := by
  unfold FP87_Status.setCC
  exact Uniform.modify _ (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem setExpAction_eq (b : Runtime.InitializedBits 80) (v : Runtime.Bits 15) :
    (F80_Type.setExponent.partial b v : Action _) =
      Pure.pure (b.writeSlice 64 15 (BitVec.extractLsb' 0 15 v)) := rfl

variable [inst : Bindings]

theorem Uniform.fpremCore (hf : ReductionFixed inst) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal)
    (hy : fp87Class y = .FP87_Class_Normal ∨ fp87Class y = .FP87_Class_Denormal) :
    Uniform (Emulate_FPREM x y : Action _) := by
  unfold Emulate_FPREM
  first
  | with_reducible exact Uniform.remainder hf x y false hx hy
  | exact Uniform.bind (Uniform.remainder hf x y false hx hy) (fun _ => Uniform.pure _)

theorem Uniform.fprem1Core (hf : ReductionFixed inst) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal)
    (hy : fp87Class y = .FP87_Class_Normal ∨ fp87Class y = .FP87_Class_Denormal) :
    Uniform (Emulate_FPREM1 x y : Action _) := by
  unfold Emulate_FPREM1
  first
  | with_reducible exact Uniform.remainder hf x y true hx hy
  | exact Uniform.bind (Uniform.remainder hf x y true hx hy) (fun _ => Uniform.pure _)

set_option hygiene false in
local macro "rem_rest" : tactic => `(tactic| (
  repeat' first
  | (with_reducible refine Uniform.fpremCore hf _ _ ?_ ?_) <;>
    (first | exact Or.inl ‹_› | exact Or.inr ‹_›)
  | (with_reducible refine Uniform.fprem1Core hf _ _ ?_ ?_) <;>
    (first | exact Or.inl ‹_› | exact Or.inr ‹_›)
  | with_reducible exact Uniform.fswC3
  | with_reducible exact Uniform.fswC0
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.lift (zeroEq _)
  | with_reducible exact Uniform.readOf _ (by decide)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split))

set_option hygiene false in
local macro "rem_class" : tactic => `(tactic| (
  unfold FP87.Remainder
  simp only [classify_eq,liftM_ok,pure_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,liftM_ok,read_ofValue,pure_bind,setExpAction_eq,
      writeExp_ofValue,stdZeroExtend_eq_pure]) <;>
    rem_rest))

theorem Uniform.remUnsupported (_hf : ReductionFixed inst) (x y : F80_Type) (b : Bool)
    (hx : fp87Class x = .FP87_Class_Unsupported) :
    Uniform (FP87.Remainder x y b : Action _) := by
  rem_class

theorem Uniform.remQNaN (_hf : ReductionFixed inst) (x y : F80_Type) (b : Bool)
    (hx : fp87Class x = .FP87_Class_QNaN) :
    Uniform (FP87.Remainder x y b : Action _) := by
  rem_class

theorem Uniform.remSNaN (_hf : ReductionFixed inst) (x y : F80_Type) (b : Bool)
    (hx : fp87Class x = .FP87_Class_SNaN) :
    Uniform (FP87.Remainder x y b : Action _) := by
  rem_class

theorem Uniform.remNormal (hf : ReductionFixed inst) (x y : F80_Type) (b : Bool)
    (hx : fp87Class x = .FP87_Class_Normal) :
    Uniform (FP87.Remainder x y b : Action _) := by
  rem_class

theorem Uniform.remInfinity (_hf : ReductionFixed inst) (x y : F80_Type) (b : Bool)
    (hx : fp87Class x = .FP87_Class_Infinity) :
    Uniform (FP87.Remainder x y b : Action _) := by
  rem_class

theorem Uniform.remZero (_hf : ReductionFixed inst) (x y : F80_Type) (b : Bool)
    (hx : fp87Class x = .FP87_Class_Zero) :
    Uniform (FP87.Remainder x y b : Action _) := by
  rem_class

theorem Uniform.remDenormal (hf : ReductionFixed inst) (x y : F80_Type) (b : Bool)
    (hx : fp87Class x = .FP87_Class_Denormal) :
    Uniform (FP87.Remainder x y b : Action _) := by
  rem_class

theorem Uniform.remAll (hf : ReductionFixed inst) (x y : F80_Type) (b : Bool) :
    Uniform (FP87.Remainder x y b : Action _) := by
  rcases hx : fp87Class x
  · exact Uniform.remUnsupported hf x y b hx
  · exact Uniform.remQNaN hf x y b hx
  · exact Uniform.remSNaN hf x y b hx
  · exact Uniform.remNormal hf x y b hx
  · exact Uniform.remInfinity hf x y b hx
  · exact Uniform.remZero hf x y b hx
  · exact Uniform.remDenormal hf x y b hx

set_option hygiene false in
local macro "x87_rest" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible exact Uniform.recordAny env _ _
  | with_reducible exact Uniform.remAll hf _ _ _
  | with_reducible exact Uniform.fswCC _
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.empty 1 (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.readOf _ (by decide)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split))

theorem Sets.fprem (hf : ReductionFixed inst) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FPREM ip c m r b op) := by
  unfold Instructions.FPREM Instructions.Operations.FPREM
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.st 0 (by decide)).thenSets (fun _ => ?_)
  refine (Uniform.st 1 (by decide)).thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  x87_rest

theorem Sets.fprem1 (hf : ReductionFixed inst) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FPREM1 ip c m r b op) := by
  unfold Instructions.FPREM1 Instructions.Operations.FPREM1
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.st 0 (by decide)).thenSets (fun _ => ?_)
  refine (Uniform.st 1 (by decide)).thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  x87_rest

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "d9_total" form:term:max sel:term:max : tactic => `(tactic| (
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  refine Sets.replay $form op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeD9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact $sel (d.mode.after v k) (features env _) (read z v)))

theorem d9ByteAll (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  by_cases hp : d9Remainder b
  · obtain ⟨md,⟨reg,r⟩ | ⟨reg,r⟩⟩ := hp
    · d9_total (Sets.fprem1 (reductionOf d) env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xD9)
        (decodeLegacy0OpcodeD9_run_of_r6_rm5_register _ _ ip c b md reg r)
    · d9_total (Sets.fprem (reductionOf d) env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xD9)
        (decodeLegacy0OpcodeD9_run_of_r7_rm0_register _ _ ip c b md reg r)
  · exact d9ReplayExceptRemainder read op d extra hp

end Kernel.Proofs.Direct.UserInstr.X87Odd
