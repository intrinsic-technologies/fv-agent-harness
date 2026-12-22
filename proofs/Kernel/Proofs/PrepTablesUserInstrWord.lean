import Kernel.Proofs.PrepTablesUserInstrDest
import Kernel.Proofs.PrepMsrUserInstrFault
import Kernel.Proofs.PrepMsrUserInstrRead
import X86Proofs.Step.Umip
import X86Proofs.Instructions.Sldt.Operation
import X86Proofs.Instructions.Str.Operation
import X86Proofs.Instructions.Smsw.Operation

namespace Kernel.Proofs.Direct.UserInstr.TableCase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {s z : BusCpu} {i : Fin 16} {c : Instruction_Context}

theorem controls [inst : Bindings] (d : DecoderState inst i s)
    (v : Prefix.Variant i s z) (l : Nat) : SystemOp.Ring (afterFetches z l) :=
  ⟨d.mode.after v l,SystemOp.current d.mode v l,(d.ready.variant v).ready.user,
    SystemOp.outside d.vm v l,(v.same l).cr4.trans d.hardware.machine.cr4⟩

theorem umip (h : SystemOp.Ring s) : s.CR4.extractLsb' 11 1 = 0 := by
  rw [h.cr]
  rfl

theorem real (h : SystemOp.Ring s) :
    (do
      let m ← Current_Mode
      pure ((m == Execution_Mode.Real_Address_Mode) || (m == Execution_Mode.Virtual_8086_Mode))
      : Walk.Action Bool).run s = (.ok false,s) := by
  spec_bind_with h.mode
  rfl

inductive WordSource
  | ldt | task | msw

namespace WordSource

def group : WordSource → TableOp
  | .ldt | .task => .group6
  | .msw => .group7

def index : WordSource → BitVec 3
  | .ldt => 0
  | .task => 1
  | .msw => 4

def value (src : WordSource) (w : Int) (s : BusCpu) : BitVec w.toNat :=
  match src with
  | .ldt => sldtSpec w.toNat s.LDTR.selector
  | .task => strSpec w.toNat s.TR.selector
  | .msw => smswSpec w.toNat s.CR0

def read (src : WordSource) (w : Int) : Walk.Action (BitVec w.toNat) :=
  match src with
  | .ldt => Instructions.Operations.SLDT w
  | .task => Instructions.Operations.STR w
  | .msw => Instructions.Operations.SMSW w

private theorem msw_run (s : BusCpu) (w : Nat) (sz : w = 64 ∨ w = 32 ∨ w = 16)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (Instructions.Operations.SMSW w).run s = (.ok (smswSpec w s.CR0),s) := by
  unfold Instructions.Operations.SMSW
  rcases sz with rfl|rfl|rfl <;>
  · spec_run [MonadState.get => get_run _]
    rw [vm]
    spec_run [MonadState.get => get_run _]
    try simp [smswSpec,x86_runtime]

theorem read_run (src : WordSource) {w : Int} (sz : w = 16 ∨ w = 32 ∨ w = 64)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (src.read w).run s = (.ok (src.value w s),s) := by
  cases src <;> rcases sz with rfl|rfl|rfl
  · exact sldt_operation s 16 (by decide)
  · exact sldt_operation s 32 (by decide)
  · exact sldt_operation s 64 (by decide)
  · exact str_operation s 16 (by decide)
  · exact str_operation s 32 (by decide)
  · exact str_operation s 64 (by decide)
  · exact msw_run s 16 (by decide) vm
  · exact msw_run s 32 (by decide) vm
  · exact msw_run s 64 (by decide) vm

def guard (src : WordSource) (c : Instruction_Context) (body : Walk.Action Unit) :
    Walk.Action Unit :=
  match src with
  | .ldt => do
    if c.lock_prefix_present then
      liftM (Report_Invalid_Opcode)
    if ((← Current_Mode) == Execution_Mode.Real_Address_Mode) then
      liftM (Report_Invalid_Opcode)
    if ((← Current_Mode) == Execution_Mode.Virtual_8086_Mode) then
      liftM (Report_Invalid_Opcode)
    if ((← get).VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) then
      if ((← VM_Exec_Controls2).Descriptor_Table_Exiting == 1) then
        VM_Exit VMX_EXIT_LDTR_TR
    if ((← CR4.UMIP) == 1 and (← get).CPL != 0) then
      liftM (Report_General_Protection_Exception (← X86.Helpers.Std.Bits.Zero 32))
    body
  | .task => do
    Check_STR c
    body
  | .msw => do
    if c.lock_prefix_present then
      liftM (Report_Invalid_Opcode)
    if ((← CR4.UMIP) == 1 and (← get).CPL != 0) then
      liftM (Report_General_Protection_Exception (← X86.Helpers.Std.Bits.Zero 32))
    body

theorem locked (src : WordSource) (body : Walk.Action Unit) (lock : c.lock_prefix_present = true) :
    (src.guard c body).run s = (.error Prefix.ud,s) := by
  cases src <;> simp only [guard,Check_STR,lock,↓reduceIte] <;> rfl

theorem checkTask (h : SystemOp.Ring s) (lock : c.lock_prefix_present = false) :
    (Check_STR c).run s = (.ok (),s) := by
  unfold Check_STR
  simp only [lock,Bool.false_eq_true,↓reduceIte]
  spec_bind_with (real h)
  spec_bind_with (get_run s)
  rw [h.vm]
  spec_bind_with (cr4UMIP_run s)
  spec_bind_with (get_run s)
  rw [umip h,h.user]
  rfl

theorem guard_run (src : WordSource) (body : Walk.Action Unit) (h : SystemOp.Ring s)
    (lock : c.lock_prefix_present = false) :
    (src.guard c body).run s = body.run s := by
  cases src <;> simp only [guard,lock,Bool.false_eq_true,↓reduceIte]
  · spec_bind_with h.mode
    spec_bind_with h.mode
    spec_bind_with (get_run s)
    rw [h.vm]
    spec_bind_with (cr4UMIP_run s)
    spec_bind_with (get_run s)
    rw [umip h,h.user]
    rfl
  · exact specM_bind_run _ _ (checkTask h lock)
  · spec_bind_with (cr4UMIP_run s)
    spec_bind_with (get_run s)
    rw [umip h,h.user]
    rfl

def write (src : WordSource) (c : Instruction_Context) (next : Addr) (w : Int)
    (dst : BitVec w.toNat → Walk.Action Unit) : Walk.Action Unit :=
  src.guard c do
    modify ({ · with Next_IP := next })
    let result ← src.read w
    dst result

theorem value_after (src : WordSource) (v : Prefix.Variant i s z) (l : Nat) (next : Addr)
    (w : Int) : src.value w {afterFetches z l with Next_IP := next} = src.value w s := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  cases src <;> simp only [value,afterFetches,perturb,swap]

theorem write_at (src : WordSource) (s : BusCpu) (h : SystemOp.Ring s) (next : Addr)
    {w : Int} (sz : w = 16 ∨ w = 32 ∨ w = 64)
    (dst : BitVec w.toNat → Walk.Action Unit) (lock : c.lock_prefix_present = false) :
    (src.write c next w dst).run s =
      (dst (src.value w {s with Next_IP := next})).run {s with Next_IP := next} := by
  rw [write,guard_run _ _ h lock]
  spec_bind_rfl
  exact specM_bind_run _ dst (src.read_run (s := {s with Next_IP := next}) sz h.vm)

theorem write_run [inst : Bindings] (src : WordSource) (d : DecoderState inst i s)
    (v : Prefix.Variant i s z) (l : Nat) (next : Addr)
    {w : Int} (sz : w = 16 ∨ w = 32 ∨ w = 64)
    (dst : BitVec w.toNat → Walk.Action Unit) (lock : c.lock_prefix_present = false) :
    (src.write c next w dst).run (afterFetches z l) =
      (dst (src.value w s)).run {afterFetches z l with Next_IP := next} := by
  rw [src.write_at _ (controls d v l) next sz dst lock,src.value_after v l next]

end WordSource
end Kernel.Proofs.Direct.UserInstr.TableCase
