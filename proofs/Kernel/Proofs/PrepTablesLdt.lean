import Kernel.Proofs.PrepTablesDecode

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def SystemTags (r : Segment) : Prop :=
  r.is_stack = some false ∧ r.is_code = some false ∧ r.is_64bit_mode_data_segment = some false

variable {s t : Cpu}

theorem get_privileged (cpl : s.CPL = 0) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (get : Action Cpu).run s =
      (.ok {s with CPL := 0, VMX_Operation_Mode := .Outside_VMX_Operation},s) := by
  rw [← cpl,← vmx]
  rfl

theorem null_system {r : Segment} (h : SystemTags r) :
    Null_Segment r = .ok (mkNullSeg false) := by
  change Except.ok {mkNullSeg false with
    is_stack := r.is_stack, is_code := r.is_code,
    is_64bit_mode_data_segment := r.is_64bit_mode_data_segment} = _
  rw [h.1,h.2.1,h.2.2]
  rfl

theorem finish (branch : t.Branch_Taken = false) (rep : t.Repeat_String_Operation = false)
    (msr : t.«MSRLIST::In_Process» = false) :
    finishStep (finishDecoded false t) = {t with RIP := t.Next_IP} := by
  rw [finishDecoded_of_clear _ t rep]
  unfold finishStep
  rw [branch,rep,msr]
  rfl

variable [inst : Bindings]

theorem clear_ldt (tags : SystemTags s.LDTR) :
    (Instructions.Operations.LLDT 0).run s = (.ok (),{s with LDTR := mkNullSeg false}) := by
  unfold Instructions.Operations.LLDT
  spec_bind_rfl!
  spec_bind_rfl
  spec_bind_with (get_run s)
  spec_bind_with (liftM_run_of_ok (null_system tags) s)
  rfl

theorem exec_lldt (ds : Segment) (md : In64BitMode s)
    (mode : Current_Mode.run s = (.ok .IA32e_Mode,s)) (cpl : s.CPL = 0)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (ax : s.GPR[0].setWidth 16 = 0) (tags : SystemTags s.LDTR) :
    (Op.lldt.execute ds).run s =
      (.ok (),{s with Next_IP := 0x20025a, LDTR := mkNullSeg false}) := by
  have read : (Read_GPR 0 16).run s = (.ok 0,s) := by
    rw [readGPR16_run s _ md]
    exact congrArg (fun x => (Except.ok x,s)) ax
  unfold Op.execute Instructions.LLDT_GPR16
  spec_run [Read_GPR => read, Current_Mode => mode, MonadState.get => get_privileged cpl vmx,
    Instructions.Operations.LLDT => clear_ldt (s := {s with Next_IP := 0x20025a}) tags]

def afterLldt (s : Cpu) : Cpu :=
  {fetched s 4 with Next_IP := 0x20025a, RIP := 0x20025a, LDTR := mkNullSeg false}

theorem lldt_step (h : IRQ.Armed s) (pc : s.RIP = 0x200257)
    (bytes : BytesAt s s.RIP Op.lldt.bytes) (low : s.RIP.toNat + 3 ≤ memoryLimit Ram)
    (cpl : s.CPL = 0) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (ax : s.GPR[0].setWidth 16 = 0) (tags : SystemTags s.LDTR) :
    X86.Machine.step s = some (.next (afterLldt s)) := by
  have md : In64BitMode (fetched s 4) := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have pe := MemoryModel.fetchReady_cr0 (s := beforeFetch s)
    (MemoryModel.modelReady_fetchReady h.model)
  have mode := currentMode_run (fetched s 4) pe h.cpu.efer.lma
  have res := Op.lldt.step h pc bytes low (exec_lldt s.DS md mode cpl vmx ax tags)
    (md.of_cs_lma_eq rfl rfl)
  rw [finish (t := {fetched s 4 with Next_IP := 0x20025a, LDTR := mkNullSeg false})
    rfl h.ready.repeatClear h.ready.msr] at res
  exact res

end Kernel.Proofs.Direct.PrepTables
