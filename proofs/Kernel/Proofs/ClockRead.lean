import Kernel.Proofs.LocalForms

namespace Kernel.Proofs.Direct.ClockRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

irq_rule X86Proofs.step_none_legacy1
variable {s t : BusCpu}

def stamp (rs : Runtime.Array 32 Addr) (tick : Addr) : Runtime.Array 32 Addr :=
  Vector.set (Vector.set rs 0 ((tick.extractLsb' 0 32).setWidth 64)) 2
    ((tick.extractLsb' 32 32).setWidth 64)

def form : Form where
  bytes := [0x0f,0x31]
  book := record 2 .pure (fun _ => false)
  guard := noGuard
  eval x sample := ⟨x.pc+2,stamp x.regs sample.tick,x.flags,.none⟩

theorem stable : Local form :=
  Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem timestamp [inst : Bindings] {tick : Addr} (h : ReadsTime inst tick) (s : BusCpu) :
    Read_Time_Stamp_Counter.run s = (.ok tick,s) := by
  unfold Read_Time_Stamp_Counter
  unfold ReadsTime at h
  rw [h]
  rfl

theorem operation [inst : Bindings] {tick : Addr} (h : ReadsTime inst tick) (s : BusCpu) :
    Instructions.Operations.RDTSC.run s = (.ok (),{s with GPR := stamp s.GPR tick}) := by
  unfold Instructions.Operations.RDTSC
  spec_bind_with (timestamp h s)
  spec_bind_with (eaxWrite_run s _)
  rw [edxWrite_run,mergeGPR_32,mergeGPR_32]
  rfl

theorem outside (h : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (get : Walk.Action BusCpu).run s =
      (.ok {s with VMX_Operation_Mode := .Outside_VMX_Operation},s) := by
  rw [← h]; rfl

variable [inst : Bindings]

theorem decode (ip : Addr) (ds : Segment) (f : (Mem_Fetch ip 8).run s = (.ok 0x31,t))
    (md : In64BitMode t) :
    (Decode_Legacy_1 ip (legacyContext ds)).run s =
      some ((Decode_Legacy_1_Opcode_31 ip (legacyContext ds)).run t) := by
  unfold Decode_Legacy_1
  have rex2 : (legacyContext ds).rex2_prefix_present = false := rfl
  rw [ite_eq_right (fun h => Bool.false_ne_true (rex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ f,partialSpecM_liftTotal_bind_run _ _ md]
  rfl

theorem select (ip : Addr) (ds : Segment) (mode : In64BitMode s)
    (c4 : s.CR4 = 0x620) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (Decode_Legacy_1_Opcode_31 ip (legacyContext ds)).run s =
      Instructions.Operations.RDTSC.run {s with Next_IP := BitVec.add ip 1#64} := by
  have tsd : CR4.TSD.run s = (.ok 0,s) := by
    change (Except.ok (s.CR4.extractLsb' 2 1),s) = _
    rw [c4]; rfl
  unfold Decode_Legacy_1_Opcode_31
  spec_bind_with mode
  spec_bind_rfl
  spec_bind_rfl!
  spec_bind_rfl
  refine (specM_bind_pure_unit_run _ s).trans ?_
  unfold Instructions.RDTSC
  spec_bind_with tsd
  spec_bind_with (get_run s)
  spec_bind_rfl
  spec_bind_with (outside vmx)
  spec_bind_rfl
  rfl

omit inst in
theorem checked : Verified form := by
  intro inst tick time s h vmx hc _
  have a := h.armed
  have core : Core inst s := a.model
  have bytes : BytesAt s s.RIP [0x0f,0x31] := encodedAt h hc
  have hf := MemoryModel.modelReady_fetchReady (s := s) a.model
  let t := afterFetches (beforeFetch s) 3
  have f : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok 0x31,t) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf (bytes := [0x0f,0x31]) bytes hc.low 1
      (by decide) (by decide)
  have md : In64BitMode t := in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma
  have de := decode _ s.DS f md
  rw [select _ _ md core.machine.cr4 vmx, operation time] at de
  have step := IRQ.Library.X86Proofs.step_none_legacy1 s _ a 0x31 [] (by decide)
    bytes hc.low de (md.of_cs_lma_eq rfl rfl)
  let u := {t with Next_IP := BitVec.add (BitVec.add s.RIP 1#64) 1#64, GPR := stamp t.GPR tick}
  rw [finishDecoded_of_clear _ u a.ready.repeatClear] at step
  have next : BitVec.add (BitVec.add s.RIP 1#64) 1#64 = s.RIP+2 :=
    BitVec.add_assoc s.RIP 1 1
  unfold u at step
  rw [next] at step
  exact ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,rfl,.same⟩

end Kernel.Proofs.Direct.ClockRead
