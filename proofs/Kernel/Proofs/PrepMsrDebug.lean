import Kernel.Proofs.PrepMsrWrite

namespace Kernel.Proofs.Direct.PrepMsr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem dr7_encoded : Encoded 0x2002e8 [0x0f,0x23,0xf8] := by decide +kernel

private theorem generalDetect (s : Cpu) (dr : s.DR7 = 0x400) :
    X86.DR7.GD.run s = (.ok 0,s) := by
  change (Except.ok (s.DR7.extractLsb' 13 1),s) = _
  rw [dr]
  rfl

private theorem debugExtensions (s : Cpu) (cr : s.CR4 = 0x620) :
    X86.CR4.DE.run s = (.ok 0,s) := by
  change (Except.ok (s.CR4.extractLsb' 3 1),s) = _
  rw [cr]
  rfl

variable [inst : Bindings]

private theorem checkZero (env : Walk.PlatformControls inst) (s : Cpu) (dr : s.DR7 = 0x400) :
    (Instructions.Operations.MOV_to_DR 64 0 7).run s = (.ok 0,s) := by
  obtain ⟨b,hb⟩ := env.features s CPUID_TRIGGER_DR_MATCH_Encoding
  have report : CPUID_TRIGGER_DR_MATCH.run s = (.ok b,s) := readCPUIDFeature_run hb
  unfold Instructions.Operations.MOV_to_DR
  spec_bind_rfl
  spec_bind_with (generalDetect s dr)
  spec_bind_rfl
  spec_bind_with report
  cases b <;> rfl

private theorem installZero (env : Walk.PlatformControls inst) (s : Cpu)
    (dr : s.DR7 = 0x400) (cr : s.CR4 = 0x620) :
    (Write_DR 7 0).run s = (.ok (),s) := by
  obtain ⟨b,hb⟩ := env.features s CPUID_RTM_Encoding
  have report : CPUID_RTM.run s = (.ok b,s) := readCPUIDFeature_run hb
  have de := debugExtensions s cr
  refine Eq.trans (b := (Except.ok (),{s with DR7 := 0x400})) ?_ (by rw [← dr])
  unfold Write_DR
  spec_bind_with de
  spec_bind_with de
  spec_bind_with report
  cases b <;> rfl

private theorem debugInstruction (env : Walk.PlatformControls inst) (s : Cpu)
    (ip : Addr) (ds : Segment) (mode : In64BitMode s)
    (current : Current_Mode.run s = (.ok .IA32e_Mode,s))
    (dr : s.DR7 = 0x400) (cr : s.CR4 = 0x620)
    (ring : s.CPL = 0) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (rax : s.GPR[0] = 0) :
    (Instructions.MOV_DR_DR_GPR64 ip (legacyContext ds) 7 0).run s =
      (.ok (),{s with Next_IP := ip}) := by
  have read : (Read_GPR 0 64).run s = (.ok 0,s) := by
    rw [readGPR64_run _ _ mode]
    change (Except.ok s.GPR[0],s) = _
    rw [rax]
  let t := {s with Next_IP := ip}
  unfold Instructions.MOV_DR_DR_GPR64
  spec_run_until [Read_GPR => read, Current_Mode => current, X86.CR4.DE => debugExtensions s cr]
  rw [show (s.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) = false by rw [vmx]; rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  spec_run_until [Current_Mode => current]
  rw [show (s.CPL != 0) = false by rw [ring]; rfl]
  simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  spec_run [Instructions.Operations.MOV_to_DR => checkZero env t dr,
    Write_DR => installZero env t dr cr]

private theorem debugDecode (s t u : Cpu) (ip : Addr) (ds : Segment)
    (mode : In64BitMode t) (last : In64BitMode u)
    (op : (Mem_Fetch ip 8).run s = (.ok 0x23,t))
    (modrm : (Mem_Fetch (BitVec.add ip 1#64) 8).run t = (.ok 0xf8,u)) :
    (Decode_Legacy_1 ip (legacyContext ds)).run s =
      some ((Instructions.MOV_DR_DR_GPR64 (BitVec.add ip 2#64) (legacyContext ds) 7 0).run u) := by
  have dispatch : (Decode_Legacy_1 ip (legacyContext ds)).run s =
      some ((Decode_Legacy_1_Opcode_23 ip (legacyContext ds)).run t) := by
    unfold Decode_Legacy_1
    have noRex2 : (legacyContext ds).rex2_prefix_present = false := rfl
    rw [ite_eq_right (fun h => Bool.false_ne_true (noRex2.symm.trans h))]
    rw [partialSpecM_liftTotal_bind_run _ _ op,partialSpecM_liftTotal_bind_run _ _ mode]
    rfl
  rw [dispatch]
  apply congrArg some
  unfold Decode_Legacy_1_Opcode_23
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := t) (t := t)
    (value := BitVec.add ip 1#64) rfl).trans ?_
  rw [specM_bind_run _ _ modrm, specM_bind_run _ _ last]
  spec_bind_rfl!
  spec_bind_rfl
  exact specM_bind_pure_unit_run _ u

theorem dr7_step [mm : MemoryModel Ram] (env : Walk.PlatformControls inst) (s : Cpu)
    (ready : IRQ.Armed s) (ring : s.CPL = 0) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (dr : s.DR7 = 0x400) (cr : s.CR4 = 0x620) (rax : s.GPR[0] = 0)
    (code : BytesAt s s.RIP [0x0f,0x23,0xf8]) (limit : s.RIP.toNat + 3 ≤ mm.limit) :
    X86.Machine.step s = some (.next (finishStep (prepared s 3))) := by
  have hf := MemoryModel.modelReady_fetchReady (s := s) ready.model
  let t := afterFetches (beforeFetch s) 3
  let u := afterFetches (beforeFetch s) 4
  have md : In64BitMode t := in64BitMode_of_flatCode64 ready.cpu.cs ready.cpu.efer.lma
  have mu : In64BitMode u := in64BitMode_of_flatCode64 ready.cpu.cs ready.cpu.efer.lma
  have f (k i : Nat) (hi : i < 3) := memFetch_run_of_bytesAt (beforeFetch s) k hf
    (bytes := [0x0f,0x23,0xf8]) code limit i hi (by omega)
  have dec := debugDecode (afterFetches (beforeFetch s) 2) t u (BitVec.add s.RIP 1#64) s.DS
    md mu (f 2 1 (by decide)) (by
      rw [show BitVec.add (BitVec.add s.RIP 1#64) 1#64 = BitVec.add s.RIP 2#64 from
        BitVec.add_assoc s.RIP 1#64 1#64]
      exact f 3 2 (by decide))
  have mode := currentMode_run u (MemoryModel.fetchReady_cr0
    (MemoryModel.fetchReady_afterFetches hf 4)) ready.cpu.efer.lma
  rw [debugInstruction env u _ _ mu mode dr cr ring vmx rax,
    show BitVec.add (BitVec.add s.RIP 1#64) 2#64 = BitVec.add s.RIP 3#64 from
      BitVec.add_assoc s.RIP 1#64 2#64] at dec
  have step := IRQ.Library.X86Proofs.step_none_legacy1 s (prepared s 3) ready 0x23 [0xf8]
    (by decide) code limit dec (mu.of_cs_lma_eq rfl rfl)
  rw [finishDecoded_of_clear _ (prepared s 3) ready.ready.repeatClear] at step
  exact step

end Kernel.Proofs.Direct.PrepMsr
