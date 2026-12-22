import Kernel.Proofs.ClockRead
import X86Proofs.Instructions.Cpuid.Form
import X86Proofs.Step.Decode.Legacy1OpcodeA2

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.Statement
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem cpuid_bytes (pc : Addr) (site : pc = 0x208acd ∨ pc = 0x208adb) :
    Encoded pc [0x0f,0xa2] := by
  rcases site with rfl | rfl <;> decide +kernel

def answerRegs (rs : Runtime.Array 32 Addr) (r : Cpuid.Registers) : Runtime.Array 32 Addr :=
  Vector.set (Vector.set (Vector.set (Vector.set rs 0 (r.1.setWidth 64))
    3 (r.2.1.setWidth 64)) 1 (r.2.2.1.setWidth 64)) 2 (r.2.2.2.setWidth 64)

theorem answerRegs_other (rs : Runtime.Array 32 Addr) (r : Cpuid.Registers)
    (i : Fin 32) (hi : 4 ≤ i.val) : (answerRegs rs r)[i] = rs[i] := by
  simp only [answerRegs,Fin.getElem_fin,Vector.getElem_set_ne _ _ (show 2 ≠ i.val by omega),
    Vector.getElem_set_ne _ _ (show 1 ≠ i.val by omega),
    Vector.getElem_set_ne _ _ (show 3 ≠ i.val by omega),
    Vector.getElem_set_ne _ _ (show 0 ≠ i.val by omega)]

private theorem cpuidOperation [Bindings] (s : RamState) (hfault : s.FEATURE_ENABLES.CPUID_GP_ON_CPL_GT_0 = 0)
    (hlimit : s.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL = 0) (r : Cpuid.Registers)
    (hr : cpuidResult Bindings.processor s ((Operand.reg 0 : Operand 32).read s)
      ((Operand.reg 1 : Operand 32).read s) = .ok r) :
    (X86.Instructions.Operations.CPUID : X86.Runtime.SpecM X86.Exception RamState Unit).run s =
      (.ok (), cpuidState s r) := by
  have hget := congrFun (congrFun (congrFun (getCPUIDValue_eq Bindings.processor)
    ((Operand.reg 0 : Operand 32).read s)) ((Operand.reg 1 : Operand 32).read s)) s
  rw [hr] at hget
  unfold X86.Instructions.Operations.CPUID
  spec_run []
  simp only [hfault, HAnd.hAnd, AndOp.and, strictAnd, BitVec.reduceBEq, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  spec_run [EAX => eax_run _, ECX => ecx_run _]
  simp only [hlimit, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  spec_run [ECX => ecx_run _,
    X86.Runtime.liftNoSourceException => specM_liftNoSourceException_run _ _ _ _ hget]
  simp only [hlimit, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  spec_run [Write_RAX => writeRAX_run _ 32 (by decide) _,
    Write_RBX => writeRBX_run _ 32 (by decide) _,
    Write_RCX => writeRCX32_run _ _]
  rw [writeRDX_run _ 32 (by decide)]
  simp only [cpuidState, rcx, Operand.write_reg64, Operand.write_reg_eq_set]
  rfl

private theorem cpuidForm [Bindings] (s : RamState) (ip : BitVec 64) (ctx : Instruction_Context)
    (hlock : ctx.lock_prefix_present = false)
    (hvmx : s.VMX_Operation_Mode ≠ VMX_Operation_Type.VMX_Non_Root)
    (hfault : s.PLATFORM_INFO.CPUID_FAULTING_EN = 0 ∨ s.FEATURE_ENABLES.CPUID_GP_ON_CPL_GT_0 = 0)
    (hlimit : s.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL = 0) (r : Cpuid.Registers)
    (hr : cpuidResult Bindings.processor s ((Operand.reg 0 : Operand 32).read s)
      ((Operand.reg 1 : Operand 32).read s) = .ok r) :
    (X86.Instructions.CPUID ip ctx).run s = (.ok (), cpuidState (withNextIP s ip) r) := by
  rcases hfault with absent | off
  · exact cpuid_form s ip ctx hlock hvmx absent hlimit r hr
  unfold X86.Instructions.CPUID
  simp only [hlock, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run _ _ (s := s) (t := s) (value := s) rfl).trans ?_
  have hb : (s.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) = false :=
    beq_eq_false_iff_ne.mpr hvmx
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run _ _ (s := s) (t := withNextIP s ip) (value := ()) rfl).trans ?_
  exact cpuidOperation (withNextIP s ip) off hlimit r hr

theorem cpuid_step_disabled [inst : Bindings] [mm : MemoryModel Ram] (s : X86.State Ram)
    (a : IRQ.Armed s) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (fault : s.PLATFORM_INFO.CPUID_FAULTING_EN = 0 ∨ s.FEATURE_ENABLES.CPUID_GP_ON_CPL_GT_0 = 0)
    (limit : s.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL = 0)
    (bytes : BytesAt s s.RIP [0x0f,0xa2]) (low : s.RIP.toNat + 2 ≤ mm.limit)
    (r : Cpuid.Registers)
    (ans : cpuidResult inst.processor s (s.GPR[0].setWidth 32) (s.GPR[1].setWidth 32) = .ok r) :
    ∃ t : X86.State Ram, X86.Machine.step s = some (.next t) ∧
      residue t = record 2 .pure (fun _ => false) {s with external := ()} ∧
      fixedPart t = fixedPart s ∧ t.RIP = s.RIP + 2 ∧ t.GPR = answerRegs s.GPR r ∧
      t.RFLAGS = s.RFLAGS ∧ t.external = s.external ∧ t.traceEventsRev = s.traceEventsRev := by
  have hf := MemoryModel.modelReady_fetchReady (s := s) a.model
  let t := afterFetches (beforeFetch s) 3
  have f : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok 0xa2,t) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf (bytes := [0x0f,0xa2]) bytes low 1
      (by decide) (by decide)
  have mode : In64BitMode t := in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma
  have features : DecoderFeatures t :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      a.features
  have de := decodeLegacy1_run_of_opcodeA2 _ _ _ (legacyContext s.DS) rfl mode f
  have outside : t.VMX_Operation_Mode ≠ .VMX_Non_Root := by
    change s.VMX_Operation_Mode ≠ _
    rw [vmx]
    decide
  rw [decodeLegacy1OpcodeA2_run_of_cpuid _ _ _ mode features,
    cpuidForm t _ _ rfl outside fault limit r ans] at de
  have step := IRQ.Library.X86Proofs.step_none_legacy1 s _ a 0xa2 [] (by decide)
    bytes low de (mode.of_cs_lma_eq rfl rfl)
  let u := cpuidState (withNextIP t (BitVec.add (BitVec.add s.RIP 1#64) 1#64)) r
  rw [finishDecoded_of_clear _ u a.ready.repeatClear] at step
  have next : BitVec.add (BitVec.add s.RIP 1#64) 1#64 = s.RIP+2 :=
    BitVec.add_assoc s.RIP 1 1
  unfold u at step
  rw [next] at step
  refine ⟨_,step,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  change (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process»
    then s.RIP+2 else s.RIP) = _
  rw [a.ready.repeatClear,a.ready.msr]
  rfl

variable {e : PlatformEnv}

private theorem answer {r : Cpuid.Registers} {s : X86.State Ram} {leaf sub : BitVec 32}
    (ok : (e.staticBindings.processor.cpuidBinding.call leaf sub).run s = (.ok r,s)) :
    cpuidResult e.staticBindings.processor s leaf sub = .ok r := by
  change (@Get_CPUID_Value Ram e.staticBindings.processor.cpuidBinding leaf sub).run s = _ at ok
  rw [getCPUIDValue_eq] at ok
  exact (Prod.mk.inj ok).1

theorem top_leaf (env : EnvValid c6iMetalLayout e) (s : X86.State Ram) (sub : BitVec 32) :
    ∃ r, cpuidResult e.staticBindings.processor s 0x80000000 sub = .ok r ∧
      0x80000008 ≤ r.1.toNat := by
  obtain ⟨_,calls⟩ := env.2.1
  obtain ⟨top,_,_,_,_,_,query,lo,_⟩ := calls s sub
  exact ⟨top,answer query,lo⟩

theorem width_leaf (env : EnvValid c6iMetalLayout e) (s : X86.State Ram) (sub : BitVec 32) :
    ∃ r, cpuidResult e.staticBindings.processor s 0x80000008 sub = .ok r ∧
      46 ≤ (r.1.extractLsb' 0 8).toNat ∧ (r.1.extractLsb' 0 8).toNat ≤ 52 := by
  obtain ⟨_,calls⟩ := env.2.1
  obtain ⟨_,sizes,_,_,_,_,_,_,query,bits,_⟩ := calls s sub
  have lo : 46 ≤ e.staticBindings.processor.config.Max_Physical_Address := env.1.2.1
  have hi := env.1.2.2.1
  refine ⟨sizes,answer query,?_⟩
  simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_zero]
  omega

end Kernel.Proofs.Direct.PrepPci
