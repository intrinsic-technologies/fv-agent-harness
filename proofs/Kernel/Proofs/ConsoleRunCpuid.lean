import Kernel.Proofs.ConsoleRunSites
import Kernel.Proofs.ConsoleSafetyLog
import Kernel.Proofs.ClockRead
import Kernel.Proofs.LeafOne
import X86Proofs.Instructions.Cpuid.Decode

namespace Kernel.Proofs.Direct.Console.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem bytes : Encoded 0x208aec [0x0f,0xa2] := by decide +kernel

def answer (rs : Vector Addr 32) (r : Cpuid.Registers) : Vector Addr 32 :=
  Vector.set (Vector.set (Vector.set (Vector.set rs 0 (r.1.setWidth 64))
    3 (r.2.1.setWidth 64)) 1 (r.2.2.1.setWidth 64)) 2 (r.2.2.2.setWidth 64)

def effect (x : View) (r : Cpuid.Registers) : Effect :=
  ⟨x.pc + 2,answer x.regs r,x.flags,.none⟩

theorem query {e : PlatformEnv} {hv : Bool} (h : Hypervisor e hv) (s : BusCpu) :
    ∃ r, cpuidResult e.staticBindings.processor s 1 (s.GPR[1].setWidth 32) = .ok r ∧
      r.2.2.1.getLsbD 31 = hv := by
  let t : X86.State Ram := {s with external := s.external.ram}
  obtain ⟨r,run,bit⟩ := h t (s.GPR[1].setWidth 32)
  change (@Get_CPUID_Value Ram e.staticBindings.processor.cpuidBinding 1 _).run t = _ at run
  rw [getCPUIDValue_eq] at run
  exact ⟨r,(Prod.mk.inj run).1,bit⟩

variable [inst : Bindings]

theorem operation (s : BusCpu) (ring : s.CPL = 0) (leaf : s.GPR[0].setWidth 32 = 1)
    (r : Cpuid.Registers)
    (ans : cpuidResult inst.processor s 1 (s.GPR[1].setWidth 32) = .ok r) :
    (X86.Instructions.Operations.CPUID : X86.Runtime.SpecM X86.Exception BusCpu Unit).run s =
      (.ok (), {s with GPR := answer s.GPR r}) := by
  have hget := congrFun (congrFun (congrFun (getCPUIDValue_eq inst.processor)
    1) (s.GPR[1].setWidth 32)) s
  rw [ans] at hget
  have ax : (EAX : Runtime.SpecM X86.Exception BusCpu (BitVec 32)).run s =
      (.ok 1#32,s) := by
    refine (eax_run s).trans ?_
    change (Except.ok (s.GPR[0].setWidth 32),s) = _
    rw [leaf]
    rfl
  have cx : (ECX : Runtime.SpecM X86.Exception BusCpu (BitVec 32)).run s =
      (.ok (s.GPR[1].setWidth 32),s) := ecx_run s
  unfold X86.Instructions.Operations.CPUID
  spec_run []
  simp only [ring, HAnd.hAnd, AndOp.and, strictAnd, bne_self_eq_false, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  spec_run [EAX => ax, ECX => cx]
  simp only [show decide (Runtime.Unsigned (1#32) > 2) = false from rfl,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  spec_run [ECX => cx,
    X86.Runtime.liftNoSourceException => specM_liftNoSourceException_run _ _ _ _ hget]
  simp only [BitVec.reduceBEq, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  spec_run [Write_RAX => writeRAX_run _ 32 (by decide) _,
    Write_RBX => writeRBX_run _ 32 (by decide) _,
    Write_RCX => writeRCX32_run _ _]
  rw [writeRDX_run _ 32 (by decide)]
  simp only [rcx, Operand.write_reg64, ring]
  rfl

theorem select (s : BusCpu) (ip : Addr) (ctx : Instruction_Context)
    (lock : ctx.lock_prefix_present = false)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (ring : s.CPL = 0) (leaf : s.GPR[0].setWidth 32 = 1)
    (r : Cpuid.Registers)
    (ans : cpuidResult inst.processor s 1 (s.GPR[1].setWidth 32) = .ok r) :
    (X86.Instructions.CPUID ip ctx).run s =
      (.ok (),{withNextIP s ip with GPR := answer s.GPR r}) := by
  unfold X86.Instructions.CPUID
  simp only [lock, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run _ _ (s := s) (t := s) (value := s) rfl).trans ?_
  have hb : (s.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) = false := by
    rw [vmx]; rfl
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run _ _ (s := s) (t := withNextIP s ip) (value := ()) rfl).trans ?_
  exact operation (withNextIP s ip) ring leaf r ans

theorem run {s : BusCpu} (cpu : CpuInput s)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (site : s.RIP = 0x208aec) (leaf : s.GPR[0].setWidth 32 = 1)
    {r : Cpuid.Registers} (ans : cpuidResult inst.processor s 1 (s.GPR[1].setWidth 32) = .ok r) :
    Executed s 2 .pure (effect (project s) r) := by
  have a := cpu.armed
  have core : Core inst s := a.model
  have enc : Encoded s.RIP [0x0f,0xa2] := site.symm ▸ bytes
  have code := encodedAt cpu enc
  have hf := MemoryModel.modelReady_fetchReady (s := s) a.model
  let t := afterFetches (beforeFetch s) 3
  have f : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok 0xa2,t) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf (bytes := [0x0f,0xa2]) code enc.low 1
      (by decide) (by decide)
  have mode : In64BitMode t := in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma
  have features : DecoderFeatures t :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      a.features
  have de := decodeLegacy1_run_of_opcodeA2 _ _ _ (legacyContext s.DS) rfl mode f
  rw [decodeLegacy1OpcodeA2_run_of_cpuid _ _ _ mode features,
    select t _ _ rfl vmx core.priv leaf r ans] at de
  have step := IRQ.Library.X86Proofs.step_none_legacy1 s _ a 0xa2 [] (by decide)
    code enc.low de (mode.of_cs_lma_eq rfl rfl)
  let u := {withNextIP t (BitVec.add (BitVec.add s.RIP 1#64) 1#64) with GPR := answer t.GPR r}
  rw [finishDecoded_of_clear _ u a.ready.repeatClear] at step
  have next : BitVec.add (BitVec.add s.RIP 1#64) 1#64 = s.RIP+2 :=
    BitVec.add_assoc s.RIP 1 1
  unfold u at step
  rw [next] at step
  exact ⟨_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,rfl,.same⟩

end Kernel.Proofs.Direct.Console.Leaf
