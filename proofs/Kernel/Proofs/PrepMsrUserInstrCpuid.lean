import Kernel.Proofs.PrepMsrUserInstrFault
import Kernel.Proofs.PrepPciCpuid

namespace Kernel.Proofs.Direct.UserInstr.SystemOp
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def faulting (s : BusCpu) : Bool :=
  s.PLATFORM_INFO.CPUID_FAULTING_EN == 1 and s.FEATURE_ENABLES.CPUID_GP_ON_CPL_GT_0 == 1 and
    s.CPL != 0 and not s.«SMM::In_SMM»

def limited (s : BusCpu) : Bool :=
  s.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL == 1 and
    Runtime.BitSlice.get (s.GPR[gprIndex 0].setWidth 32) 31 1 == 0 and
    decide (Runtime.Unsigned (s.GPR[gprIndex 0].setWidth 32) > 2)

def leaf (s : BusCpu) : BitVec 32 :=
  if limited s then 2 else s.GPR[gprIndex 0].setWidth 32

def subleaf (s : BusCpu) := s.GPR[gprIndex 1].setWidth 32

def capped (s : BusCpu) (a : BitVec 32) (r : Cpuid.Registers) : Cpuid.Registers :=
  if s.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL == 1 and a == 0 and decide (Runtime.Unsigned r.1 > 2)
  then (2,r.2) else r

private theorem writeAnswer (s : BusCpu) (r : Cpuid.Registers) :
    ((do
      Write_RAX (size := 32) r.1
      Write_RBX (size := 32) r.2.1
      Write_RCX (size := 32) r.2.2.1
      Write_RDX (size := 32) r.2.2.2) : Prefix.SM Unit).run s =
      (.ok (),{s with GPR := PrepPci.answerRegs s.GPR r}) := by
  spec_bind_with (writeRAX_run s 32 (by decide) _)
  spec_bind_with (writeRBX_run _ 32 (by decide) _)
  spec_bind_with (writeRCX32_run _ _)
  rw [writeRDX_run _ 32 (by decide)]
  simp only [rcx,Operand.write_reg64]
  rfl

variable [inst : Bindings]

theorem answer (env : Walk.PlatformControls inst) (s : BusCpu) :
    ∃ r, cpuidResult inst.processor s (leaf s) (subleaf s) = .ok r := by
  obtain ⟨e,he,hp,_⟩ := env
  rw [hp]
  obtain ⟨r,ans⟩ := env_answers he s (leaf s) (subleaf s)
  rw [getCPUIDValue_eq] at ans
  exact ⟨r,(Prod.mk.inj ans).1⟩

theorem cpuidFault (s : BusCpu) (fault : faulting s = true) :
    Instructions.Operations.CPUID.run s = (.error (denial false),s) := by
  unfold Instructions.Operations.CPUID
  spec_run []
  unfold faulting at fault
  rw [fault]
  rfl

private theorem query (s : BusCpu) (a : BitVec 32) (r : Cpuid.Registers)
    (ans : cpuidResult inst.processor s a (subleaf s) = .ok r) :
    (Runtime.liftNoSourceException (Get_CPUID_Value a (subleaf s)) : Prefix.SM Cpuid.Registers).run s =
      (.ok r,s) := by
  apply specM_liftNoSourceException_run
  rw [getCPUIDValue_eq]
  exact congrArg (fun v => (v,s)) ans

private def readLeaf (a : BitVec 32) : Prefix.SM Unit := do
  let mut (eax,ebx,ecx,edx) ← Runtime.liftNoSourceException (Get_CPUID_Value a (← ECX))
  if ((← get).IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL == 1 and a == 0 and
      decide (Runtime.Unsigned eax > 2)) then
    eax := 2
  Write_RAX (size := 32) eax
  Write_RBX (size := 32) ebx
  Write_RCX (size := 32) ecx
  Write_RDX (size := 32) edx

private theorem chooseLeaf (s : BusCpu) (fault : faulting s = false) :
    Instructions.Operations.CPUID.run s = (readLeaf (leaf s)).run s := by
  unfold Instructions.Operations.CPUID
  spec_run []
  unfold faulting at fault
  rw [fault]
  spec_run [EAX => eax_run s]
  unfold leaf limited
  cases lim : (s.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL == 1 and
    Runtime.BitSlice.get (s.GPR[gprIndex 0].setWidth 32) 31 1 == 0 and
    decide (Runtime.Unsigned (s.GPR[gprIndex 0].setWidth 32) > 2)) <;> rfl

private theorem readLeaf_run (s : BusCpu) (a : BitVec 32) (r : Cpuid.Registers)
    (ans : cpuidResult inst.processor s a (subleaf s) = .ok r) :
    (readLeaf a).run s = (.ok (),{s with GPR := PrepPci.answerRegs s.GPR (capped s a r)}) := by
  obtain ⟨ra,rb,rc,rd⟩ := r
  unfold readLeaf
  spec_bind_with (ecx_run s)
  spec_bind_with (query s a _ ans)
  spec_bind_with (get_run s)
  unfold capped
  cases cap : (s.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL == 1 and a == 0 and
    decide (Runtime.Unsigned ra > 2))
  · exact writeAnswer s (ra,rb,rc,rd)
  · exact writeAnswer s (2,rb,rc,rd)

theorem cpuidRead (s : BusCpu) (fault : faulting s = false) (r : Cpuid.Registers)
    (ans : cpuidResult inst.processor s (leaf s) (subleaf s) = .ok r) :
    Instructions.Operations.CPUID.run s =
      (.ok (),{s with GPR := PrepPci.answerRegs s.GPR (capped s (leaf s) r)}) :=
  (chooseLeaf s fault).trans (readLeaf_run s _ r ans)

theorem cpuid (ip : Addr) (c : Instruction_Context) {s : BusCpu}
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (Instructions.CPUID ip c).run s =
      if c.lock_prefix_present then (.error Prefix.ud,s)
      else Instructions.Operations.CPUID.run {s with Next_IP := ip} := by
  unfold Instructions.CPUID
  cases lock : c.lock_prefix_present
  · spec_bind_with (ClockRead.outside vm)
    rfl
  · rfl

end Kernel.Proofs.Direct.UserInstr.SystemOp
