import Harness.Proofs.WitnessEntryCache
import Harness.Proofs.WitnessEntryWalk

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24576
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness.Entry

open X86 X86.Machine X86.Helpers X86Proofs Harness.Spec.Runtime Low
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.Statement
open scoped X86.Runtime.Syntax

variable {sb : StaticPlatformBindings}

private theorem cpuid (ok : sb.ValidForLayout c6iMetalLayout) (s : Cpu) (l i : BitVec 32) :
    ∃ v, (@Get_CPUID_Value Uart.Bus sb.processor.cpuidBinding l i).run s = (.ok v,s) ∧
      (@Get_CPUID_Value Ram sb.processor.cpuidBinding l i).run (raw s) = (.ok v,raw s) := by
  obtain ⟨v,h⟩ := ok.2.2.2.1 l i (raw s)
  refine ⟨v,?_,h⟩
  change (@Get_CPUID_Value Ram sb.processor.cpuidBinding l i).run (raw s) = _ at h
  rw [getCPUIDValue_eq] at h ⊢
  have x := congrArg Prod.fst h
  exact Prod.ext x rfl

private theorem caps (ok : sb.ValidForLayout c6iMetalLayout) (s : Cpu) :
    letI := sb.processor.cpuidBinding (σ := Uart.Bus)
    (CPUID_Leaf_Available 1 0).run s = (.ok true,s) ∧
    ∃ ax bx cx dx, (Get_CPUID_Value 1 0).run s = (.ok (ax,bx,cx,dx),s) ∧
      (Runtime.BitSlice.get dx 12 1 == 1) = true ∧ (Runtime.BitSlice.get dx 16 1 == 1) = true := by
  letI := sb.processor.cpuidBinding (σ := Uart.Bus)
  letI := sb.processor.cpuidBinding (σ := Ram)
  obtain ⟨⟨mx,u,v,w⟩,b0,r0⟩ := cpuid ok s 0 0
  obtain ⟨⟨ax,bx,cx,dx⟩,b1,r1⟩ := cpuid ok s 1 0
  obtain ⟨a,ba,ra⟩ : ∃ a, (CPUID_Leaf_Available 1 0).run s = (.ok a,s) ∧
      (CPUID_Leaf_Available 1 0).run (raw s) = (.ok a,raw s) := by
    unfold CPUID_Leaf_Available
    erw [specM_bind_run _ _ b0,specM_bind_run _ _ r0]
    dsimp only
    split <;> exact ⟨_,rfl,rfl⟩
  have mt := ok.2.2.2.2.1.2.2.2.2.2.1 (raw s)
  have pt := ok.2.2.2.2.1.2.2.2.2.2.2.1 (raw s)
  simp only [CPUID_MTRR,CPUID_PAT,Read_CPUID_Feature,CPUID_MTRR_Encoding,CPUID_PAT_Encoding] at mt pt
  rw [specM_bind_run _ _ ra] at mt pt
  cases a
  · change Except.ok false = _ at mt
    cases mt
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at mt pt
  rw [specM_bind_run _ _ r1] at mt pt
  refine ⟨ba,ax,bx,cx,dx,b1,?_,?_⟩
  · exact Except.ok.inj mt
  · exact Except.ok.inj pt

theorem lookup (ok : sb.ValidForLayout c6iMetalLayout) (s : Cpu) (h : Registers s) :
    @Bindings.MemoryType.lookup _ sb.processor sb.memoryType sb.cacheControl s base 0 =
      .ok .Memory_Type_Write_Back := by
  letI : MemoryType.Config := sb.memoryType
  letI : Bindings.CacheControl := sb.cacheControl
  letI : X86.Config := sb.processor.config
  letI := sb.processor.cpuidBinding (σ := Uart.Bus)
  letI := sb.processor.processorTypeBinding
  letI := sb.processor.cacheControlBinding (σ := Uart.Bus)
  have lo : 46 ≤ sb.processor.config.Max_Physical_Address := ok.2.1
  have hi := ok.2.2.1
  have mx : (liftM (Config.Read.Max_Physical_Address (exception := Empty)) :
      Runtime.SpecM Empty Cpu Int).run s = (.ok sb.processor.config.Max_Physical_Address,s) := by
    show (Config.Read.Max_Physical_Address,s) = _
    unfold Config.Read.Max_Physical_Address
    rw [show (Config.Value.Max_Physical_Address.value : Int) = sb.processor.config.Max_Physical_Address from rfl]
    have r : Runtime.inRange sb.processor.config.Max_Physical_Address 32 52 = true := by
      simp only [Runtime.inRange, Bool.and_eq_true,decide_eq_true_eq]; omega
    simp only [Config.Check.Max_Physical_Address, Runtime.assert, r]
    rfl
  obtain ⟨av,ax,bx,cx,dx,val,mtrr,pat⟩ := caps ok s
  let atom := __Implements_Processor_Type.Binding.call __Processor_Type.Atom
  have family : (liftM (__Implements_Processor_Type __Processor_Type.Atom) :
      Runtime.SpecM Empty Cpu Bool).run s = (.ok atom,s) := rfl
  have cap : IA32_MTRRCAP.run s = (.ok 0x508,s) := by
    change (Except.ok sb.memoryType.mtrrCap,s) = _
    rw [ok.2.2.2.2.2.1]; rfl
  have read : Emulate_Memory.Read_Type_Inputs.run s =
      (.ok (parameters s sb.processor.config.Max_Physical_Address atom),s) := by
    unfold Emulate_Memory.Read_Type_Inputs
    rw [specM_bind_run _ _ family,specM_bind_run _ _ cap,specM_bind_run _ _ mx,
      specM_bind_run _ _ av,ite_eq_left rfl,specM_bind_run _ _ val]
    unfold parameters
    let eq2 {α : Type} (f : Bool → Bool → α) {x y} (u : x = true) (v : y = true) : f x y = f true true := by rw [u,v]
    exact eq2 (fun x y => (Except.ok (ε := Runtime.Error Empty) (α := Memory_Type_Inputs)
      ⟨0x508,s.IA32_MTRR_DEF_TYPE,s.IA32_PAT,s.MTRR_Fixed,s.MTRR_Base,s.MTRR_Mask,
        sb.processor.config.Max_Physical_Address,s.CR0,atom,x,y,
        s.IA32_SMRR_PHYSBASE,s.IA32_SMRR_PHYSMASK,s.«SMM::In_SMM»⟩,s)) mtrr pat
  change ((Get_Memory_Type base 0).run s).1 = _
  unfold Get_Memory_Type
  rw [specM_bind_run _ _ read]
  change ((Resolve_Memory_Type (parameters s sb.processor.config.Max_Physical_Address atom) base 0).run s).1 = _
  unfold Resolve_Memory_Type
  rw [writeBack h lo hi]
  rfl

end JobChannel.HTTPS.Agent.Witness.Entry
