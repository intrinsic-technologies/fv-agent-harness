import Harness.Proofs.WitnessRamCacheRange
import Harness.Proofs.WitnessEntryControls

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.BootInduct

open X86 X86.Machine X86.Helpers X86Proofs Harness.Spec.Runtime Low
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.Statement Witness.Entry
open scoped X86.Runtime.Syntax

def RamActive [b : Bindings] (s : Cpu) : Prop :=
  ∀ a : Word, RamAddress a →
    @Bindings.MemoryType.lookup _ b.processor b.memoryType b.cacheControl s a 0 =
      .ok .Memory_Type_Write_Back

namespace RamActive
section
variable [b : Bindings] {s t : Cpu}

private theorem leaf : ReadOnly SameControls (CPUID_Leaf_Available (σ := Uart.Bus) 1 0) := by
  unfold CPUID_Leaf_Available
  refine ReadOnly.bind (getCPUIDValue_readOnly _ _ _) ?_
  rintro ⟨a,x,y,z⟩
  dsimp only
  split <;> exact ReadOnly.pure _

private theorem parametersAt (lo : 46 ≤ b.processor.config.Max_Physical_Address)
    (hi : b.processor.config.Max_Physical_Address ≤ 52) (cap : b.memoryType.mtrrCap = 0x508)
    (known : ((Get_Memory_Type base 0).run s).1 = .ok .Memory_Type_Write_Back) :
    ∃ atom, Emulate_Memory.Read_Type_Inputs.run s =
      (.ok (parameters s b.processor.config.Max_Physical_Address atom),s) := by
  have mx : (liftM (Config.Read.Max_Physical_Address (exception := Empty)) :
      Runtime.SpecM Empty Cpu Int).run s = (.ok b.processor.config.Max_Physical_Address,s) := by
    show (Config.Read.Max_Physical_Address,s) = _
    unfold Config.Read.Max_Physical_Address
    rw [show (Config.Value.Max_Physical_Address.value : Int) = b.processor.config.Max_Physical_Address from rfl]
    have r : Runtime.inRange b.processor.config.Max_Physical_Address 32 52 = true := by
      simp only [Runtime.inRange,Bool.and_eq_true,decide_eq_true_eq]; omega
    simp only [Config.Check.Max_Physical_Address, Runtime.assert,r]
    rfl
  let atom := __Implements_Processor_Type.Binding.call __Processor_Type.Atom
  have family : (liftM (__Implements_Processor_Type __Processor_Type.Atom) :
      Runtime.SpecM Empty Cpu Bool).run s = (.ok atom,s) := rfl
  have capacity : IA32_MTRRCAP.run s = (.ok 0x508,s) := by
    rw [←cap]; rfl
  unfold Get_Memory_Type at known
  cases read : Emulate_Memory.Read_Type_Inputs.run s with
  | mk res t =>
    cases res with
    | error e =>
      rw [specM_bind_run_error _ _ read] at known
      contradiction
    | ok u =>
      rw [specM_bind_run _ _ read] at known
      unfold Emulate_Memory.Read_Type_Inputs at read
      rw [specM_bind_run _ _ family,specM_bind_run _ _ capacity,specM_bind_run _ _ mx] at read
      have av := leaf.run_eq s
      cases eq : (CPUID_Leaf_Available 1 0 |>.run s).1 with
      | error e =>
        rw [eq] at av
        rw [specM_bind_run_error _ _ av] at read
        cases read
      | ok a =>
        rw [eq] at av
        rw [specM_bind_run _ _ av] at read
        cases a
        · cases read
          contradiction
        rw [ite_eq_left rfl] at read
        have val := (getCPUIDValue_readOnly b.processor.cpuid 1 0).run_eq s
        cases res : (Get_CPUID_Value 1 0 |>.run s).1 with
        | error e =>
          erw [res] at val
          rw [specM_bind_run_error _ _ val] at read
          cases read
        | ok tup =>
          obtain ⟨ax,bx,cx,dx⟩ := tup
          erw [res] at val
          rw [specM_bind_run _ _ val] at read
          let sample (m p : Bool) : Memory_Type_Inputs :=
            {parameters s b.processor.config.Max_Physical_Address atom with
              CPUID_MTRR := m, CPUID_PAT := p}
          change (Except.ok (sample (Runtime.BitSlice.get dx 12 1 == 1)
            (Runtime.BitSlice.get dx 16 1 == 1)),s) = _ at read
          generalize (Runtime.BitSlice.get dx 12 1 == 1) = m at read
          generalize (Runtime.BitSlice.get dx 16 1 == 1) = p at read
          cases read
          cases m <;> cases p
          · contradiction
          · contradiction
          · contradiction
          · exact ⟨atom,rfl⟩

theorem of_lookup (lo : 46 ≤ b.processor.config.Max_Physical_Address)
    (hi : b.processor.config.Max_Physical_Address ≤ 52) (cap : b.memoryType.mtrrCap = 0x508)
    (h : Registers s) (known : ((Get_Memory_Type base 0).run s).1 = .ok .Memory_Type_Write_Back) :
    RamActive s := by
  obtain ⟨atom,read⟩ := parametersAt lo hi cap known
  intro a addr
  change ((Get_Memory_Type a 0).run s).1 = _
  unfold Get_Memory_Type
  rw [specM_bind_run _ _ read]
  change ((Resolve_Memory_Type (parameters s b.processor.config.Max_Physical_Address atom) a 0).run s).1 = _
  unfold Resolve_Memory_Type
  rw [addr.select h lo hi]
  rfl
end

theorem of_registers {sb : StaticPlatformBindings} (ok : sb.ValidForLayout c6iMetalLayout)
    (tsc : BitVec 64) {s : Cpu} (h : Registers s) : @RamActive (mkStepBindings sb tsc) s := by
  letI := mkStepBindings sb tsc
  refine of_lookup ok.2.1 ok.2.2.1 ?_ h (Witness.Entry.lookup ok s h)
  change sb.memoryType.mtrrCap = _
  rw [ok.2.2.2.2.2.1]
  rfl
end RamActive

end JobChannel.HTTPS.Agent.BootInduct
