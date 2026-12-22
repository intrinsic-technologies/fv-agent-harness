import Harness.Proofs.KernelSupport.KernelRamModel
import Kernel.Spec.Uart

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax

abbrev Cpu := X86.State Uart.Bus

def raw (s : Cpu) : RamState := { s with external := s.external.ram }

def visible (m : Uart.Bus) : Ram :=
  let p := Uart.page.base + 5
  if (m.ram[p]?).isSome then m.ram.insert p m.status else m.ram

theorem bus_read (m : Uart.Bus) (a : BitVec 64) :
    PhysicalMemory.read m a = (visible m)[a]? := by
  simp only [PhysicalMemory.read,visible,beq_iff_eq]
  by_cases h : a = Uart.page.base + 5
  · subst a
    rw [ite_eq_left rfl]
    cases e : m.ram[Uart.page.base + 5]? with
    | none => exact e.symm
    | some _ => simp only [Option.isSome_some,ite_true,Std.ExtHashMap.getElem?_insert,
        BEq.rfl,Option.map_some]
  · rw [ite_eq_right h]
    split
    · rw [Std.ExtHashMap.getElem?_insert,ite_eq_right (mt beq_iff_eq.mp (Ne.symm h))]
    · rfl

theorem bus_translateLinearToPhysical_run [instBindings : X86.Machine.Bindings]
    (s t : Cpu) (linear : Address_Translation)
    (access : Memory_Access_Type) (translation : Translation)
    (hcr0 : Prelude.SupportedIntegerCR0 s.CR0)
    (hsplit : (Is_Linear_Access_Split_Across4KB_Pages linear.linear_address linear.num_bytes).run s =
      (.ok false, s))
    (htranslate : (Translate linear access).run s = (.ok translation, t)) :
    (Translate_Linear_To_Physical linear access).run s =
      (.ok (singleTranslation linear translation), t) := by
  have hpg : (X86.CR0.PG : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run s = (.ok 1, s) := by
    rw [cr0PG_run, supportedIntegerCR0_extractLsb_pg hcr0]
  have hpe : (X86.CR0.PE : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run s = (.ok 1, s) := by
    rw [cr0PE_run, supportedIntegerCR0_extractLsb_pe hcr0]
  unfold Translate_Linear_To_Physical
  rw [specM_bind_run _ _ hpg]
  simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run _ _ hpe]
  simp only [BitVec.reduceBEq, x86_runtime, pure_bind]
  rw [specM_bind_run _ _ hsplit]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run _ _ htranslate]
  rfl

theorem bus_translateLinearToPhysical_run_of_split [instBindings : X86.Machine.Bindings]
    (s t u : Cpu) (linear : Address_Translation)
    (access : Memory_Access_Type) (first second : Translation)
    (hcr0 : Prelude.SupportedIntegerCR0 s.CR0)
    (hsplit : (Is_Linear_Access_Split_Across4KB_Pages linear.linear_address linear.num_bytes).run s =
      (.ok true, s))
    (hfirst : (Translate (firstPageAccess linear) access).run s = (.ok first, t))
    (hsecond : (Translate (secondPageAccess linear) access).run t = (.ok second, u)) :
    (Translate_Linear_To_Physical linear access).run s =
      (.ok (splitTranslation linear first second), u) := by
  have hpg : (X86.CR0.PG : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run s = (.ok 1, s) := by
    rw [cr0PG_run, supportedIntegerCR0_extractLsb_pg hcr0]
  have hpe : (X86.CR0.PE : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run s = (.ok 1, s) := by
    rw [cr0PE_run, supportedIntegerCR0_extractLsb_pe hcr0]
  unfold Translate_Linear_To_Physical
  rw [specM_bind_run _ _ hpg]
  simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run _ _ hpe]
  simp only [BitVec.reduceBEq, x86_runtime, pure_bind]
  rw [specM_bind_run _ _ hsplit]
  simp only [↓reduceIte]
  change (do
    let tr1 ← Translate (firstPageAccess linear) access
    let tr2 ← Translate (secondPageAccess linear) access
    pure (splitTranslation linear tr1 tr2) :
      X86.Runtime.SpecM X86.Exception Cpu Address_Translation).run s = _
  rw [specM_bind_run _ _ hfirst, specM_bind_run _ _ hsecond]
  rfl

theorem bus_isEPTEnabled_run (s : Cpu) :
    Is_EPT_Enabled.run s = (.ok false, s) := by
  change (Except.ok (strictAnd (s.VMX_Operation_Mode == .VMX_Non_Root) false), s) = _
  cases s.VMX_Operation_Mode <;> rfl

private theorem strictAnd_false (b : Bool) : strictAnd b false = false := by
  cases b <;> rfl

theorem bus_hlatIsAddressEnabled_run (s : Cpu) (address : BitVec 64) :
    (HLAT.Is_Address_Enabled address).run s = (.ok false, s) := by
  unfold HLAT.Is_Address_Enabled
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map,
    StateT.get, pure, ExceptT.bindCont, VM_Exec_Controls3, liftNoSourceException_eq, ExceptT.adapt,
    VM_Exec_Controls3.Binding.call, ExceptT.pure, StateT.pure, BitVec.ofNat_eq_ofNat, Int.toNat_one,
    Except.mapError, HAnd.hAnd, AndOp.and, BitVec.reduceBEq, strictAnd_false, Bool.false_eq_true,
    ↓reduceIte]

theorem bus_physicalMemReadPTW64_run [instBindings : X86.Machine.Bindings]
    (s : Cpu) (hsmrr : Prelude.SMRRUnblocked instBindings s) (la pa : BitVec 64)
    (pat : BitVec 3) (level : Paging_Level_Type) (bytes : Nat → UInt8)
    (h : ∀ i, i < 8 → PhysicalMemory.read s.external (pa + BitVec.ofNat 64 i) = some (bytes i)) :
    (Physical_Mem_Read_PTW la pa 64 pat level).run s =
      (.ok (assembleBytes 64 8 bytes), s) := by
  have hext : (Physical_Mem_Read_PTW.Binding.call la pa 64 pat level :
      X86.Runtime.SpecM X86.Exception Cpu (BitVec 64)).run s =
      (.ok (assembleBytes 64 8 bytes), s) := by
    refine (specM_bind_run _ _ (bus_isEPTEnabled_run s)).trans ?_
    exact readBytes_run 8 _ bytes s hsmrr h
  unfold Physical_Mem_Read_PTW
  simp only [x86_runtime, show (0 : Int) ≤ 64 by decide, decide_true]
  simp only [bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.run,
    ExceptT.mk, ExceptT.bindCont, StateT.bind, StateT.pure,
    tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch]
  change Physical_Mem_Read_PTW.Binding.call la pa 64 pat level s = _ at hext
  rw [hext]
  rfl

theorem bus_checkProtectionKeyAccessViolation_run (s : Cpu) (hcr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (linear : Address_Translation) (access : Memory_Access_Type) (key : BitVec 4) :
    (Check_Protection_Key_Access_Violation linear access key true).run s = (.ok (), s) := by
  unfold Check_Protection_Key_Access_Violation
  split
  · rfl
  · dsimp only []
    have hpke : X86.CR4.PKE.run s = (.ok (0#1), s) := by
      simp [X86.CR4.PKE, x86_runtime, bind, pure, get, getThe, ExceptT.bind, ExceptT.pure,
        ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.bind, StateT.pure, MonadStateOf.get,
        StateT.get, Functor.map, StateT.map, Bind.bind, ExceptT.lift, liftM, monadLift,
        MonadLift.monadLift, (supportedIntegerCR4_extractLsb_pke hcr4)]
    refine (specM_bind_run _ _ hpke).trans ?_
    repeat spec_bind_rfl!
    rfl

theorem bus_getMemoryType_run [instBindings : X86.Machine.Bindings]
    (s : Cpu) (hmt : Prelude.WriteBackMemoryType instBindings s 0)
    (address : BitVec 64) (haddr : address.toNat < 2^32) :
    (Get_Memory_Type address 0).run s = (.ok .Memory_Type_Write_Back, s) :=
  (getMemoryType_readOnly address 0).run_of_result (hmt address haddr)

theorem bus_physicalMemFetch_run [instBindings : X86.Machine.Bindings]
    (physical : Address_Translation) (s : Cpu) (hsmrr : Prelude.SMRRUnblocked instBindings s)
    (byte : UInt8) (h : PhysicalMemory.read s.external physical.translation1.physical_address = some byte) :
    (Physical_Mem_Fetch (σ := Uart.Bus) physical).run s = (.ok byte.toBitVec, s) := by
  unfold Physical_Mem_Fetch X86.__Physical_Mem_Fetch
  apply specM_liftNoSourceException_run
  change (do
    let result ← Bindings.PhysicalAccess.readPhysicalByte physical.translation1.physical_address
    pure result.toBitVec).run s = _
  rw [specM_bind_run _ _ (readPhysicalByte_run s hsmrr _ byte h)]
  rfl

end JobChannel.HTTPS.Agent.Low
