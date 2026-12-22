import Kernel.Proofs.ClockRead
import Kernel.Spec.GrubBoot.Pci

namespace Kernel.Proofs.Direct.PrepMsr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev Cpu := X86.State Ram

inductive WriteAt : Addr → BitVec 32 → Addr → (Cpu → Cpu) → Prop where
  | star : WriteAt 0x2002f7 0xc0000081 0x0018000800000000
      (fun t => {t with IA32_STAR := 0x0018000800000000})
  | lstar : WriteAt 0x20030c 0xc0000082 0x207070 (fun t => {t with IA32_LSTAR := 0x207070})
  | fmask : WriteAt 0x20031a 0xc0000084 0x44700 (fun t => {t with IA32_FMASK := 0x44700})
  | fs : WriteAt 0x200325 0xc0000100 0 id
  | gs : WriteAt 0x20032c 0xc0000101 0 id

variable {pc v : Addr} {i : BitVec 32} {put : Cpu → Cpu}

theorem WriteAt.encoded (site : WriteAt pc i v put) : Encoded pc [0x0f,0x30] := by
  cases site <;> decide +kernel

def data {σ : Type} (s : X86.State σ) : Addr :=
  Runtime.concatBits (leftSize := 32) (rightSize := 32)
    (s.GPR[2].extractLsb' 0 32) (s.GPR[0].extractLsb' 0 32)

def prepared {σ : Type} (s : X86.State σ) (n : Nat) : X86.State σ :=
  {afterFetches (beforeFetch s) (n+1) with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 n)}

structure Hooks {σ : Type} [Bindings] (s : X86.State σ) (i : BitVec 32) (v : Addr)
    (put : X86.State σ → X86.State σ) : Prop where
  allowed : (Is_WRMSR_Allowed i.toNat v).run s = (.ok true,s)
  behavior : (WRMSR_Behavior i.toNat v).run s = (.ok v,s)
  commit : (MSR_write i.toNat v).run s = (.ok (),put s)

private def cleared : Segment :=
  match Set_Segment_Base 0 (mkNullSeg true) with
  | .ok x => x
  | .error _ => mkNullSeg false

private theorem cleared_eq : cleared = mkNullSeg true := by decide +kernel

theorem WriteAt.hooks (site : WriteAt pc i v put) (e : PlatformEnv) (h : Hardware)
    (p : Pci) (k : Nat) (s : Cpu) (fs : s.FS = mkNullSeg true) (gs : s.GS = mkNullSeg true) :
    letI := GrubBoot.bindings e h p k
    Hooks s i v put := by
  letI := GrubBoot.bindings e h p k
  cases site
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · refine ⟨rfl,rfl,?_⟩
    have eq : s = {s with FS := mkNullSeg true} := by rw [← fs]
    rw [eq]
    refine Eq.trans (b := (Except.ok (),{s with FS := cleared})) rfl ?_
    rw [cleared_eq]
    rfl
  · refine ⟨rfl,rfl,?_⟩
    have eq : s = {s with GS := mkNullSeg true} := by rw [← gs]
    rw [eq]
    refine Eq.trans (b := (Except.ok (),{s with GS := cleared})) rfl ?_
    rw [cleared_eq]
    rfl

section
variable [Bindings]

variable {σ : Type} [PhysicalMemory σ]

private theorem execute {write : X86.State σ → X86.State σ} (s : X86.State σ) (ds : Segment) (ip : Addr)
    (mode : Current_Mode.run s = (.ok .IA32e_Mode,s)) (ring : s.CPL = 0)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (idx : s.GPR[1].extractLsb' 0 32 = i) (value : data s = v)
    (hooks : Hooks {s with Next_IP := ip} i v write) :
    (Instructions.WRMSR ip (legacyContext ds)).run s =
      (.ok (),write {s with Next_IP := ip}) := by
  subst v
  let u := {s with Next_IP := ip}
  have ecx : (X86.Helpers.ECX : Runtime.SpecM X86.Exception (X86.State σ) _).run u = (.ok i,u) :=
    congrArg (fun x => (Except.ok x,u)) idx
  unfold Instructions.WRMSR
  spec_run_until [Current_Mode => mode]
  rw [show (s.CPL != 0) = false by rw [ring]; rfl]
  simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  spec_bind_rfl
  unfold Instructions.Operations.WRMSR
  spec_run_until [Serialize_Instructions => rfl, X86.Helpers.ECX => ecx,
    X86.Helpers.EDX => rfl, X86.Helpers.EAX => rfl]
  rw [show (u.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) = false by
    rw [show u.VMX_Operation_Mode = _ from vmx]; rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  spec_run [Is_WRMSR_Allowed => hooks.allowed, WRMSR_Behavior => hooks.behavior,
    MSR_write => hooks.commit]

private theorem select (s : X86.State σ) (ip : Addr) (ds : Segment) (mode : In64BitMode s) :
    (Decode_Legacy_1_Opcode_30 ip (legacyContext ds)).run s =
      (Instructions.WRMSR (BitVec.add ip 1#64) (legacyContext ds)).run s := by
  unfold Decode_Legacy_1_Opcode_30
  spec_bind_with mode
  spec_bind_rfl
  spec_bind_rfl!
  spec_bind_rfl
  exact specM_bind_pure_unit_run _ s

variable [translation : Translate_Linear_To_Physical.Semantics σ]

private theorem dispatch (s t : X86.State σ) (ip : Addr) (ds : Segment) (mode : In64BitMode t)
    (f : (Mem_Fetch ip 8).run s = (.ok 0x30,t)) :
    (Decode_Legacy_1 ip (legacyContext ds)).run s =
      some ((Decode_Legacy_1_Opcode_30 ip (legacyContext ds)).run t) := by
  unfold Decode_Legacy_1
  have noRex2 : (legacyContext ds).rex2_prefix_present = false := rfl
  rw [ite_eq_right (fun h => Bool.false_ne_true (noRex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ f,partialSpecM_liftTotal_bind_run _ _ mode]
  rfl

theorem wrmsr_step_of_hooks [events : Handle_Vectored_Event.Semantics σ] [mm : MemoryModel σ]
    {write : X86.State σ → X86.State σ} (s : X86.State σ)
    (ready : IRQ.Armed s) (ring : s.CPL = 0) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (idx : s.GPR[1].extractLsb' 0 32 = i) (value : data s = v)
    (hooks : Hooks (prepared s 2) i v write)
    (code : BytesAt s s.RIP [0x0f,0x30]) (limit : s.RIP.toNat + 2 ≤ mm.limit)
    (out : In64BitMode (write (prepared s 2)))
    (clear : (write (prepared s 2)).Repeat_String_Operation = false) :
    X86.Machine.step s translation events = some (.next (finishStep (write (prepared s 2)))) := by
  let t := afterFetches (beforeFetch s) 3
  have hf := MemoryModel.modelReady_fetchReady (s := s) ready.model
  have f : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok 0x30,t) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf (bytes := [0x0f,0x30]) code limit 1
      (by decide) (by decide)
  have md : In64BitMode t := in64BitMode_of_flatCode64 ready.cpu.cs ready.cpu.efer.lma
  have mode := currentMode_run t (MemoryModel.fetchReady_cr0 (MemoryModel.fetchReady_afterFetches hf 3)) ready.cpu.efer.lma
  have dec := dispatch _ _ _ s.DS md f
  have next : BitVec.add (BitVec.add s.RIP 1#64) 1#64 = BitVec.add s.RIP 2#64 :=
    BitVec.add_assoc s.RIP 1 1
  rw [select _ _ _ md, next, execute _ _ _ mode ring vmx idx value hooks] at dec
  have step := IRQ.Library.X86Proofs.step_none_legacy1 s (write (prepared s 2)) ready 0x30 []
    (by decide) code limit dec out
  rw [finishDecoded_of_clear _ _ clear] at step
  exact step

theorem wrmsr_step [mm : MemoryModel Ram] (site : WriteAt pc i v put) (s : Cpu)
    (ready : IRQ.Armed s) (ring : s.CPL = 0) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (idx : s.GPR[1].extractLsb' 0 32 = i) (value : data s = v)
    (hooks : Hooks (prepared s 2) i v put)
    (code : BytesAt s s.RIP [0x0f,0x30]) (limit : s.RIP.toNat + 2 ≤ mm.limit) :
    X86.Machine.step s = some (.next (finishStep (put (prepared s 2)))) := by
  have md := in64BitMode_of_flatCode64 ready.cpu.cs ready.cpu.efer.lma
  refine wrmsr_step_of_hooks s ready ring vmx idx value hooks code limit ?_ ?_
  · cases site <;> exact md.of_cs_lma_eq rfl rfl
  · cases site <;> exact ready.ready.repeatClear

end

end Kernel.Proofs.Direct.PrepMsr
