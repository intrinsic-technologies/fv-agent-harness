import Kernel.Proofs.Fetch
import Kernel.Proofs.DescriptorReadGdt
import X86Proofs.Step.Decode.Legacy1Opcode05
import X86Proofs.Step.Prefix

noncomputable section

namespace Kernel.Proofs.Direct.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def entryCS : Segment :=
  { kcs with
    descriptor := ((Runtime.InitializedBits.empty 64).writeSlice 0 52
      0xf9b000000ffff).writeSlice 53 11 5
    descriptor_high := (Runtime.InitializedBits.empty 64).writeSlice 0 32 0 }

theorem entryCS_mode {σ : Type} (s : X86.State σ) (hl : s.IA32_EFER.LMA = 1) :
    (Is_64Bit_Code_Segment entryCS).run s = (.ok true,s) := by
  unfold Is_64Bit_Code_Segment
  change (Except.ok (s.IA32_EFER.LMA == (1 : BitVec 1) && true && true && true),s) = _
  rw [hl]
  rfl

theorem entryCS_flat : FlatCode64 entryCS := by
  refine ⟨fun _ hl => entryCS_mode _ hl,fun s off hl => ?_⟩
  unfold Compute_Linear_Address
  rw [specM_bind_run _ _ (entryCS_mode s hl)]
  rfl

def entrySS (old : Segment) : Segment :=
  { DescriptorRead.kss with descriptor_high := old.descriptor_high.writeSlice 0 32 0 }

theorem loaded_entryCS :
    DescriptorRead.loaded entryCS 8 0x00af9b000000ffff = kcs := rfl

theorem loaded_entrySS (old : Segment) :
    DescriptorRead.loaded (entrySS old) 16 0x00cf93000000ffff = DescriptorRead.kss := rfl

theorem entrySS_of_high {old : Segment}
    (high : old.descriptor_high = Runtime.InitializedBits.ofValue 0) :
    entrySS old = DescriptorRead.kss := by
  unfold entrySS
  rw [high]
  rfl

def entryFlags (f : Addr) : Addr := (f &&& ~~~(0x44700#64)) ||| 2

def enter (s : BusCpu) (ip : Addr) : BusCpu :=
  { s with
    Next_IP := ip
    GPR := Vector.set (Vector.set s.GPR (gprIndex 1) ip) (gprIndex 11) s.RFLAGS
    RFLAGS := entryFlags s.RFLAGS
    RIP := Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip
    Branch_Taken := true
    CS := entryCS
    SS := entrySS s.SS
    CPL := 0 }

structure Installed (s : BusCpu) : Prop where
  sce : s.IA32_EFER.SCE = 1
  star : s.IA32_STAR = 0x0018000800000000
  lstar : s.IA32_LSTAR = Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip
  mask : s.IA32_FMASK = 0x44700

variable {s : BusCpu}

theorem enter_mode (s : BusCpu) (ip : Addr) (hl : s.IA32_EFER.LMA = 1) :
    In64BitMode (enter s ip) :=
  in64BitMode_of_flatCode64 (show FlatCode64 (enter s ip).CS from entryCS_flat) hl

theorem enter_masked (s : BusCpu) (ip : Addr) :
    ((enter s ip).RFLAGS.extractLsb' 9 1) = 0 := by
  change (entryFlags s.RFLAGS).extractLsb' 9 1 = 0
  unfold entryFlags
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : i = 0 := by omega
  subst i
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,BitVec.getLsbD_and]
  cases s.RFLAGS.getLsbD (9 + 0) <;> rfl

theorem far (s : BusCpu) (cs : Segment) (target : Addr)
    (cr0 : s.CR0 = 0x80010033#64) (lma : s.IA32_EFER.LMA = 1) :
    (Branch_Far cs target).run s =
      (.ok (),{s with
        CS := cs, RIP := target, Branch_Taken := true,
        CPL := Runtime.Unsigned (Segment_Selector.RPL cs.selector)}) := by
  let z := {s with CS := cs, RIP := target, Branch_Taken := true}
  have m := currentMode_run z (show Prelude.CR0.ProtectedModePaging s.CR0 from
    by rw [cr0]; exact ⟨rfl,rfl⟩) lma
  unfold Branch_Far
  iterate 3 spec_bind_rfl
  spec_bind_with m
  rfl

theorem cet_off (s : BusCpu) (cr4 : s.CR4 = 0x620#64) : CR4.CET.run s = (.ok 0,s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.CET s.CR4),s) = _
  rw [cr4]
  rfl

variable [inst : Bindings]

theorem syscall_op (machine : Walk.Machine inst s) (msr : Installed s) (user : s.CPL = 3) :
    Instructions.Operations.SYSCALL.run s = (.ok (),enter s s.Next_IP) := by
  have can := (isCanonicalWrtPagingMode_zero_run s Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip true).trans
    (machine.canonical_low _ 1 (by decide) (by decide) true)
  let z := {s with
    CR0 := 0x80010033#64, CR4 := 0x620#64, CPL := 3,
    IA32_EFER := {s.IA32_EFER with LMA := 1},
    IA32_STAR := 0x0018000800000000, IA32_LSTAR := Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip, IA32_FMASK := 0x44700}
  have eq : z = s := by
    dsimp only [z]
    rw [← machine.cr0,← machine.cr4,← user,← machine.lma,← msr.star,← msr.lstar,← msr.mask]
  have fred : CR4.FRED.run s = (.ok 0,s) := by
    change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.FRED s.CR4),s) = _
    rw [machine.cr4]
    rfl
  rw [← eq] at can fred ⊢
  unfold Instructions.Operations.SYSCALL
  spec_bind_with fred
  spec_bind_with (get_run z)
  spec_bind_with can
  spec_bind_with (get_run z)
  have sel : Segment_Selector.setRPL (Runtime.sliceInclusive z.IA32_STAR 47 32) 0 = 8 := by
    rw [eq,msr.star]
    rfl
  dsimp only
  rw [sel]
  iterate 15 spec_bind_with rfl
  have first : (CET.Is_Shadow_Stack_Enabled 3).run z = (.ok false,z) := by
    unfold CET.Is_Shadow_Stack_Enabled
    spec_run [CR4.CET => cet_off z rfl]
  spec_bind_with first
  iterate 8 spec_bind_with rfl
  let u := {z with
    GPR := Vector.set (Vector.set z.GPR (gprIndex 1) z.Next_IP) (gprIndex 11) z.RFLAGS
    RFLAGS := entryFlags z.RFLAGS}
  spec_bind_with (far u entryCS Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip rfl rfl)
  let v := {u with CS := entryCS, RIP := Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip, Branch_Taken := true, CPL := 0}
  have shadow : (CET.Is_Shadow_Stack_Enabled 0).run v = (.ok false,v) := by
    unfold CET.Is_Shadow_Stack_Enabled
    spec_run [CR4.CET => cet_off v rfl]
  have endbr : (Is_End_Branch_Enabled 0).run v = (.ok false,v) := by
    unfold Is_End_Branch_Enabled
    spec_run [CR4.CET => cet_off v rfl]
  spec_bind_with (get_run v)
  spec_bind_with shadow
  spec_bind_with (get_run v)
  spec_bind_with endbr
  spec_bind_with (get_run v)
  have star : v.IA32_STAR = 0x0018000800000000#64 := rfl
  rw [star]
  iterate 42 spec_bind_with rfl
  dsimp only
  rfl

theorem syscall_run (machine : Walk.Machine inst s) (msr : Installed s)
    (user : s.CPL = 3) (cs : FlatCode64 s.CS) (ip : Addr) (ctx : Instruction_Context)
    (free : ctx.lock_prefix_present = false) :
    (Instructions.SYSCALL ip ctx).run s = (.ok (),enter s ip) := by
  have size : Data_Size_Of_Current_Mode.run s = (.ok 64,s) := by
    unfold Data_Size_Of_Current_Mode
    spec_bind_with (get_run s)
    spec_bind_with (cs.is64Bit s machine.lma)
    rfl
  have fred : CR4.FRED.run s = (.ok 0,s) := by
    change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.FRED s.CR4),s) = _
    rw [machine.cr4]
    rfl
  unfold Instructions.SYSCALL
  spec_bind_with size
  rw [free]
  spec_bind_with (in64BitMode_of_flatCode64 cs machine.lma)
  spec_bind_with fred
  spec_bind_with (get_run s)
  rw [msr.sce]
  spec_bind_rfl
  exact syscall_op (s := {s with Next_IP := ip}) (machine.transfer rfl)
    ⟨msr.sce,msr.star,msr.lstar,msr.mask⟩ user

theorem decode_syscall (machine : Walk.Machine inst s) (msr : Installed s)
    (user : s.CPL = 3) (cs : FlatCode64 s.CS) (features : DecoderFeatures s)
    (ip : Addr) (ctx : Instruction_Context) (free : ctx.lock_prefix_present = false) :
    (Decode_Legacy_1_Opcode_05 ip ctx).run s = (.ok (),enter s (ip + 1)) := by
  rw [decodeLegacy1Opcode05_run_of_syscall s ip ctx
    (in64BitMode_of_flatCode64 cs machine.lma) features]
  exact syscall_run machine msr user cs _ ctx free

end Kernel.Proofs.Direct.SysTransition
