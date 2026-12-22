import Kernel.Proofs.UserStateTree
import Kernel.Proofs.NmiContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Spec.Execution

structure System (x : RamState) : Prop extends Cache.Firmware x where
  cr4 : x.CR4 = 0x620
  xcr0 : x.XCR0 = 1
  efer : x.IA32_EFER = { SCE := 1, LME := 1, LMA := 1, NXE := 1 }
  star : x.IA32_STAR = 0x0018000800000000
  lstar : x.IA32_LSTAR = Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip
  fmask : x.IA32_FMASK = 0x44700
  dr7 : x.DR7 = 0x400
  mxcsrMask : x.FXSAVE_MXCSR_Mask = 0x0000ffff
  gdtr : x.GDTR = { base := 0x1200000, limit := 63 }
  idtr : x.IDTR = { base := 0x1201000, limit := 511 }
  tr : x.TR = DescriptorRead.ktr
  ldtr : x.LDTR = mkNullSeg false

structure User (x : RamState) : Prop where
  cpl : x.CPL = 3
  cs : x.CS.selector.extractLsb' 0 2 = 3
  flat : FlatCode64 x.CS
  iopl : x.RFLAGS.extractLsb' 12 2 = 0
  active : x.Thread_Status = .THREAD_ACTIVE
  vmx : x.VMX_Operation_Mode = .Outside_VMX_Operation

structure OnSlot (s : Fin 16) (b : PlatformState) : Prop where
  root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s
  image : Image b.cpu.external
  system : System b.cpu
  user : User b.cpu

variable {x y : RamState} {m : Ram} {s : Fin 16} {w : InitialWorld}
variable {e : PlatformEnv} {b c : PlatformState}

theorem System.boot (hb : Booted pin w e b) : System b.cpu := by
  obtain ⟨d,hd,_⟩ := (entry hb).memory
  have desc : DescriptorRead.Tables (input e b) := (Nmi.Context.boot hb).tables
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,desc.gdtr,desc.idtr,desc.tr,?_⟩
  all_goals rw [boot_entry_eq hb hd]
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals rfl

structure Preserves (x y : RamState) : Prop where
  registers : SystemRegistersEq x y
  pat : y.IA32_PAT = x.IA32_PAT
  deft : y.IA32_MTRR_DEF_TYPE = x.IA32_MTRR_DEF_TYPE
  fixed : y.MTRR_Fixed = x.MTRR_Fixed
  base : y.MTRR_Base = x.MTRR_Base
  mask : y.MTRR_Mask = x.MTRR_Mask
  mxcsrMask : y.FXSAVE_MXCSR_Mask = x.FXSAVE_MXCSR_Mask

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserves.refl (x : RamState) : Preserves x x :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem System.transfer (h : System x) (f : Preserves x y) : System y := by
  obtain ⟨cr0,_,cr4,xcr0,efer,star,lstar,fmask,gdtr,idtr,tr,ldtr,dr7⟩ := f.registers
  exact ⟨⟨cr0.trans h.cr0,f.pat.trans h.pat,f.deft.trans h.deft,f.fixed.trans h.fixed,
    f.base.trans h.base,f.mask.trans h.mask⟩,cr4.trans h.cr4,xcr0.trans h.xcr0,
    efer.trans h.efer,star.trans h.star,lstar.trans h.lstar,fmask.trans h.fmask,
    dr7.trans h.dr7,f.mxcsrMask.trans h.mxcsrMask,gdtr.trans h.gdtr,idtr.trans h.idtr,
    tr.trans h.tr,ldtr.trans h.ldtr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem OnSlot.transfer (h : OnSlot s b) (regs : Preserves b.cpu c.cpu)
    (mem : Frame Protected b.cpu.external c.cpu.external) (usr : User c.cpu) : OnSlot s c :=
  ⟨regs.registers.2.1.trans h.root,h.image.frame mem,h.system.transfer regs,usr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem OnSlot.raise (h : OnSlot s b) (sig : Option AsyncSignal) : OnSlot s (raiseSignal sig b) := by
  rcases sig with _ | (_ | _)
  · exact h
  all_goals
    exact h.transfer
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
      (Frame.refl _) ⟨h.user.cpl,h.user.cs,h.user.flat,h.user.iopl,h.user.active,h.user.vmx⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem OnSlot.active (h : OnSlot s b) : c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some s := by
  rw [h.root]
  have all : ∀ i : Fin 16, c6iMetalLayout.activeSlotOfCR3 (c6iMetalLayout.slotPml4 i) =
      some i := by decide
  exact all s

omit [Kernel.Proofs.NetworkConfig] in
theorem OnSlot.supervisor (h : OnSlot s b) : SlotSupervisor.Branch b.cpu.external s :=
  (h.image.slots s).supervisor

omit [Kernel.Proofs.NetworkConfig] in
theorem OnSlot.holds (h : OnSlot s b) : SlotMap.Holds b.cpu.external s :=
  (h.image.slots s).holds

omit [Kernel.Proofs.NetworkConfig] in
theorem OnSlot.confined (h : OnSlot s b) : userMappingsConfined b s := h.holds.confined

omit [Kernel.Proofs.NetworkConfig] in
theorem OnSlot.walk (h : OnSlot s b) (i j k l : Fin 512) :
    walkUserIndices b.cpu.external b.cpu.CR3 i j k l =
      .ok (SlotMap.lookup b.cpu.external s i j k l) := by
  rw [h.root]
  exact h.holds.walk i j k l

omit [Kernel.Proofs.NetworkConfig] in
theorem OnSlot.tables (h : OnSlot s b) (e : PlatformEnv) : DescriptorRead.Tables (input e b) := by
  refine ⟨h.system.gdtr,h.system.idtr,h.system.tr,?_,h.image.installed⟩
  change b.cpu.LDTR.descriptor_valid.isSome
  rw [h.system.ldtr]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem OnSlot.machine (h : OnSlot s b) (he : EnvValid c6iMetalLayout e) :
    Walk.Machine (bindAt e b) (input e b) := by
  have bound := (BootPT.slot_bounds s).2
  have f := h.system
  refine ⟨⟨f.cr0,f.pat,f.deft,f.fixed,f.base,f.mask⟩,⟨e,he,rfl,rfl⟩,f.cr4,?_,?_,?_,?_⟩
  · change b.cpu.IA32_EFER.NXE = 1
    rw [f.efer]
  · change b.cpu.IA32_EFER.LME = 1
    rw [f.efer]
  · change b.cpu.IA32_EFER.LMA = 1
    rw [f.efer]
  · change b.cpu.CR3.toNat < 2^38
    rw [h.root]
    omega

end Kernel.Proofs.Direct.UserState
