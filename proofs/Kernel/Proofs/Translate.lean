import Kernel.Proofs.MemoryType
import Kernel.Proofs.Walk
import Kernel.Proofs.BootPaths
import Kernel.Proofs.PageAccess
import X86Proofs.Step.FixedPart

namespace Kernel.Proofs.Direct.Walk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

def PlatformControls (inst : Bindings) : Prop :=
  ∃ e : PlatformEnv, EnvValid c6iMetalLayout e ∧
    inst.processor = e.staticBindings.processor ∧ inst.memoryType = e.staticBindings.memoryType

structure Machine (inst : Bindings) (s : BusCpu) : Prop extends Cache.Firmware s where
  env : PlatformControls inst
  cr4 : s.CR4 = 0x620#64
  nxe : s.IA32_EFER.NXE = 1
  lme : s.IA32_EFER.LME = 1
  lma : s.IA32_EFER.LMA = 1
  cr3 : s.CR3.toNat < 2^38

variable [inst : Bindings] {s : BusCpu} {l : Address_Translation} {p : Addr}

theorem PlatformControls.features (h : PlatformControls inst) {σ : Type} (t : X86.State σ)
    (f : CPUID_Feature) : ∃ v, Prelude.ReportsCPUFeature inst.processor t f v := by
  obtain ⟨e,he,hp,_⟩ := h
  rw [hp]
  exact total_feature he t f

theorem PlatformControls.smrr (h : PlatformControls inst) {σ : Type} (t : X86.State σ) :
    Prelude.SMRRUnblocked inst t := by
  obtain ⟨e,he,_,hm⟩ := h
  intro a
  change Emulate_Memory.SMRR_Matches inst.memoryType.mtrrCap _ _ _ = _
  rw [hm,he.1.2.2.2.2.2.1]
  rfl

theorem Machine.control (h : Machine inst s) : Controls inst s := by
  refine ⟨?_,h.env.smrr s,h.env.features s _,h.cr0,h.cr4,h.nxe,h.lme⟩
  obtain ⟨e,he,hp,_⟩ := h.env
  unfold Width
  rw [hp]
  exact ⟨he.1.2.1,he.1.2.2.1⟩

theorem Machine.transfer {t : BusCpu} (h : Machine inst s) (eq : fixedPart t = fixedPart s) :
    Machine inst t := by
  have c := SameControls.of_fixedPart eq
  have ef : t.IA32_EFER = s.IA32_EFER := congrArg (·.IA32_EFER) eq
  have root : t.CR3 = s.CR3 := congrArg (·.CR3) eq
  refine ⟨?_,h.env,c.cr4.trans h.cr4,ef ▸ h.nxe,ef ▸ h.lme,ef ▸ h.lma,root ▸ h.cr3⟩
  exact ⟨c.cr0.trans h.cr0,c.pat.trans h.pat,c.mtrrDefType.trans h.deft,
    c.mtrrFixed.trans h.fixed,c.mtrrBase.trans h.base,c.mtrrMask.trans h.mask⟩

def wb (l : Address_Translation) (p : Addr) : Translation :=
  { translated l p with memory_type := .Memory_Type_Write_Back }

theorem translate (h : Machine inst s) (hs : Supervisor l) (access : Memory_Access_Type)
    (path : Path s.external.ram s.CR3 l.linear_address p) (hp : Cache.RamAddress p) :
    (Translate l access).run s = (.ok (wb l p),s) := by
  have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 5 1),s) = _
    rw [h.cr4]; rfl
  have la : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [h.cr4]; rfl
  have hm := Cache.get (inst := inst) s h.toFirmware h.env (.ram hp)
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
  rw [h.lme]
  spec_bind_with la
  spec_bind_with (read_four h.control hs access path)
  rw [hs.shadow]
  spec_bind_with (rights h.cr0 h.nxe hs access p)
  spec_bind_with (no_ept s)
  spec_bind_with (specM_liftNoSourceException_run _ _ _ _ hm)
  rfl

theorem identity (h : Machine inst s) (hr : s.CR3 = 0x1a00000)
    (ht : BootPT.Ready s.external.ram) (hs : Supervisor l) (access : Memory_Access_Type)
    (lo : 0x100000 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat < 2^30) :
    (Translate l access).run s = (.ok (wb l l.linear_address),s) := by
  apply translate h hs
  · rw [hr]
    exact ht.identity (by omega) hi
  · unfold Cache.RamAddress Cache.device
    omega

theorem high (h : Machine inst s) (hr : s.CR3 = 0x1a00000)
    (ht : BootPT.Ready s.external.ram) (hs : Supervisor l) (access : Memory_Access_Type)
    (lo : 2^32 ≤ p.toNat) (hi : p.toNat < 2^38)
    (off : l.linear_address.toNat = 0xffff800000000000 + p.toNat) :
    (Translate l access).run s = (.ok (wb l p),s) := by
  apply translate h hs
  · rw [hr]
    exact ht.direct lo hi off
  · unfold Cache.RamAddress Cache.device
    omega

end Kernel.Proofs.Direct.Walk
