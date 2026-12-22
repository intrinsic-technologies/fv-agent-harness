import Kernel.Proofs.UserStateRead

namespace Kernel.Proofs.Direct.UserState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Spec.Execution

structure Hardware (inst : Bindings) (s : Fin 16) (t : BusCpu) : Prop where
  root : t.CR3 = c6iMetalLayout.slotPml4 s
  machine : Walk.Machine inst t
  focus : Focus s t.external.ram
  tables : DescriptorRead.Tables t
  flat : FlatCode64 t.CS
  cpl : t.CPL = 3
  debug : t.DR7 = 0x400

variable {s : Fin 16} {t u : BusCpu} {e : PlatformEnv} {b : PlatformState}
variable {v a : Addr}

theorem OnSlot.hardware (h : OnSlot s b) (he : EnvValid c6iMetalLayout e) :
    Hardware (bindAt e b) s (input e b) :=
  ⟨h.root,h.machine he,h.focus,h.tables e,h.user.flat,h.user.cpl,h.system.dr7⟩

variable [inst : Bindings]

theorem Hardware.transfer (h : Hardware inst s t) (eq : fixedPart u = fixedPart t)
    (hf : Frame (Reads s) t.external.ram u.external.ram) : Hardware inst s u := by
  have focus := h.focus.frame hf
  have regs := h.tables
  have ld : u.LDTR = t.LDTR := congrArg (·.LDTR) eq
  have cs : u.CS = t.CS := congrArg (·.CS) eq
  exact ⟨(congrArg (·.CR3) eq).trans h.root,h.machine.transfer eq,focus,
    ⟨(congrArg (·.GDTR) eq).trans regs.gdtr,(congrArg (·.IDTR) eq).trans regs.idtr,
      (congrArg (·.TR) eq).trans regs.tr,ld ▸ regs.ldtr,focus.installed⟩,
    cs ▸ h.flat,(congrArg (·.CPL) eq).trans h.cpl,(congrArg (·.DR7) eq).trans h.debug⟩

theorem Hardware.afterLinear (h : Hardware inst s t) : Hardware inst s (DescriptorRead.afterLinear t) :=
  h.transfer rfl (Frame.refl _)

theorem Hardware.low (h : Hardware inst s t) {l : Address_Translation}
    (hs : Walk.Supervisor l) (access : Memory_Access_Type)
    (lo : 0x100000 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat < 2^30) :
    (Translate l access).run t = (.ok (Walk.wb l l.linear_address),t) :=
  SlotSupervisor.identity h.machine h.root h.focus.boot h.focus.supervisor hs access lo hi

theorem Hardware.access (h : Hardware inst s t) (l : Address_Translation)
    (access : Memory_Access_Type) (count : Nat) (hn : l.num_bytes = count) (hp : 0 < count)
    (implicitMode : l.is_implicit_supervisor_mode_access = true)
    (ns : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = t.CPL)
    (lo : 0x100000 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat + count ≤ 2^30) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l access).run t = (.ok p,t) ∧
      IdentityAccess p l.linear_address count := by
  have hid := identityAccess_dataPhysical l count hn (by rw [cpl,h.cpl]; decide)
  have pos : 0 < l.num_bytes := by omega
  unfold dataPhysical at hid
  split at hid
  · rename_i cross
    have hb : (secondPageAccess l).linear_address.toNat =
        l.linear_address.toNat + (4096 - l.linear_address.toNat % 4096) := by
      change (BitVec.add l.linear_address (BitVec.ofInt 64 (pageHeadBytes l.linear_address))).toNat = _
      rw [pageHeadBytes_eq, BitVec.ofInt_natCast]
      exact addr_sum _ _ (by omega)
    have first : Walk.Supervisor (firstPageAccess l) := .implicitAccess implicitMode ns
    have second : Walk.Supervisor (secondPageAccess l) := .implicitAccess implicitMode ns
    have ha := h.low first access lo (show l.linear_address.toNat < 2^30 by omega)
    have hd := h.low second access (by omega) (by omega)
    refine ⟨_, Walk.cross h.machine.cr0 pos cross ha hd,?_⟩
    exact ⟨hid.cpl,hid.split,hid.byte,hid.writeBack⟩
  · have ht := h.low (Walk.Supervisor.implicitAccess implicitMode ns) access lo (by omega)
    refine ⟨_, Walk.single h.machine.cr0 pos (by omega) ht,?_⟩
    exact ⟨hid.cpl,hid.split,hid.byte,hid.writeBack⟩

theorem Hardware.translated (h : Hardware inst s t) (word : WordAt t.external.ram a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) (l : Address_Translation)
    (num : l.num_bytes = 8) (addr : l.linear_address = a)
    (implicitMode : l.is_implicit_supervisor_mode_access = true)
    (shadow : l.is_shadow_stack_access = false) (cp : l.translation_cpl = t.CPL) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l .Memory_Read).run t = (.ok p,t) ∧
      (Physical_Mem_Read p 64).run t =
        (.ok v,{ t with traceEventsRev := ("isa.memory", "load") :: t.traceEventsRev }) := by
  subst a
  obtain ⟨p,htr,hid⟩ := h.access l .Memory_Read 8 num (by decide) implicitMode shadow cp low.1 low.2
  have phys := physicalMemRead_run 64 (by decide) hid t (h.machine.env.smrr t)
    (by intro i hi; rw [bus_present,word i hi]; rfl)
  rw [word.load low.2] at phys
  exact ⟨p,htr,phys⟩

theorem Hardware.linear (h : Hardware inst s t) (word : WordAt t.external.ram a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) :
    (Linear_Mem_Read a 64 true).run t = (.ok v,DescriptorRead.afterLinear t) := by
  let u : BusCpu := { t with oracle := oracleSkip t.oracle 336 }
  have next : Hardware inst s u := h.transfer rfl (Frame.refl _)
  let l : Address_Translation :=
    { (linearAddressFromOracle t.oracle t.DS t.CPL a).1 with
      is_implicit_supervisor_mode_access := true }
  obtain ⟨p,htr,hphys⟩ := next.translated word low l rfl rfl rfl rfl rfl
  have can : (Is_Canonical_Wrt_Paging_Mode a 64 false).run t = (.ok true,t) :=
    h.machine.canonical_low a 8 (by decide) (by omega) false
  have mode := in64BitMode_of_flatCode64 h.flat h.machine.lma
  have check :
      (do if (← In_64Bit_Mode) then pure (not (← Is_Canonical_Wrt_Paging_Mode a 64 false))
          else pure false : Walk.Action Bool).run t = (.ok false,t) := by
    spec_run [In_64Bit_Mode => mode, Is_Canonical_Wrt_Paging_Mode => can]
  unfold Linear_Mem_Read
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with check
  spec_run [Create_Linear_Address => createLinearAddress64_run t a h.machine.lma,
    Check_LASS_Violation => next.machine.lass l,
    Check_Data_Read_Breakpoint => checkDataReadBreakpoint_run u _ _ ⟨next.debug⟩,
    Translate_Linear_To_Physical.interpreted => htr,
    Physical_Mem_Read => hphys]

end Kernel.Proofs.Direct.UserState
