import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.DescriptorsTables
import X86Proofs.Program.ReadWrite.Stack

namespace Kernel.Proofs.Direct.DescriptorRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def ktr := mkBootSeg 0x30 (encodeBusyTssDescLo 0x1202000) 0 true false false false
def kss := mkBootSeg 0x10 0x00cf93000000ffff 0 true true false false

structure Tables (s : BusCpu) : Prop where
  gdtr : s.GDTR = { base := 0x1200000, limit := 63 }
  idtr : s.IDTR = { base := 0x1201000, limit := 511 }
  tr : s.TR = ktr
  ldtr : s.LDTR.descriptor_valid.isSome
  installed : Descriptors.Installed s.external.ram

def afterLinear (s : BusCpu) : BusCpu :=
  { s with oracle := oracleSkip s.oracle 336,
           traceEventsRev := ("isa.memory", "load") :: s.traceEventsRev }

variable {s : BusCpu} {a v : Addr}

theorem Tables.transfer {t : BusCpu} (h : Tables s) (eq : fixedPart t = fixedPart s)
    (hf : Frame Descriptors.Area s.external.ram t.external.ram) : Tables t := by
  have ld : t.LDTR = s.LDTR := congrArg (·.LDTR) eq
  exact ⟨Eq.trans (congrArg (·.GDTR) eq) h.gdtr,
    Eq.trans (congrArg (·.IDTR) eq) h.idtr, Eq.trans (congrArg (·.TR) eq) h.tr,
    ld ▸ h.ldtr, h.installed.frame hf⟩

theorem Tables.transfer_eq {t : BusCpu} (h : Tables s) (eq : fixedPart t = fixedPart s)
    (he : t.external = s.external) : Tables t :=
  h.transfer eq (by rw [he]; exact Frame.refl _)

theorem Tables.afterLinear (h : Tables s) : Tables (DescriptorRead.afterLinear s) :=
  h.transfer_eq rfl rfl

theorem Tables.after_load (h : Tables s) : Tables (dataAccess s "load") :=
  h.transfer_eq rfl rfl

variable [inst : Bindings]

theorem core_afterLinear (hc : EntryCore inst s) : EntryCore inst (afterLinear s) :=
  hc.transfer_eq rfl rfl

theorem canonical_check (hc : EntryCore inst s) (a : Addr) (size : Int)
    (can : (Is_Canonical_Wrt_Paging_Mode a size false).run s = (.ok true,s)) :
    (do if (← In_64Bit_Mode) then pure (not (← Is_Canonical_Wrt_Paging_Mode a size false))
        else pure false : Walk.Action Bool).run s = (.ok false,s) := by
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat)
    hc.machine.lma
  spec_run [In_64Bit_Mode => mode, Is_Canonical_Wrt_Paging_Mode => can]

theorem translated (hc : EntryCore inst s) (h : WordAt s.external.ram a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) (l : Address_Translation)
    (num : l.num_bytes = 8) (addr : l.linear_address = a)
    (shadow : l.is_shadow_stack_access = false) (cp : l.translation_cpl = s.CPL) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l .Memory_Read).run s = (.ok p,s) ∧
      (Physical_Mem_Read p 64).run s =
        (.ok v,{ s with traceEventsRev := ("isa.memory", "load") :: s.traceEventsRev }) := by
  subst a
  obtain ⟨p,htr,hid⟩ := hc.flat.low_access l .Memory_Read 8 num (by decide) shadow cp low.1 low.2
  have phys := physicalMemRead_run 64 (by decide) hid s (hc.machine.env.smrr s)
    (by intro i hi; rw [bus_present,h i hi]; rfl)
  rw [h.load low.2] at phys
  exact ⟨p,htr,phys⟩

theorem linear (hc : EntryCore inst s) (h : WordAt s.external.ram a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) :
    (Linear_Mem_Read a 64 true).run s = (.ok v,afterLinear s) := by
  let t : BusCpu := { s with oracle := oracleSkip s.oracle 336 }
  have ht : EntryCore inst t := hc.transfer_eq rfl rfl
  let l : Address_Translation :=
    { (linearAddressFromOracle s.oracle s.DS s.CPL a).1 with
      is_implicit_supervisor_mode_access := true }
  obtain ⟨p,htr,hphys⟩ := translated ht h low l rfl rfl rfl rfl
  have can : (Is_Canonical_Wrt_Paging_Mode a 64 false).run s = (.ok true,s) :=
    hc.machine.canonical_low a 8 (by decide) (by omega) false
  unfold Linear_Mem_Read
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (canonical_check hc a 64 can)
  spec_run [Create_Linear_Address => createLinearAddress64_run s a hc.machine.lma,
    Check_LASS_Violation => ht.machine.lass l,
    Check_Data_Read_Breakpoint => checkDataReadBreakpoint_run t _ _ ⟨ht.debug⟩,
    Translate_Linear_To_Physical.interpreted => htr,
    Physical_Mem_Read => hphys]

theorem Tables.gateLo (h : Tables s) (hc : EntryCore inst s) :
    (Linear_Mem_Read 0x1201020 64 true).run s =
      (.ok (0x00208e0200087290 : Addr),DescriptorRead.afterLinear s) :=
  linear hc h.installed.gate.1 (by decide)

theorem Tables.gateHi (h : Tables s) (hc : EntryCore inst s) :
    (Linear_Mem_Read 0x1201028 64 true).run s =
      (.ok (0 : Addr),DescriptorRead.afterLinear s) :=
  linear hc h.installed.gate.2 (by decide)

end Kernel.Proofs.Direct.DescriptorRead
