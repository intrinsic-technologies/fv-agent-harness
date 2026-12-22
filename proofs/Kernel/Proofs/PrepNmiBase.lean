import Kernel.Proofs.DescriptorReadLinear
import Kernel.Proofs.Image

namespace Kernel.Proofs.Direct.PrepNmi

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open DescriptorRead
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Cpu := X86.State Ram

def top (early : Bool) : Nat := if early then 0x1240000 else 0x1209000
def slot (early : Bool) (offset : Nat) : Addr := BitVec.ofNat 64 (top early - 40 + offset)
def Scratch (early : Bool) (p : Addr) : Prop :=
  top early - 40 ≤ p.toNat ∧ p.toNat < top early

def Area (early : Bool) (p : Addr) : Prop :=
  if early then
    (0x1200008 ≤ p.toNat ∧ p.toNat < 0x1200018) ∨
    (0x1220020 ≤ p.toNat ∧ p.toNat < 0x1220030)
  else 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1202034

def idtr (early : Bool) : Descriptor_Table_Register :=
  if early then { base := 0x1220000, limit := 47 }
  else { base := 0x1201000, limit := 511 }

def gateAddress (early : Bool) : Addr := if early then 0x1220020 else 0x1201020
def gateWord (early : Bool) : Addr := if early then 0x00208e0000087290 else 0x00208e0200087290

structure Installed (early : Bool) (m : Ram) : Prop where
  cs : WordAt m 0x1200008 0x00af9b000000ffff
  ss : WordAt m 0x1200010 0x00cf93000000ffff
  gateLo : WordAt m (gateAddress early) (gateWord early)
  gateHi : WordAt m (gateAddress early + 8) 0
  ist2 : early = false → WordAt m 0x120202c 0x1209000

structure Tables (early : Bool) (s : Cpu) : Prop where
  gdtr : s.GDTR = { base := 0x1200000, limit := 63 }
  idtr : s.IDTR = PrepNmi.idtr early
  tr : early = false → s.TR = ktr
  ldtr : s.LDTR.descriptor_valid.isSome
  installed : Installed early s.external

def Backed (early : Bool) (m : Ram) : Prop :=
  ∀ p, Scratch early p → (peek m p).isSome

structure Context (early : Bool) (s : Cpu) : Prop where
  tables : Tables early s
  backed : Backed early s.external
  ss : s.SS = kss
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  nt : s.RFLAGS.extractLsb' 14 1 = 0
  vm : s.RFLAGS.extractLsb' 17 1 = 0
  rsp : early = true → regRsp s = 0x1240000

variable {early : Bool} {s t : Cpu} {m n : Ram} {p : Addr}

theorem Scratch.range (h : Scratch early p) :
    0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1240000 := by
  cases early <;> simp only [Scratch,top,Bool.false_eq_true,↓reduceIte] at h <;> omega

theorem Scratch.declared {w : InitialWorld} (h : Scratch early p) :
    DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  .inr (.inl ⟨Nat.le_trans (by decide) h.range.1,Nat.lt_of_lt_of_le h.range.2 (by decide)⟩)

theorem Scratch.off_area (h : Scratch early p) : ¬ Area early p := by
  cases early <;> simp only [Scratch,Area,top,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem Scratch.off_code (h : Scratch early p) : ¬ imm p := by
  have := h.range
  unfold imm inText inRO
  omega

theorem Installed.frame (h : Installed early m) (f : Frame (Area early) m n) :
    Installed early n := by
  refine ⟨h.cs.frame f ?_, h.ss.frame f ?_, h.gateLo.frame f ?_, h.gateHi.frame f ?_, ?_⟩
  case refine_5 =>
    intro he
    subst early
    apply (h.ist2 rfl).frame f
    intro i hi
    simp only [Area,Bool.false_eq_true,↓reduceIte]
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    change 0x1200000 ≤ 0x120202c + i ∧ 0x120202c + i < 0x1202034
    omega
  all_goals
    intro i hi
    cases early <;>
      simp only [Area,gateAddress,Bool.false_eq_true,↓reduceIte,BitVec.reduceAdd] <;>
      rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)] <;>
      simp only [BitVec.reduceToNat] <;> omega

theorem Tables.transfer (h : Tables early s) (eq : fixedPart t = fixedPart s)
    (f : Frame (Area early) s.external t.external) : Tables early t := by
  have ld : t.LDTR = s.LDTR := congrArg (·.LDTR) eq
  exact ⟨Eq.trans (congrArg (·.GDTR) eq) h.gdtr,
    Eq.trans (congrArg (·.IDTR) eq) h.idtr, fun e => Eq.trans (congrArg (·.TR) eq) (h.tr e),
    ld ▸ h.ldtr,h.installed.frame f⟩

theorem Tables.transfer_eq (h : Tables early s) (eq : fixedPart t = fixedPart s)
    (he : t.external = s.external) : Tables early t :=
  h.transfer eq (by rw [he]; exact Frame.refl _)

theorem Backed.frame (h : Backed early m) (f : Frame (Scratch early) m n) : Backed early n := by
  intro p hp
  rw [f p hp]
  exact h p hp

theorem Context.transfer (h : Context early s) (eq : fixedPart t = fixedPart s)
    (table : Frame (Area early) s.external t.external)
    (stack : Frame (Scratch early) s.external t.external)
    (rsp : early = true → regRsp t = 0x1240000) : Context early t :=
  ⟨h.tables.transfer eq table,h.backed.frame stack,Eq.trans (congrArg (·.SS) eq) h.ss,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.vmx,
    (extractLsb'_rflags_of_fixedPart eq 14 (by decide) (by decide) (by decide)).trans h.nt,
    (extractLsb'_rflags_of_fixedPart eq 17 (by decide) (by decide) (by decide)).trans h.vm,rsp⟩

theorem Context.event (h : Context early s) (ev : Asynchronous_Event_Type) (v : Int) :
    Context early {s with Current_Event := ev, Interrupt_Vector := v} :=
  ⟨⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,h.tables.installed⟩,
    h.backed,h.ss,h.vmx,h.nt,h.vm,h.rsp⟩

theorem Context.raise (h : Context early s) (x : Option AsyncSignal) :
    Context early (raiseCpuSignal x s) := by
  rcases x with _ | (_ | v)
  · exact h
  · exact h.event .NMI_Event s.Interrupt_Vector
  · exact h.event .Interrupt_Event (Int.ofNat v.val)

end Kernel.Proofs.Direct.PrepNmi
