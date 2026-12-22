import Kernel.Proofs.Loader
import Kernel.Proofs.World
import Kernel.Spec.Guarantees.Common

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

def backing (w : InitialWorld) (r : PhysRange) (m : Ram) : Ram :=
  Nat.fold r.size (fun i _ acc =>
    let p := r.base + BitVec.ofNat 64 i
    PhysicalMemory.write acc p (w.bootHandoff.byte p)) m

def handoffRam (w : InitialWorld) : Ram :=
  let m := backing w w.layout.kernelCode {}
  let m := backing w w.layout.bootTables m
  let m := backing w w.layout.nicDma m
  let m := backing w w.layout.pageTables m
  let m := backing w w.layout.ramfsPool m
  (List.finRange 16).foldl (fun acc i => backing w (w.layout.slotRange i) acc) m

theorem boot_unfold (a : KernelArtifact) (w : InitialWorld) (e : PlatformEnv) :
    bootState a w e = bootStateWithRam a w e (handoffRam w) := rfl

theorem boot_device (hw : valid w) (m : Ram) :
    ∃ d, bootNic w.layout w.deviceMac w.nicMmioBase m = some d ∧
      d.nic.cfg.mac = w.deviceMac ∧ d.nic.cfg.mmioBase = w.nicMmioBase ∧
      d.nic.cfg.dma = c6iMetalLayout.nicDma := by
  have lo : w.layout.nicDma.base.toNat + w.layout.nicDma.size ≤ enaBarLo := by
    rw [hw.1.layoutIsC6iMetal]
    decide
  unfold bootNic enaConfigAt
  rw [dite_eq_left ⟨hw.1.nicMmioBaseValid,lo⟩]
  exact ⟨_,rfl,rfl,rfl,congrArg LayoutConfig.nicDma hw.1.layoutIsC6iMetal⟩

variable [Kernel.Proofs.NetworkConfig]

noncomputable def installed (w : InitialWorld) (e : PlatformEnv) (r : Ram) :=
  installWorldPayloads w
    (installBootPageTables w.layout
      (installBootTablesAndModules pin w e (bootSecretKeyLen w) (loaded r)).1)

structure Entry (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop where
  step : b.stepNum = 0
  ticks : b.tsc = e.clock.sample 0
  cursor : b.rxCursor = 0
  ring : b.cpu.CPL = 0
  rip : b.cpu.RIP = 0x208000#64
  rsp : regRsp b.cpu = kernelStackTop w.layout - 8#64
  rdi : regRdi b.cpu = BitVec.ofNat 64 (bootSecretKeyLen w)
  flags : b.cpu.RFLAGS = 2#64
  unblocked : b.cpu.Event_Blocked.NMI_BLOCKED = false
  root : b.cpu.CR3 = w.layout.kernelPml4
  cr4 : b.cpu.CR4 = 0x620#64
  oracles : b.cpu.oracle = e.isaOracle
  trace : b.cpu.traceEventsRev = []
  mac : b.nic.cfg.mac = w.deviceMac
  bar : b.nic.cfg.mmioBase = w.nicMmioBase
  dma : b.nic.cfg.dma = c6iMetalLayout.nicDma
  memory : ∃ d, bootNic w.layout w.deviceMac w.nicMmioBase (handoffRam w) = some d ∧
    b.nic = d.nic ∧ b.cpu.external = installed w e d.ram

def entryState (art : KernelArtifact) (w : InitialWorld) (env : PlatformEnv) (keyLen : Nat)
    (mem : Ram) (nic : NicState) : PlatformState :=
  let gdtPa := gdtBase w.layout
  let idtPa := idtBase w.layout
  let tssPa := tssBase w.layout
  let kstackRsp := kernelStackTop w.layout - 8#64
  let keyLen64 := BitVec.ofNat 64 keyLen
  let tssDescLo := encodeBusyTssDescLo tssPa
  let gprs0 : X86.Runtime.Array 32 (BitVec 64) :=
    let v := Vector.replicate 32 0#64
    let v := v.set! 4 kstackRsp
    v.set! 7 keyLen64
  let inherited := w.bootHandoff.cpu
  let cpu : X86.State Ram := {
    (default : X86.State Ram) with
    CPL := 0
    RIP := art.kernelEntryRip
    Next_IP := art.bootHaltRip
    Branch_Taken := true
    GPR := gprs0
    RFLAGS := 0x2#64
    CS := mkBootSeg 0x0008#16 0x00AF9B000000FFFF#64 0#64 true false true false
    SS := mkBootSeg 0x0010#16 0x00CF93000000FFFF#64 0#64 true true false false
    DS := mkNullSeg false
    ES := mkNullSeg false
    FS := mkNullSeg true
    GS := mkNullSeg true
    TR := mkBootSeg 0x0030#16 tssDescLo 0#64 true false false false
    LDTR := mkNullSeg false
    GDTR := { base := gdtPa, limit := 63#16 }
    IDTR := { base := idtPa, limit := 511#16 }
    CR0 := 0x80010033#64
    CR3 := w.layout.kernelPml4
    CR4 := 0x620#64
    XCR0 := 1#64
    IA32_EFER := { SCE := 1#1, LME := 1#1, LMA := 1#1, NXE := 1#1 }
    IA32_STAR := 0x0018000800000000#64
    IA32_LSTAR := art.lstarRip
    IA32_FMASK := 0x44700#64
    IA32_PAT := c6iMetalPat
    IA32_MTRR_DEF_TYPE := c6iMetalMtrrDefType
    MTRR_Fixed := c6iMetalMtrrFixed
    MTRR_Base := c6iMetalMtrrBase
    MTRR_Mask := c6iMetalMtrrMask
    DR6 := 0xFFFF0FF0#64
    DR7 := 0x400#64
    PLATFORM_INFO := { CPUID_FAULTING_EN := 1 }
    BIOS_DONE := { ENABLE_IA_UNTRUSTED := 1 }
    FP87_Control := 0x037F#16
    FP87_Tag_Word := 0xFFFF#16
    MXCSR := 0x1F80#32
    FXSAVE_MXCSR_Mask := 0x0000FFFF#32
    ZMM := bootZmm inherited.zmm
    K := inherited.k
    CR2 := inherited.cr2
    DR0 := inherited.dr0
    DR1 := inherited.dr1
    DR2 := inherited.dr2
    DR3 := inherited.dr3
    IA32_KERNEL_GS_BASE := inherited.kernelGsBase
    APIC_TPR := inherited.tpr
    Current_Event := if w.bootHandoff.interruptPending then .Interrupt_Event else .No_Event
    Interrupt_Vector := Int.ofNat w.bootHandoff.vector.val
    external := mem
    oracle := env.isaOracle
    traceEventsRev := [] }
  { cpu, nic := nic, stepNum := 0, tsc := env.clock.sample 0, rxCursor := 0 }

omit [Kernel.Proofs.NetworkConfig] in
theorem entry_decompose (a : KernelArtifact) (w : InitialWorld) (e : PlatformEnv) (r : Ram) :
    bootStateWithRam a w e r =
      (bootNic w.layout w.deviceMac w.nicMmioBase r).bind fun d =>
        (loadElf64 a.kernelBytes w.layout.kernelCode d.ram).map fun pair =>
          entryState a w e (bootSecretKeyLen w)
            (installWorldPayloads w (installBootPageTables w.layout
              (installBootTablesAndModules a w e (bootSecretKeyLen w) pair.1).1)) d.nic := by
  unfold bootStateWithRam
  cases bootNic w.layout w.deviceMac w.nicMmioBase r with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    cases loadElf64 a.kernelBytes w.layout.kernelCode d.ram with
    | none => rfl
    | some pair =>
      cases pair
      rfl

private theorem regs_match (w : InitialWorld) (e : PlatformEnv) (d : BootNic)
    (hd : bootNic w.layout w.deviceMac w.nicMmioBase (handoffRam w) = some d)
    (mac : d.nic.cfg.mac = w.deviceMac) (bar : d.nic.cfg.mmioBase = w.nicMmioBase)
    (dma : d.nic.cfg.dma = c6iMetalLayout.nicDma)
    (m : Ram) (hm : m = installed w e d.ram) :
    Entry w e (entryState pin w e (bootSecretKeyLen w) m d.nic) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,mac,bar,dma,d,hd,rfl,hm⟩

private theorem entry_match (e : PlatformEnv) (d : BootNic)
    (hd : bootNic w.layout w.deviceMac w.nicMmioBase (handoffRam w) = some d)
    (mac : d.nic.cfg.mac = w.deviceMac) (bar : d.nic.cfg.mmioBase = w.nicMmioBase)
    (dma : d.nic.cfg.dma = c6iMetalLayout.nicDma)
    (hl : loadElf64 pin.kernelBytes w.layout.kernelCode d.ram =
      some (loaded d.ram, 0x200020#64)) :
    ∃ b, bootState pin w e = some b ∧ Entry w e b := by
  refine ⟨_,?_,regs_match w e d hd mac bar dma _ rfl⟩
  rw [boot_unfold, entry_decompose, hd, Option.bind_some, hl]
  rfl

theorem Entry.masked (h : Entry w e b) : interruptFlag b.cpu = 0#1 := by
  rw [interruptFlag,h.flags]
  decide

theorem boot_exists (hw : valid w) (e : PlatformEnv) :
    ∃ b, bootState pin w e = some b ∧ Entry w e b := by
  obtain ⟨d,hd,mac,bar,dma⟩ := boot_device hw (handoffRam w)
  apply entry_match e d hd mac bar dma
  rw [hw.1.layoutIsC6iMetal]
  exact load_selected d.ram

theorem entry (hb : Booted pin w e b) : Entry w e b := by
  obtain ⟨b',h,info⟩ := boot_exists (w := w) hb.1 e
  exact Option.some.inj (h.symm.trans hb.2.2) ▸ info

end Kernel.Proofs.Direct
