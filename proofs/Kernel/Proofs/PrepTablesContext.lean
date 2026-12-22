import Kernel.Proofs.PrepJoinFixed
import Kernel.Proofs.PrepTablesLoad
import Kernel.Proofs.PrepTablesTask

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def trReads (s : Cpu) : Cpu :=
  {s with
    oracle := oracleSkip (oracleSkip (oracleSkip s.oracle 336) 336) 336
    traceEventsRev := ("isa.memory","load") :: ("isa.memory","load") ::
      ("isa.memory","load") :: s.traceEventsRev}

def afterLtr (s : Cpu) : Cpu :=
  {stored (trReads (fetched s 4)) with
    Next_IP := 0x200254, RIP := 0x200254, TR := DescriptorRead.ktr}

omit [Kernel.Proofs.NetworkConfig] in
theorem ltr_noPort (s : Cpu) : NoPort s.traceEventsRev (afterLtr s).traceEventsRev :=
  ⟨["store","load","load","load"],rfl⟩

variable {s : Cpu} {inst : Bindings}

theorem busy_immutable (h : Immutable s.external) : Immutable (afterLtr s).external := by
  apply h.frame
  apply (busy_frame _).mono
  intro p hp
  unfold imm inText inRO at hp
  unfold Outside
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem lgdt_core (h : PrepRam.Core inst s) : PrepRam.Core inst (afterLgdt s) :=
  h.transfer_eq rfl rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem ltr_core (h : PrepRam.Core inst s) : PrepRam.Core inst (afterLtr s) := by
  have f : Frame BootPT.area s.external (markBusy s.external) := by
    apply (busy_frame _).mono
    intro p hp
    unfold BootPT.area at hp
    unfold Outside
    omega
  exact ⟨⟨⟨h.machine.cr0,h.machine.pat,h.machine.deft,h.machine.fixed,h.machine.base,h.machine.mask⟩,
    h.machine.env,h.machine.cr4,h.machine.nxe,h.machine.lme,h.machine.lma,h.machine.cr3⟩,
    h.cs,h.priv,h.debug,h.seg,h.stack,h.root,h.tables.frame f⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem lldt_core (h : PrepRam.Core inst s) : PrepRam.Core inst (afterLldt s) :=
  ⟨⟨⟨h.machine.cr0,h.machine.pat,h.machine.deft,h.machine.fixed,h.machine.base,h.machine.mask⟩,
    h.machine.env,h.machine.cr4,h.machine.nxe,h.machine.lme,h.machine.lma,h.machine.cr3⟩,
    h.cs,h.priv,h.debug,h.seg,h.stack,h.root,h.tables⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem lidt_core (h : PrepRam.Core inst s) : PrepRam.Core inst (afterLidt s) :=
  ⟨⟨⟨h.machine.cr0,h.machine.pat,h.machine.deft,h.machine.fixed,h.machine.base,h.machine.mask⟩,
    h.machine.env,h.machine.cr4,h.machine.nxe,h.machine.lme,h.machine.lma,h.machine.cr3⟩,
    h.cs,h.priv,h.debug,h.seg,h.stack,h.root,h.tables⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem lgdt_context (ctx : PrepNmi.Context true s) : PrepNmi.Context true (afterLgdt s) :=
  ctx.transfer rfl (Frame.refl _) (Frame.refl _) ctx.rsp

omit [Kernel.Proofs.NetworkConfig] in
theorem ltr_context (ctx : PrepNmi.Context true s) : PrepNmi.Context true (afterLtr s) := by
  have area : Frame (PrepNmi.Area true) s.external (markBusy s.external) := by
    apply (busy_frame _).mono
    intro p hp
    simp only [PrepNmi.Area,↓reduceIte] at hp
    unfold Outside
    omega
  have bk : Frame (PrepNmi.Scratch true) s.external (markBusy s.external) := by
    apply (busy_frame _).mono
    intro p hp
    exact .inr (Nat.le_trans (by decide) hp.range.1)
  exact ⟨⟨ctx.tables.gdtr,ctx.tables.idtr,by simp,ctx.tables.ldtr,ctx.tables.installed.frame area⟩,
    ctx.backed.frame bk,ctx.ss,ctx.vmx,ctx.nt,ctx.vm,ctx.rsp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem lldt_context (ctx : PrepNmi.Context true s) : PrepNmi.Context true (afterLldt s) :=
  ⟨⟨ctx.tables.gdtr,ctx.tables.idtr,by simp,rfl,ctx.tables.installed⟩,
    ctx.backed,ctx.ss,ctx.vmx,ctx.nt,ctx.vm,ctx.rsp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem lidt_context (ctx : PrepNmi.Context true s)
    (tr : s.TR = DescriptorRead.ktr) (installed : PrepNmi.Installed false s.external)
    (bk : PrepNmi.Backed false s.external) : PrepNmi.Context false (afterLidt s) :=
  ⟨⟨ctx.tables.gdtr,rfl,fun _ => tr,ctx.tables.ldtr,installed⟩,
    bk,ctx.ss,ctx.vmx,ctx.nt,ctx.vm,by simp⟩

open PrepJoin
variable {z : X86.State Unit}

omit [Kernel.Proofs.NetworkConfig] in
theorem lgdt_state (h : stablePart s = z) (canonical : beforeFetch z = z) :
    stablePart (afterLgdt s) = z :=
  (congrArg beforeFetch h).trans canonical

omit [Kernel.Proofs.NetworkConfig] in
theorem ltr_state (h : stablePart s = z) (canonical : beforeFetch z = z) :
    stablePart (afterLtr s) = {z with TR := DescriptorRead.ktr} :=
  congrArg (fun t : X86.State Unit => {t with TR := DescriptorRead.ktr}) ((congrArg beforeFetch h).trans canonical)

omit [Kernel.Proofs.NetworkConfig] in
theorem lldt_state (h : stablePart s = z) (canonical : beforeFetch z = z) :
    stablePart (afterLldt s) = {z with LDTR := mkNullSeg false} :=
  congrArg (fun t : X86.State Unit => {t with LDTR := mkNullSeg false}) ((congrArg beforeFetch h).trans canonical)

omit [Kernel.Proofs.NetworkConfig] in
theorem lidt_state (h : stablePart s = z) (canonical : beforeFetch z = z) :
    stablePart (afterLidt s) = {z with IDTR := PrepNmi.idtr false} :=
  congrArg (fun t : X86.State Unit => {t with IDTR := PrepNmi.idtr false}) ((congrArg beforeFetch h).trans canonical)

end Kernel.Proofs.Direct.PrepTables
