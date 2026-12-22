import Kernel.Proofs.PrepTablesLdt
import Kernel.Proofs.PrepTablesInstall
import Kernel.Proofs.PrepTablesMemory

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def loadedPair (s : Cpu) (next : Addr) : Cpu :=
  {dataAccess (dataAccess (fetched s 8) "load") "load" with Next_IP := next}

def afterLgdt (s : Cpu) : Cpu :=
  {loadedPair s 0x2001f8 with RIP := 0x2001f8}

def afterLidt (s : Cpu) : Cpu :=
  {loadedPair s 0x2002e6 with RIP := 0x2002e6, IDTR := PrepNmi.idtr false}

theorem lgdt_noPort (s : Cpu) : NoPort s.traceEventsRev (afterLgdt s).traceEventsRev :=
  ⟨["load","load"],rfl⟩

theorem lidt_noPort (s : Cpu) : NoPort s.traceEventsRev (afterLidt s).traceEventsRev :=
  ⟨["load","load"],rfl⟩

theorem lldt_noPort (s : Cpu) : NoPort s.traceEventsRev (afterLldt s).traceEventsRev :=
  NoPort.same

variable [inst : Bindings] {s : Cpu}

private theorem disp_fetch (h : IRQ.Armed s) (modrm : UInt8) (disp : BitVec 32)
    (code : BytesAt s s.RIP ([0x0f,1,modrm] ++ immBytes 32 disp))
    (low : s.RIP.toNat + 7 ≤ memoryLimit Ram) :
    (Mem_Fetch (BitVec.add s.RIP 3#64) 32).run (fetched s 4) = (.ok disp,fetched s 8) :=
  memFetch_run_of_bytesAt_imm (beforeFetch s) 4 (MemoryModel.modelReady_fetchReady h.model)
    (bytes := [0x0f,1,modrm] ++ immBytes 32 disp) code low 32 (by decide) disp 3
    (immBytes_getElem?_append [0x0f,1,modrm] disp) (by simp) (by decide)

variable [Kernel.Proofs.NetworkConfig]

theorem exec_lgdt (hc : PrepRam.Core inst s) (code : Immutable s.external)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation) (gd : s.GDTR = {base := 0x1200000, limit := 63})
    (width : inst.processor.config.Max_Linear_Address = 48)
    (f : (Mem_Fetch 0x2001f4 32).run (fetched s 4) = (.ok 0xc090,fetched s 8)) :
    (Op.lgdt.execute s.DS).run (fetched s 4) = (.ok (),loadedPair s 0x2001f8) := by
  have ea := effectiveAddress_rip_run _ _ (legacyContext s.DS) _ _ rfl f
  have h₁ : PrepRam.Core inst (fetched s 8) := hc.transfer_eq rfl rfl
  have h₂ : PrepRam.Core inst (dataAccess (fetched s 8) "load") := hc.transfer_eq rfl rfl
  have values := gdtr_values code
  have limit := operand_read h₁ values.1 (by decide) (by decide) (by decide)
  have base := operand_read h₂ values.2 (by decide) (by decide) (by decide)
  have md : In64BitMode (loadedPair s 0x2001f8) :=
    in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat) hc.machine.lma
  have install := install_gdt width md
  rw [show {loadedPair s 0x2001f8 with GDTR := {base := 0x1200000, limit := 63}} =
    loadedPair s 0x2001f8 by rw [← gd]; rfl] at install
  have priv := get_privileged (s := fetched s 8) hc.priv vmx
  unfold Op.execute Instructions.LGDT_MEMs64
  spec_bind_with ea
  spec_bind_rfl
  spec_bind_with priv
  spec_bind_with priv
  spec_bind_with limit
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with base
  spec_bind_rfl
  exact install

theorem lgdt_step (h : IRQ.Armed s) (code : Immutable s.external)
    (ctx : PrepNmi.Context true s) (pc : s.RIP = 0x2001f1)
    (bytes : BytesAt s s.RIP Op.lgdt.bytes) (width : inst.processor.config.Max_Linear_Address = 48) :
    X86.Machine.step s = some (.next (afterLgdt s)) := by
  have low : s.RIP.toNat + 7 ≤ memoryLimit Ram := by rw [pc]; decide
  have f := disp_fetch h 0x15 0xc090 bytes low
  rw [pc] at f
  have hc : PrepRam.Core inst s := h.model
  have md : In64BitMode (loadedPair s 0x2001f8) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have res := Op.lgdt.step h pc bytes low
    (exec_lgdt hc code ctx.vmx ctx.tables.gdtr width f) md
  rw [finish (t := loadedPair s 0x2001f8) rfl h.ready.repeatClear h.ready.msr] at res
  exact res

theorem exec_lidt (hc : PrepRam.Core inst s) (code : Immutable s.external)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (width : inst.processor.config.Max_Linear_Address = 48)
    (f : (Mem_Fetch 0x2002e2 32).run (fetched s 4) = (.ok 0xbfb2,fetched s 8)) :
    (Op.lidt.execute s.DS).run (fetched s 4) = (.ok (),{loadedPair s 0x2002e6 with IDTR := PrepNmi.idtr false}) := by
  have ea := effectiveAddress_rip_run _ _ (legacyContext s.DS) _ _ rfl f
  have h₁ : PrepRam.Core inst (fetched s 8) := hc.transfer_eq rfl rfl
  have h₂ : PrepRam.Core inst (dataAccess (fetched s 8) "load") := hc.transfer_eq rfl rfl
  have values := idtr_values code
  have limit := operand_read h₁ values.1 (by decide) (by decide) (by decide)
  have base := operand_read h₂ values.2 (by decide) (by decide) (by decide)
  have md : In64BitMode (loadedPair s 0x2002e6) :=
    in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat) hc.machine.lma
  have install := install_idt width md
  have priv := get_privileged (s := fetched s 8) hc.priv vmx
  unfold Op.execute Instructions.LIDT_MEMs64
  spec_bind_with ea
  spec_bind_rfl
  spec_bind_with priv
  spec_bind_with priv
  spec_bind_with limit
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with base
  spec_bind_rfl
  exact install

theorem lidt_step (h : IRQ.Armed s) (code : Immutable s.external)
    (ctx : PrepNmi.Context true s) (pc : s.RIP = 0x2002df)
    (bytes : BytesAt s s.RIP Op.lidt.bytes) (width : inst.processor.config.Max_Linear_Address = 48) :
    X86.Machine.step s = some (.next (afterLidt s)) := by
  have low : s.RIP.toNat + 7 ≤ memoryLimit Ram := by rw [pc]; decide
  have f := disp_fetch h 0x1d 0xbfb2 bytes low
  rw [pc] at f
  have hc : PrepRam.Core inst s := h.model
  have md : In64BitMode ({loadedPair s 0x2002e6 with IDTR := PrepNmi.idtr false}) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have res := Op.lidt.step h pc bytes low
    (exec_lidt hc code ctx.vmx width f) md
  rw [finish (t := {loadedPair s 0x2002e6 with IDTR := PrepNmi.idtr false}) rfl h.ready.repeatClear h.ready.msr] at res
  exact res

end Kernel.Proofs.Direct.PrepTables
