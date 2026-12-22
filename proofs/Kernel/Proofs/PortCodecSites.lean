import Kernel.Proofs.PortCodecDecode
import Kernel.Proofs.ByteControl
import Kernel.Proofs.PortCodecMove
import Kernel.Proofs.PrepRamFetch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def Retired [Bindings] (s : X86.State Ram) (len : Nat) (next : Addr)
    (regs : Runtime.Array 32 Addr) (event : String × String) : Prop :=
  ∃ t : X86.State Ram, X86.Machine.step s = some (.next t) ∧
    residue t = {record len .pure (fun _ => false) {s with external := ()} with
      traceEventsRev := event :: s.traceEventsRev} ∧
    fixedPart t = fixedPart s ∧ t.RIP = next ∧ t.GPR = regs ∧
    t.RFLAGS = s.RFLAGS ∧ t.external = s.external ∧
    t.traceEventsRev = event :: s.traceEventsRev

private def completed (s : X86.State Ram) (len : Nat) (regs : Runtime.Array 32 Addr)
    (event : String × String) : X86.State Ram :=
  {afterFetches (beforeFetch s) (len + 1) with
    Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 len)
    GPR := regs
    traceEventsRev := event :: s.traceEventsRev}

omit [Kernel.Proofs.NetworkConfig] in
private theorem retire [Bindings] (s : X86.State Ram) (len : Nat) (next : Addr)
    (regs : Runtime.Array 32 Addr) (event : String × String)
    (q : IRQ.Quiet s) (pc : BitVec.add s.RIP (BitVec.ofNat 64 len) = next) (rep : Bool)
    (step : X86.Machine.step s =
      some (.next (finishStep (finishDecoded rep (completed s len regs event))))) :
    Retired s len next regs event := by
  rw [finishDecoded_of_clear _ (completed s len regs event) q.repeatClear] at step
  refine ⟨_,step,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  change (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process»
    then BitVec.add s.RIP (BitVec.ofNat 64 len) else s.RIP) = next
  rw [q.repeatClear,q.msr]
  exact pc

omit [Kernel.Proofs.NetworkConfig] in
private theorem Control.fetch {s : X86.State Ram} (ctl : Control s) (n : Nat) :
    Control (afterFetches (beforeFetch s) n) :=
  ⟨ctl.paging,ctl.long,ctl.cpl,ctl.cr4,ctl.vmx⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem control [inst : Bindings] {s : X86.State Ram} (a : IRQ.Armed s)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation) : Control s := by
  have core : PrepRam.Core inst s := a.model
  exact ⟨(Walk.supported core.machine.cr0).toProtectedModePaging, a.cpu.efer.lma,
    core.priv, core.machine.cr4, vmx⟩

private theorem codeAt [Bindings] {s : X86.State Ram} {bytes : List UInt8}
    (code : Immutable s.external) (enc : Encoded s.RIP bytes) : BytesAt s s.RIP bytes :=
  enc.bytes (s := {s with external := {ram := s.external, status := 0}}) code

variable (e : PlatformEnv) (hw : Hardware) (p : Pci) (k : Nat) (s : X86.State Ram)

theorem outw (port value : UInt16) (pc : s.RIP = 0x2074d2)
    (dx : s.GPR[2].setWidth 16 = port.toBitVec) (ax : s.GPR[0].setWidth 16 = value.toBitVec) :
    letI : Bindings := bindings e hw p k
    IRQ.Armed s → Immutable s.external → s.VMX_Operation_Mode = .Outside_VMX_Operation →
      Retired s 2 0x2074d4 s.GPR ("platform.io_write",encodePortPayload port 2 value.toUInt32) := by
  letI : Bindings := bindings e hw p k
  intro a code vmx
  have ctl := control a vmx
  have enc : Encoded s.RIP [0x66,0xef] := by rw [pc]; decide +kernel
  have bytes := codeAt (s := s) code enc
  have low : s.RIP.toNat + 2 ≤ memoryLimit Ram := by rw [pc, PrepRam.limit]; decide
  have hf := MemoryModel.modelReady_fetchReady (s := s) a.model
  let t := afterFetches (beforeFetch s) 3
  have f : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok 0xef,t) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf (bytes := [0x66,0xef]) bytes low 1
      (by decide) (by decide)
  have md : In64BitMode t := in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma
  have dec := dispatchOut _ (oszContext s.DS) rfl f md
  rw [selectOut _ _ rfl md port dx] at dec
  have run := outOp e hw p k ((ctl.fetch 3).next (BitVec.add (BitVec.add s.RIP 1#64) 1#64))
    (md.of_cs_lma_eq rfl rfl) port 16 (.inl rfl) value.toBitVec ax
  rw [UInt16.toNat_toBitVec, UInt32.ofNat_uInt16ToNat] at run
  have done := dec.trans (congrArg some run)
  have nxt : BitVec.add (BitVec.add s.RIP 1#64) 1#64 = BitVec.add s.RIP 2#64 := BitVec.add_assoc s.RIP 1 1
  rw [nxt] at done
  have step := IRQ.Library.X86Proofs.step_66_legacy0 s _ a 0xef []
    (legacyOpcode_of_check _ ⟨by decide,by decide⟩) bytes low done (md.of_cs_lma_eq rfl rfl)
  exact retire s 2 _ _ _ a.ready (by rw [pc]; rfl) false step

theorem outl (port : UInt16) (value : UInt32) (pc : s.RIP = 0x2074d9)
    (dx : s.GPR[2].setWidth 16 = port.toBitVec) (eax : s.GPR[0].setWidth 32 = value.toBitVec) :
    letI : Bindings := bindings e hw p k
    IRQ.Armed s → Immutable s.external → s.VMX_Operation_Mode = .Outside_VMX_Operation →
      Retired s 1 0x2074da s.GPR ("platform.io_write",encodePortPayload port 4 value) := by
  letI : Bindings := bindings e hw p k
  intro a code vmx
  have ctl := control a vmx
  have enc : Encoded s.RIP [0xef] := by rw [pc]; decide +kernel
  have bytes := codeAt (s := s) code enc
  have low : s.RIP.toNat + 1 ≤ memoryLimit Ram := by rw [pc, PrepRam.limit]; decide
  have hf := MemoryModel.modelReady_fetchReady (s := s) a.model
  let t := afterFetches (beforeFetch s) 2
  have f : (Mem_Fetch s.RIP 8).run (afterFetches (beforeFetch s) 1) = (.ok 0xef,t) := by
    have f := memFetch_run_of_bytesAt (beforeFetch s) 1 hf (bytes := [0xef]) bytes low 0
      (by decide) (by decide)
    rw [show BitVec.add (beforeFetch s).RIP (BitVec.ofNat 64 0) = s.RIP from BitVec.add_zero _] at f
    exact f
  have md : In64BitMode t := in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma
  have dec := dispatchOut _ (legacyContext s.DS) rfl f md
  rw [selectOut _ _ rfl md port dx] at dec
  have run := outOp e hw p k ((ctl.fetch 2).next (BitVec.add s.RIP 1#64))
    (md.of_cs_lma_eq rfl rfl) port 32 (.inr rfl) value.toBitVec eax
  rw [UInt32.toNat_toBitVec, UInt32.ofNat_toNat] at run
  have done := dec.trans (congrArg some run)
  have step := IRQ.Library.X86Proofs.step_none_legacy0 s _ a 0xef []
    (legacyOpcode_of_check _ ⟨by decide,by decide⟩) bytes low done (md.of_cs_lma_eq rfl rfl)
  exact retire s 1 _ _ _ a.ready (by rw [pc]; rfl) _ step

theorem inl (port : UInt16) (pc : s.RIP = 0x2074ea)
    (dx : s.GPR[2].setWidth 16 = port.toBitVec) :
    letI : Bindings := bindings e hw p k
    IRQ.Armed s → Immutable s.external → s.VMX_Operation_Mode = .Outside_VMX_Operation →
      Retired s 1 0x2074eb (Vector.set s.GPR 0 ((p.read hw).toBitVec.setWidth 64))
        ("platform.io_read",encodePortPayload port 4 (p.read hw)) := by
  letI : Bindings := bindings e hw p k
  intro a code vmx
  have ctl := control a vmx
  have enc : Encoded s.RIP [0xed] := by rw [pc]; decide +kernel
  have bytes := codeAt (s := s) code enc
  have low : s.RIP.toNat + 1 ≤ memoryLimit Ram := by rw [pc, PrepRam.limit]; decide
  have hf := MemoryModel.modelReady_fetchReady (s := s) a.model
  let t := afterFetches (beforeFetch s) 2
  have f : (Mem_Fetch s.RIP 8).run (afterFetches (beforeFetch s) 1) = (.ok 0xed,t) := by
    have f := memFetch_run_of_bytesAt (beforeFetch s) 1 hf (bytes := [0xed]) bytes low 0
      (by decide) (by decide)
    rw [show BitVec.add (beforeFetch s).RIP (BitVec.ofNat 64 0) = s.RIP from BitVec.add_zero _] at f
    exact f
  have md : In64BitMode t := in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma
  have dec := dispatchIn _ (legacyContext s.DS) rfl f md
  rw [selectIn _ _ md port dx] at dec
  have run := inOp e hw p k ((ctl.fetch 2).next (BitVec.add s.RIP 1#64))
    (md.of_cs_lma_eq rfl rfl) port
  have done := dec.trans (congrArg some run)
  have step := IRQ.Library.X86Proofs.step_none_legacy0 s _ a 0xed []
    (legacyOpcode_of_check _ ⟨by decide,by decide⟩) bytes low done (md.of_cs_lma_eq rfl rfl)
  exact retire s 1 _ _ _ a.ready (by rw [pc]; rfl) _ step

end Kernel.Proofs.Direct.PortCodec
