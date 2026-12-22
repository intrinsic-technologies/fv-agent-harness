import Kernel.Proofs.FxStateHeader
import Kernel.Proofs.FxStateLanes
import Kernel.Proofs.Effects

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false

variable {σ : Type}

def processed (s : X86.State σ) : X86.State σ :=
  {s with FP87_Status := process s.FP87_Status s.FP87_Control (s.FP87_Status.extractLsb' 0 6)}

def tagged (v : Operands) (s : X86.State σ) : X86.State σ :=
  let u := stResult v (processed s)
  {u with FP87_Tag_Word := expand u.FP87 (Runtime.BitSlice.get v.tagOpcode 0 8)}

def transferResult (v : Operands) (s : X86.State σ) : X86.State σ :=
  xmmResult v (tagged v (scalar v (afterLoads (probe s) 5)))

def restoreResult (v : Operands) (s : X86.State σ) : X86.State σ :=
  finishStep (finishDecoded false (transferResult v (transferInput s 4)))

theorem xmmResult_fixed (v : Operands) (s : X86.State σ) :
    fixedPart (xmmResult v s) = fixedPart s := by
  unfold xmmResult
  generalize Runtime.intRange 0 15 = items
  induction items generalizing s with
  | nil => rfl
  | cons i items ih => exact (ih _).trans (xmmStep_fixed v i s)

theorem transferResult_fixed (v : Operands) (s : X86.State σ) :
    fixedPart (transferResult v s) = fixedPart s :=
  (xmmResult_fixed v _).trans rfl

theorem finish_fixed (s : X86.State σ) (rep : s.Repeat_String_Operation = false) :
    fixedPart (finishStep (finishDecoded false s)) = fixedPart s := by
  simp only [fixedPart, finishStep, finishDecoded, Bool.false_eq_true, ↓reduceIte,
    beforeFetch,resetStepFields,rep]

theorem restoreResult_fixed (v : Operands) (s : X86.State σ) (q : IRQ.Quiet s) :
    fixedPart (restoreResult v s) = fixedPart s :=
  (finish_fixed (transferResult v (transferInput s 4)) q.repeatClear).trans
    ((transferResult_fixed v (transferInput s 4)).trans rfl)

theorem restoreResult_pc (v : Operands) (s : X86.State σ) (q : IRQ.Quiet s)
    (pc : s.RIP = 0x2074c0) : (restoreResult v s).RIP = 0x2074c4 := by
  change (if !false && !false && !s.«MSRLIST::In_Process» then BitVec.add s.RIP 4#64 else s.RIP) = _
  rw [q.msr,pc]
  rfl

theorem restoreResult_port (v : Operands) (s : X86.State σ) :
    NoPort s.traceEventsRev (restoreResult v s).traceEventsRev :=
  ⟨List.replicate 29 "load",rfl⟩

variable [PhysicalMemory σ] [inst : Bindings] [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [model : MemoryModel σ] [DataModel σ]
  {s : X86.State σ} {seg : Segment} {base : Addr} {v : Operands}

theorem restoreLanes_run (h : Mapping s seg base) (image : Loaded s.external base v)
    (osfx : s.CR4.extractLsb' 9 1 = 1) :
    (restoreLanes seg base v.tagOpcode).run s = (.ok (),xmmResult v (tagged v s)) := by
  have hp : Mapping (processed s) seg base := h.transfer rfl rfl
  have ht : Mapping (tagged v s) seg base := h.transfer rfl rfl
  have hmode : In64BitMode (tagged v s) :=
    in64BitMode_of_flatCode64 (DataModel.dataReady_cs ht.ready) (DataModel.dataReady_lma ht.ready)
  have enabled : X86.CR4.OSFXSR.run (tagged v s) = (.ok 1#1,tagged v s) := by
    change (Except.ok (s.CR4.extractLsb' 9 1),tagged v s) = _
    rw [osfx]
    rfl
  unfold restoreLanes
  refine (specM_bind_run _ _ (fp87StatusFlags_run s)).trans ?_
  refine (specM_bind_run _ _ (process_run s _)).trans ?_
  refine (specM_bind_run _ _ (st_run hp image)).trans ?_
  refine (specM_bind_run _ _ (expand_run _ _)).trans ?_
  refine (specM_bind_run _ _ (fp87TagWordAssign_run _ _)).trans ?_
  refine (specM_bind_run _ _ enabled).trans ?_
  simp only [beq_self_eq_true, ↓reduceIte]
  refine (specM_bind_run _ _ hmode).trans ?_
  simp only [↓reduceIte,pure_bind]
  refine (specM_bind_run _ _ (xmm_run ht image)).trans ?_
  rfl

theorem fxrstor64_run (h : Mapping s seg base) (image : Loaded s.external base v)
    (align : base.toNat % 16 = 0) (mx : ValidMXCSR v.mxcsr)
    (width : inst.processor.config.Max_Linear_Address = 48)
    (osfx : s.CR4.extractLsb' 9 1 = 1) :
    (Instructions.Operations.FXRSTOR true seg base 64).run s = (.ok (),transferResult v s) := by
  rw [header_run h image align mx width]
  exact restoreLanes_run (h.transfer rfl rfl) image osfx

theorem restore_step (armed : IRQ.Armed s)
    (pc : s.RIP = 0x2074c0) (code : BytesAt s 0x2074c0 (fpBytes true))
    (low : 0x2074c0 + 4 ≤ model.limit)
    (cr0 : s.CR0 = 0x80010033) (cr4 : s.CR4 = 0x620)
    (width : inst.processor.config.Max_Linear_Address = 48)
    (src : s.GPR[7] = base) (h : Mapping s (nullDataSegment s.DS) base)
    (image : Loaded s.external base v) (align : base.toNat % 16 = 0)
    (mx : ValidMXCSR v.mxcsr) :
    X86.Machine.step s translation events = some (.next (restoreResult v s)) := by
  have run := fxrstor64_run (s := transferInput s 4) (h.transfer rfl rfl) image align mx width
    (by change s.CR4.extractLsb' 9 1 = 1; rw [cr4]; rfl)
  rw [← src] at run
  exact IRQ.Library.Kernel.Proofs.Direct.FxState.ctx_fp_step_of_transfer
    0x2074c0 s _ true pc armed (by rw [cr0]; rfl) (by rw [cr0]; rfl) (by simp)
    code low run (in64BitMode_of_flatCode64 armed.cpu.cs armed.cpu.efer.lma)

end Kernel.Proofs.Direct.FxState
