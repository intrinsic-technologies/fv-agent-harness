import Harness.Proofs.IoBuffer
import X86Proofs.Step.Escape
import X86Proofs.Instructions.Div.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (cmp64Imm8Step cmpMem64Step load32LowStep store32ImmStep)
open _root_.JobChannel.HTTPS.Agent.Low.Trap (mov64Imm32Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp p q : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

private theorem b206d60 : Slice 0x206d60 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b206d61 : Slice 0x206d61 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b206d64 : Slice 0x206d64 [0xe8, 0x87, 0x07, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b206d69 : Slice 0x206d69 [0x48, 0x2b, 0x05, 0xf8, 0x2b, 0x42, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b206d70 : Slice 0x206d70 [0x48, 0x8b, 0x0d, 0x89, 0x64, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b206d77 : Slice 0x206d77 [0x31, 0xd2] := by constructor; decide; decide; kernel_rfl
private theorem b206d79 : Slice 0x206d79 [0x48, 0xf7, 0xf1] := by constructor; decide; decide; kernel_rfl
private theorem b206d7c : Slice 0x206d7c [0x48, 0x69, 0xf0, 0xe8, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b206d83 : Slice 0x206d83 [0x48, 0x69, 0xc2, 0xe8, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b206d8a : Slice 0x206d8a [0x31, 0xd2] := by constructor; decide; decide; kernel_rfl
private theorem b206d8c : Slice 0x206d8c [0x48, 0xf7, 0xf1] := by constructor; decide; decide; kernel_rfl
private theorem b206d8f : Slice 0x206d8f [0x48, 0x01, 0xf0] := by constructor; decide; decide; kernel_rfl
private theorem b206d92 : Slice 0x206d92 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b206d93 : Slice 0x206d93 [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b2074f0 : Slice 0x2074f0 [0x0f, 0x31] := by constructor; decide; decide; kernel_rfl
private theorem b2074f2 : Slice 0x2074f2 [0x48, 0xc1, 0xe2, 0x20] := by constructor; decide; decide; kernel_rfl
private theorem b2074f6 : Slice 0x2074f6 [0x48, 0x09, 0xd0] := by constructor; decide; decide; kernel_rfl
private theorem b2074f9 : Slice 0x2074f9 [0xc3] := by constructor; decide; decide; kernel_rfl

private def timeInput (s : Cpu) (length : Nat) : Cpu :=
  withNextIP (afterFetches (beforeFetch s) (length + 1)) (BitVec.add s.RIP (BitVec.ofNat 64 length))

private theorem decodeLegacy1_run_of_opcode31 [Bindings] {σ : Type} [PhysicalMemory σ]
    [Translate_Linear_To_Physical.Semantics σ]
    (s u : X86.State σ) (ip : BitVec 64) (context : Instruction_Context)
    (hrex2 : context.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run s = (.ok 0x31#8, u)) :
    (Decode_Legacy_1 ip context).run s = some ((Decode_Legacy_1_Opcode_31 ip context).run u) := by
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch]
  rw [partialSpecM_liftTotal_bind_run _ _ hmode]
  rfl

private theorem decodeLegacy1Opcode31_run_of_rdtsc [Bindings] {σ : Type} [PhysicalMemory σ]
    (s : X86.State σ) (ip : BitVec 64) (context : Instruction_Context) (hmode : In64BitMode s) :
    (Decode_Legacy_1_Opcode_31 ip context).run s =
      (X86.Instructions.RDTSC (BitVec.add ip 1#64) context).run s := by
  unfold Decode_Legacy_1_Opcode_31
  rw [specM_bind_run _ _ hmode]
  have hz : (Std.Bits.Zero 8 : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 8)).run s =
      (.ok 0#8, s) := rfl
  rw [specM_bind_run _ _ hz]
  have hsel : Select_Legacy_1_Opcode_31 context true 0#8 = Except.ok 1 := by
    simp [Select_Legacy_1_Opcode_31, x86_runtime, pure, Except.pure]
  refine (specM_bind_run _ _ (s := s) (t := s) (value := 1) (by rw [hsel]; rfl)).trans ?_
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

private def timestampState (s : Cpu) (ticks : BitVec 64) : Cpu :=
  { s with
    GPR := Vector.set (Vector.set s.GPR 0 ((ticks.extractLsb' 0 32).setWidth 64)) 2 ((ticks.extractLsb' 32 32).setWidth 64) }

private theorem rdtsc_step [Bindings] [m : MemoryModel Uart.Bus] (rip0 : BitVec 64) (s : Cpu)
    (entry : s.RIP = rip0) (h : ReadyToStep s) (ring : s.CPL = 0)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation) (ticks : BitVec 64)
    (clock : Read_Time_Stamp_Counter.run (timeInput s 2) = (.ok ticks, timeInput s 2))
    (code : BytesAt s rip0 [0x0f, 0x31]) (limit : rip0.toNat + 2 ≤ memoryLimit Uart.Bus) :
    X86.Machine.step s = some (.next (finishStep (finishDecoded false (timestampState (timeInput s 2) ticks)))) := by
  subst rip0
  let u2 := afterFetches (beforeFetch s) 2
  let u3 := afterFetches (beforeFetch s) 3
  let ip := BitVec.add s.RIP 1#64
  have hm : In64BitMode u3 := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have fetch := memFetch_run_of_bytesAt (beforeFetch s) 2 h.fetchReady
    (bytes := [0x0f,0x31]) code limit 1 (by decide) (by decide)
  have hd := decodeLegacy1_run_of_opcode31 u2 u3 ip (legacyContext s.DS) rfl hm fetch
  have hf := decodeLegacy1Opcode31_run_of_rdtsc u3 ip (legacyContext s.DS) hm
  rw [show BitVec.add ip 1#64 = BitVec.add s.RIP 2#64 from BitVec.add_assoc s.RIP 1#64 1#64] at hf
  have operation : Instructions.Operations.RDTSC.run (timeInput s 2) =
      (.ok (), timestampState (timeInput s 2) ticks) := by
    unfold Instructions.Operations.RDTSC
    spec_bind_with clock
    spec_bind_with (eaxWrite_run _ _)
    exact edxWrite_run _ _
  have instr : (Instructions.RDTSC (BitVec.add s.RIP 2#64) (legacyContext s.DS)).run u3 =
      (.ok (), timestampState (timeInput s 2) ticks) := by
    unfold Instructions.RDTSC
    spec_run_until [X86.CR4.TSD => rfl, X86.CR0.PE => rfl]
    simp only [show (u3.CPL != 0) = false by rw [show u3.CPL = 0 from ring]; rfl,
      HAnd.hAnd, AndOp.and, strictAnd, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    spec_run_until []
    rw [show (u3.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) = false by
      rw [show u3.VMX_Operation_Mode = _ from vmx]; rfl]
    exact operation
  rw [instr] at hf
  rw [hf] at hd
  exact step_scan_legacy1 s _ h [] 0x31 [] (by simp) (by decide) (by decide) code limit hd
    (hm.of_cs_lma_eq rfl rfl)

theorem clockRead (o : Ordinary r) (h : Reached r k root 0x2074f0)
    (vmx : (stage r k).VMX_Operation_Mode = .Outside_VMX_Operation) :
    Next r k root 0x2074f2 ∧
    reg (stage r (k+1)) 0 = ((before r k).tsc.extractLsb' 0 32).setWidth 64 ∧
    reg (stage r (k+1)) 2 = ((before r k).tsc.extractLsb' 32 32).setWidth 64 ∧
    ∀ j, j ≠ 0 → j ≠ 2 → reg (stage r (k+1)) j = reg (stage r k) j := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let s := stage r k
  let t := finishStep (finishDecoded false (timestampState (timeInput s 2) (before r k).tsc))
  have ready := h.ready.toReady
  have step := rdtsc_step 0x2074f0 s h.pc ready h.ready.kernel vmx (before r k).tsc rfl
    (b2074f0.fetch (s := s) h.code).bytesAt (by change (0x2074f0#64).toNat + 2 ≤ 2^32; decide)
  have fixed : fixedPart t = fixedPart s := by
    simp [t, finishStep, finishDecoded, timestampState, timeInput, fixedPart, withNextIP,
      afterFetches, beforeFetch, resetStepFields]
    exact ready.ready.repeatClear
  have pc : t.RIP = 0x2074f2 := by
    have atPC : s.RIP = 0x2074f0 := h.pc
    simp [t, finishStep, finishDecoded, timestampState, timeInput, withNextIP,
      afterFetches, beforeFetch, resetStepFields,atPC]
    exact ready.ready.msr
  have edge : Fetched r k root t 0x2074f2 :=
    ⟨step,h.ready.of_fixedPart fixed h.ready.tables,pc,rfl,fixed,h.covered⟩
  refine ⟨edge.advance o,?_,?_,?_⟩
  · rw [edge.regs o 0]
    simp [reg,Operand.read,gprIndex,t,finishStep,finishDecoded,timestampState]
  · rw [edge.regs o 2]
    simp [reg,Operand.read,gprIndex,t,finishStep,finishDecoded,timestampState]
  intro j a b
  rw [edge.regs o j]
  have j0 : j.toNat ≠ 0 := fun eq => a (BitVec.eq_of_toNat_eq eq)
  have j2 : j.toNat ≠ 2 := fun eq => b (BitVec.eq_of_toNat_eq eq)
  change reg t j = reg s j
  simp [reg,Operand.read,gprIndex,t,finishStep,finishDecoded,timestampState,Ne.symm j0,Ne.symm j2]
  <;> rfl

private theorem clockShift (o : Ordinary r) (h : Reached r k root 0x2074f2) :
    Changed r k root 0x2074f6 2 (reg (stage r k) 2 <<< 32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2074f6
    (shl_r64_imm8_effect_step 0x2074f2 0x48 0xe2 0x20 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x2074f2 0x48 0xe2 0x20 (by decide) rfl rfl) h.pc b2074f2 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem clockJoin (o : Ordinary r) (h : Reached r k root 0x2074f6) :
    Changed r k root 0x2074f9 0 (reg (stage r k) 0 ||| reg (stage r k) 2) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2074f9
    (or_r64_r64_effect_step 0x2074f6 0x48 0xd0 (by decide) rfl)
    (or_r64_r64_effect_exact 0x2074f6 0x48 0xd0 (by decide) rfl) h.pc b2074f6 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem clockHalves (x : Word) :
    (x.extractLsb' 0 32).setWidth 64 ||| ((x.extractLsb' 32 32).setWidth 64 <<< 32) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i < 32
  · simp [low,hi]
  · have ge : 32 ≤ i := by omega
    have sub : i - 32 < 32 := by omega
    simp [low,ge,sub,hi,show 32 + (i-32) = i by omega]

private theorem clockSub (o : Ordinary r) (h : Reached r k root 0x206d69)
    (rd : Backed (r.state k).cpu.external 0x629968 8) :
    Changed r k root 0x206d70 0 (reg (stage r k) 0 - memLoad (r.state k).cpu.external 0x629968 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x206d70
    (sub_r64_m64_effect_step_data 0x206d69 0x48 (by decide) 0 (.rip 0x422bf8) (by decide) rfl rfl)
    (sub_r64_m64_effect_exact_data 0x206d69 0x48 (by decide) 0 (.rip 0x422bf8) (by decide) rfl rfl)
    ⟨h.pc,b.limit,b⟩ b206d69 rfl rfl
  have w : reg t 0 = reg (stage r k) 0 - memLoad (stage r k).external 0x629968 64 := e.writes
  rw [Backed.load (n := 64) b,stage_ram] at w
  exact Fetched.change step o w fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

def clockQuot (v hz : Word) := divResult (0#64 ++ v) hz

private theorem clockDiv (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x48,0xf7,0xf1]) (z : reg (stage r k) 2 = 0) (nz : reg (stage r k) 1 ≠ 0) :
    Next r k root (p+3) ∧
    reg (stage r (k+1)) 0 = (clockQuot (reg (stage r k) 0) (reg (stage r k) 1)).1 ∧
    reg (stage r (k+1)) 2 = (clockQuot (reg (stage r k) 0) (reg (stage r k) 1)).2 ∧
    ∀ j, j ≠ 0 → j ≠ 2 → reg (stage r (k+1)) j = reg (stage r k) j := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  have good : DivDefined (reg (stage r k) 2 ++ reg (stage r k) 0) (reg (stage r k) 1) := by
    refine ⟨nz,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ?_⟩
    rw [z]
    simp [BitVec.toNat_append]
    exact (reg (stage r k) 0).isLt
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (div_r64_effect_step p 0x48 0xf1 (by decide) rfl rfl)
    (div_r64_effect_exact p 0x48 0xf1 (by decide) rfl rfl) ⟨h.pc,good⟩ bs rfl rfl
  refine ⟨Fetched.advance step o,?_,?_,?_⟩
  · rw [Fetched.regs step o 0,clockQuot,←(show reg (stage r k) 2 = 0#64 from z)]
    exact e.writes.2
  · rw [Fetched.regs step o 2,clockQuot,←(show reg (stage r k) 2 = 0#64 from z)]
    exact e.writes.1
  intro j a b
  rw [Fetched.regs step o j]
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.reg 0,.flags,.rip]; simp; exact ⟨b,a⟩) rfl

theorem clockCounter (o : Ordinary r) (h : Reached r k root 0x2074f0)
    (vmx : (stage r k).VMX_Operation_Mode = .Outside_VMX_Operation)
    (top : Contains (r.state k).cpu.external (reg (stage r k) 4) 0x206d69) :
    Reached r (k+4) root 0x206d69 ∧ Still r k (k+4) ∧
    reg (stage r (k+4)) 4 = reg (stage r k) 4 + 8 ∧
    reg (stage r (k+4)) 0 = (before r k).tsc ∧
    ∀ j, j ≠ 4 → j ≠ 0 → j ≠ 2 → reg (stage r (k+4)) j = reg (stage r k) j := by
  obtain ⟨a,ax,dx,same⟩ := clockRead o h vmx
  have b := clockShift o a.dest
  have c := clockJoin o b.dest
  have st := (a.still.trans b.still).trans c.still
  have pos : reg (stage r (k+3)) 4 = reg (stage r k) 4 := by
    rw [c.other 4 (by decide),b.other 4 (by decide),same 4 (by decide) (by decide)]
  have d := leave o c.dest pos (top.move st.frame) (by decide) b2074f9
  refine ⟨d.dest,st.trans d.still,d.val,?_,?_⟩
  · rw [d.other 0 (by decide),c.val,b.other 0 (by decide),b.val,ax,dx,clockHalves]
  intro j j4 j0 j2
  rw [d.other j j4,c.other j j0,b.other j j2,same j j0 j2]

private theorem clockAdd (o : Ordinary r) (h : Reached r k root 0x206d8f) :
    Changed r k root 0x206d92 0 (reg (stage r k) 0 + reg (stage r k) 6) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x206d92
    (add_r64_r64_effect_step 0x206d8f 0x48 0xf0 (by decide) rfl)
    (add_r64_r64_effect_exact 0x206d8f 0x48 0xf0 (by decide) rfl) h.pc b206d8f rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

def clockScale (w : Word) : Word := BitVec.ofInt 64 (w.toInt * (1000#64).toInt)

def clockNs (now boot mhz : Word) : Word :=
  let part := clockQuot (now-boot) mhz
  (clockQuot (clockScale part.2) mhz).1 + clockScale part.1

structure ClockReady (r : KernelRun) (k : Nat) : Prop where
  vmx : (stage r k).VMX_Operation_Mode = .Outside_VMX_Operation
  boot : Backed (r.state k).cpu.external 0x629968 8
  mhz : Backed (r.state k).cpu.external 0x20d200 8
  nz : memLoad (r.state k).cpu.external 0x20d200 64 ≠ 0

def clockSample (r : KernelRun) (k : Nat) :=
  clockNs (before r (k+3)).tsc (memLoad (r.state k).cpu.external 0x629968 64)
    (memLoad (r.state k).cpu.external 0x20d200 64)

private theorem clockLow {a : Word} (fl : Flow r k l (StackPart sp)) (hi : a.toNat + 8 ≤ 0x1200000) :
    memLoad (r.state l).cpu.external a 64 = memLoad (r.state k).cpu.external a 64 := by
  apply flowMemLoadEq fl _ _ (by omega)
  intro i lt hit
  have := small_add (a := a) (i := i) (by omega)
  have := hit.1; omega

theorem ClockReady.move (c : ClockReady r k) (fl : Flow r k l P)
    (off : ∀ x, P x → 0x20d210 ≤ x.toNat) : ClockReady r l := by
  have backed {a : Word} (b : Backed (r.state k).cpu.external a 8) (hi : a.toNat + 8 ≤ 0x1200000) :
      Backed (r.state l).cpu.external a 8 := by
    refine ⟨b.lo,b.hi,fun i lt => fl.live _ (.inl ?_) (b.live i lt)⟩
    have := small_add (a := a) (i := i) (by omega)
    omega
  refine ⟨(show (stage r l).VMX_Operation_Mode = (stage r k).VMX_Operation_Mode from
    congrArg (·.VMX_Operation_Mode) fl.fixed).trans c.vmx,backed c.boot (by decide),backed c.mhz (by decide),?_⟩
  rw [flowMemLoadEq fl _ _ (by decide)]
  · exact c.nz
  · intro i lt hit
    have := off _ hit
    have base : (0x20d200 : Word).toNat = 0x20d200 := rfl
    have := small_add (a := 0x20d200) (i := i) (by omega)
    omega

theorem ClockReady.stack (c : ClockReady r k) (fl : Flow r k l (StackPart sp)) : ClockReady r l :=
  c.move fl fun _ hit => Nat.le_trans (by decide : 0x20d210 ≤ 0x1200000) hit.1

private theorem clockMath (o : Ordinary r) (h : Reached r k root 0x206d69) (c : ClockReady r k) :
    Reached r (k+9) root 0x206d92 ∧ Still r k (k+9) ∧
    reg (stage r (k+9)) 0 = clockNs (reg (stage r k) 0) (memLoad (r.state k).cpu.external 0x629968 64)
      (memLoad (r.state k).cpu.external 0x20d200 64) ∧
    ∀ j, callee j → reg (stage r (k+9)) j = reg (stage r k) j := by
  have a := clockSub o h c.boot
  have c1 := c.stack (sp := 0) (.plain a.still)
  have b : Changed r (k+1) root 0x206d77 1 (memLoad (r.state (k+1)).cpu.external 0x20d200 64) :=
    Dispatch.load64Step o a.dest 0x48 (by decide) 1 (.rip 0x6489) (by decide) rfl rfl b206d70 rfl c1.mhz
  have d : Changed r (k+2) root 0x206d79 2 0 := xor32SelfStep o b.dest 0xd2 rfl rfl b206d77
  have same : reg (stage r (k+3)) 1 = memLoad (r.state k).cpu.external 0x20d200 64 := by
    rw [d.other 1 (by decide),b.val,stillMemLoadEq a.still _ _ (by decide)]
  obtain ⟨e,quo,rem,other⟩ := clockDiv (p := 0x206d79) o d.dest b206d79 d.val (by rw [same]; exact c.nz)
  have f : Changed r (k+4) root 0x206d83 6 (clockScale (reg (stage r (k+4)) 0)) :=
    imul64Imm32Step o e.dest 0x48 0xf0 (by decide) rfl 1000 b206d7c
  have g : Changed r (k+5) root 0x206d8a 0 (clockScale (reg (stage r (k+5)) 2)) :=
    imul64Imm32Step o f.dest 0x48 0xc2 (by decide) rfl 1000 b206d83
  have x : Changed r (k+6) root 0x206d8c 2 0 := xor32SelfStep o g.dest 0xd2 rfl rfl b206d8a
  have hz : reg (stage r (k+7)) 1 = memLoad (r.state k).cpu.external 0x20d200 64 := by
    rw [x.other 1 (by decide),g.other 1 (by decide),f.other 1 (by decide),other 1 (by decide) (by decide),same]
  obtain ⟨y,frac,_,keep⟩ := clockDiv (p := 0x206d8c) o x.dest b206d8c x.val (by rw [hz]; exact c.nz)
  have z := clockAdd o y.dest
  have left := ((a.still.trans b.still).trans d.still).trans e.still
  have right := ((f.still.trans g.still).trans x.still).trans y.still
  refine ⟨z.dest,(left.trans right).trans z.still,?_,?_⟩
  · rw [z.val,frac,hz,keep 6 (by decide) (by decide),x.other 6 (by decide),g.other 6 (by decide),f.val,
      x.other 0 (by decide),g.val,f.other 2 (by decide),rem,quo,same,d.other 0 (by decide),b.other 0 (by decide),a.val]
    rfl
  intro j hj
  have j0 : j ≠ 0 := by intro eq; subst j; exact absurd hj (by decide)
  have j1 : j ≠ 1 := by intro eq; subst j; exact absurd hj (by decide)
  have j2 : j ≠ 2 := by intro eq; subst j; exact absurd hj (by decide)
  have j6 : j ≠ 6 := by intro eq; subst j; exact absurd hj (by decide)
  rw [z.other j j0,keep j j0 j2,x.other j j2,g.other j j0,f.other j j6,other j j0 j2,
      d.other j j2,b.other j j1,a.other j j0]

theorem clockNowNs (o : Ordinary r) (a : Entering r k root 0x206d60 ret 2) (ready : ClockReady r k) :
    Restored r k (k+18) root ret (clockSample r k) ∧
    Flow r k (k+18) (StackPart (reg (stage r k) 4)) := by
  have p0 : Pushed r k root 0x206d61 (reg (stage r k) 4 - 8) (reg (stage r k) 5) :=
    push o a.dest rfl a.stack.free.fst 0x55 (by unfold PushOpcode; decide) b206d60
  have s1 := a.stack.push p0
  have p1 : Changed r (k+1) root 0x206d64 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b206d61
  have s2 := s1.still p1.still (p1.other 4 (by decide))
  have p2 : Pushed r (k+2) root 0x2074f0 (reg (stage r (k+2)) 4 - 8) 0x206d69 :=
    call o p1.dest rfl s2.free.fst 0x787 b206d64 (by decide)
  have s3 := s2.push p2
  obtain ⟨front,bd⟩ := Transfer.pushAt (sp := reg (stage r k) 4) p0 (Nat.le_refl _)
  have enter := (front.trans (.plain p1.still)).trans
    (Transfer.pushAt p2 (by rw [p1.other 4 (by decide)]; exact bd)).1
  obtain ⟨loc,idle,ptr,now,other⟩ := clockCounter o p2.dest (ready.stack enter).vmx s3.words.first
  have pre := enter.trans (.plain idle)
  obtain ⟨dest,steps,value,saved⟩ := clockMath o loc (ready.stack pre)
  have image := s3.words.rest.above (.plain (idle.trans steps).frame)
  have popBP : Popped r (k+16) root 0x206d93 (reg (stage r (k+3)) 4 + 8) 5 (reg (stage r k) 5) :=
    pop o dest ((saved 4 (by decide)).trans ptr) image.first 0x5d (by unfold PopOpcode; decide) (by decide) b206d92
  have back := leave o popBP.dest popBP.ptr (image.rest.first.move popBP.below) a.low b206d93
  refine ⟨⟨back.dest,?_,?_,?_⟩,pre.trans (.plain ((steps.trans popBP.still).trans back.still))⟩
  · rw [back.val,p2.ptr,BitVec.sub_add_cancel,p1.other 4 (by decide),p0.ptr,BitVec.sub_add_cancel]
  · rw [back.other 0 (by decide),popBP.regs 0 (by decide) (by decide),value,now,
        clockLow pre (by decide),clockLow pre (by decide)]
    rfl
  intro j hj j4
  rw [back.other j j4]
  by_cases j5 : j = 5
  · rw [j5,popBP.val]
  have j0 : j ≠ 0 := by intro eq; subst j; exact absurd hj (by decide)
  have j2 : j ≠ 2 := by intro eq; subst j; exact absurd hj (by decide)
  rw [popBP.regs j j5 j4,saved j hj,other j j4 j0 j2,p2.regs j j4,p1.other j j5,p0.regs j j4]

end JobChannel.HTTPS.Agent.Low
