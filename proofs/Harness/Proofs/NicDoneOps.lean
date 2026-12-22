import Harness.Proofs.NicDoneSteps
import Harness.Proofs.NicSysCommon
import Harness.Proofs.SchedOps
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Div.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicDone
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}
open NicSys

theorem op206d60 (o : Ordinary r) (h : Reached r k root 0x206d60)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x206d61 a (R r k 5) ∧ Trace r k (k+1) (octets a) :=
  NicSys.push o h pos room 0x55 (by unfold PushOpcode; decide) code206d60.slice

theorem op206d61 (o : Ordinary r) (h : Reached r k root 0x206d61) :
    Put r k root 0x206d64 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206d64
    (mov_r64_r64_effect_step 0x206d61 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x206d61 0x48 0xe5 (by decide) rfl)
    h.pc code206d61.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op206d64 (o : Ordinary r) (h : Reached r k root 0x206d64)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a) :
    Pushed r k root 0x2074f0 a 0x206d69 ∧ Trace r k (k+1) (octets a) :=
  NicSys.call o h pos room 0x787 code206d64.slice (by decide)

theorem op206d70 (o : Ordinary r) (h : Reached r k root 0x206d70)
    {v : BitVec 64} (eq : 0x20d200 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x206d77 1 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x20d200) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x20d200) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x206d77
    (mov_r64_m64_effect_step_data 0x206d70 0x48 (by decide) 1 (.rip 0x6489) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x206d70 0x48 (by decide) 1 (.rip 0x6489) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code206d70.slice rfl rfl
  · refine put step o (by rw [←read]; exact e.writes) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op206d92 (o : Ordinary r) (h : Reached r k root 0x206d92)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w) :
    Popped r k root 0x206d93 sp 5 w ∧ Trace r k (k+1) noneAt :=
  NicSys.pop o h pos v 0x5d (by unfold PopOpcode; decide) (by decide) code206d92.slice

theorem op206d93 (o : Ordinary r) (h : Reached r k root 0x206d93)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code206d93.slice

theorem op2074f9 (o : Ordinary r) (h : Reached r k root 0x2074f9)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) := NicSys.leave o h pos v low code2074f9.slice

open SchedVendor X86Proofs.VM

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

def timestampState (s : Cpu) (ticks : BitVec 64) : Cpu :=
  { s with
    GPR := Vector.set (Vector.set s.GPR 0 ((ticks.extractLsb' 0 32).setWidth 64)) 2 ((ticks.extractLsb' 32 32).setWidth 64) }

private theorem rdtsc_step [Bindings] [m : MemoryModel Uart.Bus] (rip0 : BitVec 64) (s : Cpu)
    (entry : s.RIP = rip0) (h : ReadyToStep s) (ring : s.CPL = 0)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation) (ticks : BitVec 64)
    (clock : Read_Time_Stamp_Counter.run (transferInput s 2) = (.ok ticks, transferInput s 2))
    (code : BytesAt s rip0 [0x0f, 0x31]) (limit : rip0.toNat + 2 ≤ m.limit) :
    X86.Machine.step s = some (.next (finishStep (finishDecoded false (timestampState (transferInput s 2) ticks)))) := by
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
  have operation : Instructions.Operations.RDTSC.run (transferInput s 2) =
      (.ok (), timestampState (transferInput s 2) ticks) := by
    unfold Instructions.Operations.RDTSC
    spec_bind_with clock
    spec_bind_with (eaxWrite_run _ _)
    exact edxWrite_run _ _
  have instr : (Instructions.RDTSC (BitVec.add s.RIP 2#64) (legacyContext s.DS)).run u3 =
      (.ok (), timestampState (transferInput s 2) ticks) := by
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

private theorem sampleTime (o : Ordinary r) (h : Reached r k root 0x2074f0)
    (vmx : (stage r k).VMX_Operation_Mode = .Outside_VMX_Operation) :
    let ticks := (before r k).tsc
    Reached r (k+1) root 0x2074f2 ∧ Trace r k (k+1) noneAt ∧
    R r (k+1) 0 = (ticks.extractLsb' 0 32).setWidth 64 ∧
    R r (k+1) 2 = (ticks.extractLsb' 32 32).setWidth 64 ∧
    ∀ j, j ≠ 0 → j ≠ 2 → R r (k+1) j = R r k j := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have b := h.ready
  let ticks := (before r k).tsc
  have step := rdtsc_step _ _ h.pc b.toReady b.kernel vmx ticks rfl
    (code2074f0.slice.fetch h.code).bytesAt (by change _ ≤ 2^32; decide)
  let t := retEntry (timestampState (transferInput (stage r k) 2) ticks)
  have ok : Active root t := Sched.activeChange b rfl b.dsCode b.dsData b.cr3eq b.kernelRoot b.tables
  have pc : t.RIP = 0x2074f2 := by
    simp [t,timestampState,retEntry,finishStep,finishDecoded,transferInput,withNextIP,
      afterFetches,beforeFetch,resetStepFields,b.running.msr,h.pc]
  have res : quietResult r k t := by
    have u : Uart.instruction (before r k).cpu (r.env.uartStatus (before r k).stepNum) =
        some (.next t) := step
    unfold quietResult Device.processor cpuStep
    change Uart.runCpu (before r k).cpu (r.env.uartStatus (before r k).stepNum) = _
    unfold Uart.runCpu
    rw [u]
    rfl
  refine ⟨res.atNext o ok pc h.covered,⟨Nat.le_succ _,?_⟩,?_,?_,?_⟩
  · intro j lo hi
    rw [show j = k by omega]
    exact ⟨h.covered,t,res,fun _ _ => by change (stage r k).external.ram[_]? = _; rw [stage_ram]⟩
  · change (stage r (k+1)).GPR[0] = _
    rw [res.next o]
    change (timestampState (transferInput (stage r k) 2) ticks).GPR[0] = _
    simp [timestampState,ticks]
  · change (stage r (k+1)).GPR[2] = _
    rw [res.next o]
    change (timestampState (transferInput (stage r k) 2) ticks).GPR[2] = _
    simp [timestampState,ticks]
  · intro j n0 n2
    change (stage r (k+1)).GPR[j.toNat] = (stage r k).GPR[j.toNat]
    rw [res.next o]
    have hn0 : j.toNat ≠ 0 := fun e => n0 (BitVec.eq_of_toNat_eq e)
    have hn2 : j.toNat ≠ 2 := fun e => n2 (BitVec.eq_of_toNat_eq e)
    change ((timestampState (transferInput (stage r k) 2) ticks).GPR)[j.toNat] = _
    unfold timestampState
    rw [Vector.getElem_set_ne (h := hn2.symm), Vector.getElem_set_ne (h := hn0.symm)]
    rfl

private theorem shiftTime (o : Ordinary r) (h : Reached r k root 0x2074f2) :
    Put r k root 0x2074f6 2 (R r k 2 <<< 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2074f6
    (shl_r64_imm8_effect_step 0x2074f2 0x48 0xe2 0x20 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x2074f2 0x48 0xe2 0x20 (by decide) rfl rfl)
    h.pc code2074f2.slice rfl rfl
  refine put step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem orTime (o : Ordinary r) (h : Reached r k root 0x2074f6) :
    Put r k root 0x2074f9 0 (R r k 0 ||| R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2074f9
    (or_r64_r64_effect_step 0x2074f6 0x48 0xd0 (by decide) rfl)
    (or_r64_r64_effect_exact 0x2074f6 0x48 0xd0 (by decide) rfl)
    h.pc code2074f6.slice rfl rfl
  refine put step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem timeHalves (x : Word) :
    (x.extractLsb' 0 32).setWidth 64 ||| ((x.extractLsb' 32 32).setWidth 64 <<< 32) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb',Nat.zero_add,hi,decide_true,Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · simp [h,show i-32 < 32 by omega,show i-32 < 64 by omega,show 32+(i-32)=i by omega]

theorem arch_rdtsc (o : Ordinary r) (h : Reached r k root 0x2074f0)
    (vmx : (stage r k).VMX_Operation_Mode = .Outside_VMX_Operation)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Reached r (k+4) root ret ∧ Trace r k (k+4) noneAt ∧ R r (k+4) 4 = sp+8 ∧
    R r (k+4) 0 = (before r k).tsc ∧
    ∀ j, j ≠ 0 → j ≠ 2 → j ≠ 4 → R r (k+4) j = R r k j := by
  obtain ⟨a,tr,ax,dx,saved⟩ := sampleTime o h vmx
  have b := shiftTime o a
  have d := orTime o b.dest
  have pre := (tr.trans b.trace).trans d.trace
  have regs (j) (x : j ≠ 0) (z : j ≠ 2) : R r (k+3) j = R r k j := by
    rw [d.other j x,b.other j z,saved j x z]
  have e := op2074f9 o d.dest ((regs 4 (by decide) (by decide)).trans ptr)
    (c.move (fun x hx => pre.frame o (.inl hx) (fun q => q))) low
  refine ⟨e.dest,pre.trans e.trace,e.val,?_,fun j x z f =>
    (e.other j f).trans (regs j x z)⟩
  rw [e.other 0 (by decide),d.val,b.val,b.other 0 (by decide),ax,dx,timeHalves]

theorem subBoot (o : Ordinary r) (h : Reached r k root p) (disp : BitVec 32)
    (part : Slice p (0x48 :: 0x2b :: (AddrMode.rip disp).modrm 0 :: (AddrMode.rip disp).tail))
    (eq : (AddrMode.rip disp).addr (stage r k) (p+7) = 0x629968)
    (rd : Backed (M r k) 0x629968 8) :
    Put r k root (p+7) 0 (R r k 0 - D r k 0x629968 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t,edge,e⟩ := plain h (p+7)
    (sub_r64_m64_effect_step_data p 0x48 (by decide) 0 (.rip disp) (by trivial) rfl rfl)
    (sub_r64_m64_effect_exact_data p 0x48 (by decide) 0 (.rip disp) (by trivial) rfl rfl)
    ⟨h.pc,b.limit,b⟩ part rfl rfl
  have val : reg t 0 = R r k 0 -
      memLoad (stage r k).external ((AddrMode.rip disp).addr (stage r k) (p+7)) 64 := e.writes
  rw [Backed.load (n := 64) b,stage_ram] at val
  refine put edge o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem divide (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x48,0xf7,0xf1]) (dx : R r k 2 = 0) (nz : R r k 1 ≠ 0) :
    Reached r (k+1) root (p+3) ∧ Trace r k (k+1) noneAt ∧
    R r (k+1) 0 = R r k 0 / R r k 1 ∧ R r (k+1) 2 = R r k 0 % R r k 1 ∧
    ∀ j, j ≠ 0 → j ≠ 2 → R r (k+1) j = R r k j := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have zero : (R r k 2 ++ R r k 0).toNat = (R r k 0).toNat := by
    rw [dx,toNat_append_eq]
    change 0 * _ + _ = _
    rw [Nat.zero_mul,Nat.zero_add]
  have ok : DivDefined (R r k 2 ++ R r k 0) (R r k 1) := by
    refine ⟨nz,?_⟩
    rw [zero]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (R r k 0).isLt
  obtain ⟨t,edge,e⟩ := plain h (p+3)
    (div_r64_effect_step p 0x48 0xf1 (by decide) rfl rfl)
    (div_r64_effect_exact p 0x48 0xf1 (by decide) rfl rfl)
    ⟨h.pc,ok⟩ part rfl rfl
  have val : reg t 2 = (divResult (R r k 2 ++ R r k 0) (R r k 1)).2 ∧
      reg t 0 = (divResult (R r k 2 ++ R r k 0) (R r k 1)).1 := e.writes
  unfold divResult at val
  rw [zero] at val
  refine ⟨(Fetched.advance edge o).dest,plainTrace edge o,?_,?_,fun j x y => ?_⟩
  · rw [BitVec.udiv_def]
    exact (Fetched.regs edge o 0).trans val.2
  · rw [BitVec.umod_def]
    exact (Fetched.regs edge o 2).trans val.1
  · exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j) (by
      change _ ∉ [Component.reg 2,.reg 0,.flags,.rip]
      simp; exact ⟨y,x⟩) rfl)

def nanos (ticks boot mhz : Word) :=
  let delta := ticks - boot
  (delta / mhz) * 1000 + ((delta % mhz) * 1000) / mhz

private theorem xor32SelfStep (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hsame : modrmRm modrm = modrmReg modrm)
    (part : Slice p [0x31, modrm]) :
    Put r k root (p + 2) (gprNumber 0 0 (modrmRm modrm)) 0 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 2)
    (xor_r32_r32_effect_step p modrm hmod)
    (xor_r32_r32_effect_exact p modrm hmod) h.pc part rfl rfl
  have hz : reg t (gprNumber 0 0 (modrmRm modrm)) = 0 := by
    have w := e.writes
    change reg t _ = (((reg (stage r k) _).setWidth 32 ^^^ (reg (stage r k) _).setWidth 32).setWidth 64) at w
    rw [hsame] at w ⊢
    rw [BitVec.xor_self] at w
    exact w
  exact put step o hz fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

private theorem imul64Imm32Step (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (imm : BitVec 32)
    (part : Slice p (rex :: 0x69 :: modrm :: immBytes 32 imm)) :
    Put r k root (p + 7) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
      (BitVec.ofInt 64 ((reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))).toInt *
        (imm.signExtend 64).toInt)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 7)
    (imul_r64_r64_imm32_effect_step p rex hrex modrm hmod imm)
    (imul_r64_r64_imm32_effect_exact p rex hrex modrm hmod imm) h.pc part rfl rfl
  exact put step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

theorem op206d8f (o : Ordinary r) (h : Reached r k root 0x206d8f) :
    Put r k root 0x206d92 0 (R r k 0 + R r k 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x206d92
    (add_r64_r64_effect_step 0x206d8f 0x48 0xf0 (by decide) rfl)
    (add_r64_r64_effect_exact 0x206d8f 0x48 0xf0 (by decide) rfl)
    h.pc code206d8f.slice rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem scaleClock (o : Ordinary r) (h : Reached r k root 0x206d69)
    (rd : Backed (M r k) 0x629968 8) (rb : Backed (M r (k+1)) 0x20d200 8)
    (nz : D r k 0x20d200 64 ≠ 0) :
    Reached r (k+9) root 0x206d92 ∧ Trace r k (k+9) noneAt ∧
    R r (k+9) 0 = nanos (R r k 0) (D r k 0x629968 64) (D r k 0x20d200 64) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → R r (k+9) j = R r k j := by
  have u := subBoot o h 0x422bf8 code206d69.slice rfl rd
  have v := op206d70 o u.dest rfl rb (noLoad u.trace o _ _ (by decide))
  have a : Put r (k+2) root 0x206d79 2 0 := xor32SelfStep o v.dest 0xd2 rfl rfl code206d77.slice
  obtain ⟨b,tb,q1,r1,s1⟩ := divide o a.dest code206d79.slice a.val
    (by rw [a.other 1 (by decide),v.val]; exact nz)
  have c : Put r (k+4) root 0x206d83 6 (R r (k+4) 0 * 1000) := by
    have f := imul64Imm32Step o b 0x48 0xf0 (by decide) rfl 1000 code206d7c.slice
    rw [BitVec.ofInt_mul,BitVec.ofInt_toInt,BitVec.ofInt_toInt] at f
    exact f
  have d : Put r (k+5) root 0x206d8a 0 (R r (k+5) 2 * 1000) := by
    have f := imul64Imm32Step o c.dest 0x48 0xc2 (by decide) rfl 1000 code206d83.slice
    rw [BitVec.ofInt_mul,BitVec.ofInt_toInt,BitVec.ofInt_toInt] at f
    exact f
  have e : Put r (k+6) root 0x206d8c 2 0 := xor32SelfStep o d.dest 0xd2 rfl rfl code206d8a.slice
  have cx : R r (k+7) 1 = D r k 0x20d200 64 := by
    rw [e.other 1 (by decide),d.other 1 (by decide),c.other 1 (by decide),
      s1 1 (by decide) (by decide),a.other 1 (by decide),v.val]
  obtain ⟨f,tf,q2,_,s2⟩ := divide o e.dest code206d8c.slice e.val (by rw [cx]; exact nz)
  have g := op206d8f o f
  refine ⟨g.dest,(((((((u.trace.trans v.trace).trans a.trace).trans tb).trans c.trace).trans d.trace).trans e.trace).trans tf).trans g.trace,?_,fun j j0 j1 j2 j6 => ?_⟩
  · rw [g.val,q2,cx,e.other 0 (by decide),d.val,c.other 2 (by decide),r1,
      s2 6 (by decide) (by decide),e.other 6 (by decide),d.other 6 (by decide),c.val,q1,
      a.other 0 (by decide),a.other 1 (by decide),v.val,v.other 0 (by decide),u.val,BitVec.add_comm]
    rfl
  · rw [g.other j j0,s2 j j0 j2,e.other j j2,d.other j j0,c.other j j6,s1 j j0 j2,
      a.other j j2,v.other j j1,u.other j j0]

def DonePC (p : Word) :=
  (0x209420 ≤ p.toNat ∧ p.toNat < 0x209482) ∨ (0x2095e0 ≤ p.toNat ∧ p.toNat < 0x209689) ∨
  (0x20a050 ≤ p.toNat ∧ p.toNat < 0x20a12b) ∨
  (0x206d60 ≤ p.toNat ∧ p.toNat < 0x206d94) ∨ (0x2074f0 ≤ p.toNat ∧ p.toNat < 0x2074fa)

def Region (a : Word) (n : Nat) :=
  (stackFloor ≤ a.toNat ∧ a.toNat+n ≤ 0x1630000) ∨
  (0x62a9d8 ≤ a.toNat ∧ a.toNat+n ≤ 0x62a9ec) ∨
  (a = 0x629968 ∧ n = 8) ∨ (a = 0x20d200 ∧ n = 8)

structure Env (r : KernelRun) (root : Word) : Prop where
  live : ∀ {k p}, Reached r k root p → DonePC p → ∀ a n, Region a n → Backed (M r k) a n
  mhz : ∀ {k}, Reached r k root 0x206d69 → D r k 0x20d200 64 ≠ 0
  vmx : ∀ {k}, Reached r k root 0x2074f0 → (stage r k).VMX_Operation_Mode = .Outside_VMX_Operation
  depth : ∀ {k}, Reached r k root 0x20a050 → stackFloor + 0x100 ≤ (R r k 4).toNat

theorem Env.wr (env : Env r root) (h : Reached r k root p)
    (pc : DonePC p) (a : Word) (n : Nat) (pool : Region a n) : Writable (M r k) a n := by
  have stackMax := stackFloor_max
  have rd := env.live h pc a n pool
  refine ⟨rd,?_⟩
  intro i hi ht
  have lo : 0x1a00000 ≤ (a + BitVec.ofNat 64 i).toNat := ht.1
  rw [rd.addr hi] at lo
  rcases pool with h|h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · omega
  · omega
  · change 0x1a00000 ≤ 0x629968 + i at lo; omega
  · change 0x1a00000 ≤ 0x20d200 + i at lo; omega

theorem Env.cell (env : Env r root) (h : Reached r k root p)
    (pc : DonePC p) (a : Word) (lo : stackFloor ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1600000) :
    Cell (M r k) a := ⟨Nat.le_trans stackFloor_min lo,hi,(env.live h pc a 8 (.inl ⟨lo,by omega⟩)).live⟩

theorem subNat (sp : Word) (n : Nat) (lo : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem clockReads (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x206d69) :
    Reached r (k+9) root 0x206d92 ∧ Trace r k (k+9) noneAt ∧
    R r (k+9) 0 = nanos (R r k 0) (D r k 0x629968 64) (D r k 0x20d200 64) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → R r (k+9) j = R r k j := by
  have rd := env.live h (by unfold DonePC; decide) 0x629968 8 (by unfold Region; decide)
  have u := subBoot o h 0x422bf8 code206d69.slice rfl rd
  exact scaleClock o h rd (env.live u.dest (by unfold DonePC; decide) _ _ (by unfold Region; decide)) (env.mhz h)

def clockValue (r : KernelRun) (k : Nat) :=
  nanos (before r (k+3)).tsc (D r k 0x629968 64) (D r k 0x20d200 64)

theorem pushPtr (h : Pushed r k root p a w) : R r (k+1) 4 = a := h.ptr
theorem pushRegs (h : Pushed r k root p a w) (j : BitVec 5) (ne : j ≠ 4) :
    R r (k+1) j = R r k j := h.regs j ne
theorem popRegs {d : BitVec 5} (h : Popped r k root p a d w) (j : BitVec 5) (nd : j ≠ d) (ne : j ≠ 4) :
    R r (k+1) j = R r k j := h.regs j nd ne
theorem popPtr {d : BitVec 5} (h : Popped r k root p a d w) : R r (k+1) 4 = a+8 := h.ptr

theorem clock_now_ns (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x206d60)
    (ptr : R r k 4 = sp) (top : D r k sp 64 = ret) (lo : stackFloor + 0x10 ≤ sp.toNat)
    (hi : sp.toNat + 8 ≤ 0x1600000) (low : ret.toNat < 2^32) :
    AbiReturn r k (k+18) root sp ret (clockValue r k) (StackPart sp) := by
  have stackMin := stackFloor_min
  have off8 : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have off16 : (sp-16).toNat = sp.toNat-16 := subNat sp 16 (by omega)
  obtain ⟨a,ta⟩ := op206d60 o h (a := sp-8) (by rw [ptr])
    (env.cell h (by unfold DonePC; decide) _ (by omega) (by omega))
  have b := op206d61 o a.dest
  have eq : R r (k+2) 4 - 8 = sp-16 := by
    rw [b.other 4 (by decide),pushPtr a,BitVec.sub_sub]
    rfl
  obtain ⟨c,tc⟩ := op206d64 o b.dest eq (env.cell b.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  obtain ⟨d,td,rsp,ticks,res⟩ := arch_rdtsc o c.dest (env.vmx c.dest) c.ptr
    ⟨env.cell c.dest (by unfold DonePC; decide) _ (by omega) (by omega),c.top⟩ (by decide)
  obtain ⟨e,te,ans,regs⟩ := clockReads o env d
  have pre : Trace r k (k+7) (StackPart sp) := by
    apply (((ta.afterStep b.trace).join tc).afterStep td).allow
    unfold StackPart octets
    omega
  have all := pre.afterStep te
  have bp : D r (k+16) (sp-8) 64 = R r k 5 := by
    have trail := ((b.trace.beforeStep tc).afterStep td).afterStep te
    exact (trail.load o _ _ (by omega) (by unfold fields octets; omega)).trans a.top
  have ps : R r (k+16) 4 = sp-8 := by
    rw [regs 4 (by decide) (by decide) (by decide) (by decide),rsp,←eq,BitVec.sub_add_cancel,
      b.other 4 (by decide),pushPtr a]
  obtain ⟨f,tf⟩ := op206d92 o e ps
    ⟨env.cell e (by unfold DonePC; decide) _ (by omega) (by omega),bp⟩
  have endTrace := all.afterStep tf
  have g := op206d93 o f.dest (f.ptr.trans (BitVec.sub_add_cancel sp 8))
    ⟨env.cell f.dest (by unfold DonePC; decide) _ (by omega) hi,
      (endTrace.load o _ _ hi (by unfold fields StackPart; omega)).trans top⟩ low
  have other (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j2 : j ≠ 2) (j4 : j ≠ 4)
      (j5 : j ≠ 5) (j6 : j ≠ 6) : R r (k+18) j = R r k j := by
    rw [g.other j j4,popRegs f j j5 j4,regs j j0 j1 j2 j6,res j j0 j2 j4,pushRegs c j j4,
      b.other j j5,pushRegs a j j4]
  have val : R r (k+18) 0 = clockValue r k := by
    unfold clockValue
    rw [g.other 0 (by decide),popRegs f 0 (by decide) (by decide),ans,ticks,
      pre.load o 0x629968 64 (by decide) (by unfold fields StackPart; change ∀ x : Word, 0x629968 ≤ x.toNat ∧ x.toNat < 0x629968+8 → _; omega),
      pre.load o 0x20d200 64 (by decide) (by unfold fields StackPart; change ∀ x : Word, 0x20d200 ≤ x.toNat ∧ x.toNat < 0x20d200+8 → _; omega)]
  refine ⟨⟨g.dest,endTrace.afterStep g.trace,g.val,val⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · apply other <;> decide
  · exact (g.other 5 (by decide)).trans f.val
  all_goals apply other <;> decide

end JobChannel.HTTPS.Agent.Low.NicDone
