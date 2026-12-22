import Harness.Proofs.CopyFlow
import Harness.Proofs.TableAccess
import X86Proofs.Instructions.Cld.Generated.Flags.Triple
import X86Proofs.Instructions.Push.Generated.Imm8.Triple
import X86Proofs.Instructions.Push.Generated.Imm32.Triple
import X86Proofs.Instructions.Push.Generated.M.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.AccImm32.Triple
import X86Proofs.Instructions.Or.Generated.Imm8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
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

open X86Proofs.VM Loop
namespace Trap
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret w : Word}

theorem rebase (h : Reached r k root p) (eq : p = q) : Reached r k root q := eq ▸ h

def userRspAddr : Word := 0x62a980
def kstackTop : Word := 0x1240000
def kstackTf : Word := 0x123ff50

def TrapEntryMask (x : Word) : Prop :=
  StackPart kstackTop x ∨ (0x62a980 ≤ x.toNat ∧ x.toNat < 0x62a988)

def IretMask (x : Word) : Prop :=
  0x123ffe8 ≤ x.toNat ∧ x.toNat < 0x123fff0

def NoMask (_ : Word) : Prop := False

theorem TrapEntryMask.offLow (h : TrapEntryMask x) (lo : x.toNat < 0x62a980) : False := by
  rcases h with hs | hu
  · have := hs.1; omega
  · omega

theorem TrapEntryMask.offRemote (h : TrapEntryMask x) (hx : remoteByte x) : False := by
  unfold remoteByte at hx
  rcases h with hs | hu
  · have := hs.2; change x.toNat < 0x1240000 at this; omega
  · omega

theorem IretMask.offLow (h : IretMask x) (lo : x.toNat < 0x1200000) : False := by
  have := h.1; omega

theorem advanceCoverage (res : quietResult r k t) (covered : r.Covered k) :
    r.Covered (k+1) := by
  have retired := Device.cpuNext (r := r) (n := k) (congrArg Prod.fst res)
  exact covered_succ_iff.mpr ⟨covered,fun gap => gap.not_retires ⟨_,_,retired⟩⟩

theorem silentMachineStep (o : Ordinary r) (cov : r.Covered k)
    (step : letI := binding r k; X86.Machine.step (stage r k) = some (.next t))
    (ext : t.external = (stage r k).external) :
    quietResult r k t ∧ NoIssue r k ∧
    (∀ x : Word, Protected x → (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]?) ∧
    (∀ x : Word, Protected x → ((r.state k).cpu.external[x]?).isSome →
      ((r.state (k+1)).cpu.external[x]?).isSome) := by
  letI := binding r k
  have res : quietResult r k t := by
    have u : Uart.instruction (before r k).cpu (r.env.uartStatus (before r k).stepNum) =
        some (.next t) := step
    unfold quietResult Device.processor cpuStep
    change Uart.runCpu (before r k).cpu (r.env.uartStatus (before r k).stepNum) = _
    unfold Uart.runCpu
    rw [u]
    dsimp only
    exact Prod.ext rfl (by rw [congrArg (·.writesRev) ext]; rfl)
  have frameEq : ∀ x : Word, Protected x →
      (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    intro x hx
    rcases hx with low | high
    · rw [Device.ordinary o.booted cov (congrArg Prod.fst res) low]
      change t.external.ram[x]? = _
      rw [ext, stage_ram]
    · rw [Device.outside o.booted cov (congrArg Prod.fst res) high.excluded]
      change t.external.ram[x]? = _
      rw [ext, stage_ram]
  have quiet : NoIssue r k := by
    constructor
    intro σ monitor action sync env empty count
    apply Device.quiet sync env _ empty
    · unfold prints
      rw [show Device.processor _ _ = _ from res]
      exact count
    · intro ram found x _
      unfold Device.memory at found
      rw [show Device.processor _ _ = _ from res] at found
      cases found
      change (r.state k).cpu.external[x]? = t.external.ram[x]?
      rw [ext, stage_ram]
  refine ⟨res, quiet, frameEq, fun x hx hlive => by rw [frameEq x hx]; exact hlive⟩

theorem mov64Imm32Step (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0)
    (imm : BitVec 32)
    (part : Slice p (rex :: 0xC7 :: modrm :: immBytes 32 imm)) :
    Changed r k root (p + 7) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 7)
    (mov_r64_imm32_effect_step p rex modrm hrex hmod hreg imm)
    (mov_r64_imm32_effect_exact p rex modrm hrex hmod hreg imm)
    h.pc part rfl rfl
  exact Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl)

theorem pushImm8Step (o : Ordinary r) (h : Reached r k root p)
    (sp : reg (stage r k) 4 - 8 = a) (room : Cell (r.state k).cpu.external a)
    (imm : BitVec 8) (part : Slice p (0x6A :: immBytes 8 imm)) :
    Pushed r k root (p + 2) a (imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  haveI := stack root
  exact pushStep o h sp room part (fun _ => p + 2) (fun _ => imm.signExtend 64)
    (push_imm8_effect_step_data p imm) (push_imm8_effect_exact_data p imm)

theorem pushImm32Step (o : Ordinary r) (h : Reached r k root p)
    (sp : reg (stage r k) 4 - 8 = a) (room : Cell (r.state k).cpu.external a)
    (imm : BitVec 32) (part : Slice p (0x68 :: immBytes 32 imm)) :
    Pushed r k root (p + 5) a (imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  haveI := stack root
  exact pushStep o h sp room part (fun _ => p + 5) (fun _ => imm.signExtend 64)
    (push_imm32_effect_step_data p imm) (push_imm32_effect_exact_data p imm)

theorem pushMem64Step (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (sp : reg (stage r k) 4 - 8 = a) (room : Cell (r.state k).cpu.external a)
    (part : Slice p (0xFF :: am.modrm 6 :: am.tail))
    {src : Word} (haddr : am.addr (stage r k) (p + BitVec.ofNat 64 (2 + am.tail.length)) = src)
    (rd : Backed (r.state k).cpu.external src 8) :
    Pushed r k root (p + BitVec.ofNat 64 (2 + am.tail.length)) a
      (memLoad (r.state k).cpu.external src 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  have addr : pushAddr (stage r k) = a := sp
  have wr := room.stage.writable
  rw [← addr] at wr
  have rd' : Backed (r.state k).cpu.external (am.addr (stage r k) (p + BitVec.ofNat 64 (2 + am.tail.length))) 8 :=
    haddr.symm ▸ rd
  have b := rd'.busData
  have pre : DataPushMemPre p (2 + am.tail.length) am (stage r k) :=
    ⟨⟨h.pc, wr.valid root⟩, b.limit, b⟩
  have fetches := part.fetch (s := stage r k) h.code
  obtain ⟨t, st, ready, e⟩ := push_m64_effect_step_data p am hv hx hb _ h.ready.toReady fetches pre
  have mem := push_m64_effect_exact_data p am hv hx hb _ h.ready.toReady fetches pre t st
  rw [pushM64Effect, pushEffect_applyWrites_external] at mem
  have valEq : (Operand.mem (am.addr (stage r k) (p + BitVec.ofNat 64 (2 + am.tail.length))) : Operand 64).read (stage r k) =
      memLoad (r.state k).cpu.external src 64 := by
    change memLoad (stage r k).external _ 64 = _
    rw [Backed.load (n := 64) b, stage_ram, haddr]
  rw [valEq] at mem
  have eff : EffectAt r k root t (p + BitVec.ofNat 64 (2 + am.tail.length)) a
      (memLoad (r.state k).cpu.external src 64) := by
    rw [← addr]
    refine ⟨st, Ready.active (root := root) ready, e.rip, mem, ?_, ?_, e.agrees.rest⟩
    · rw [mem, store_ram]
    · rw [mem, store_quiet _ _ _ (fun _ lt => wr.low lt)]
  have result : quietResult r k t := eff.processor o.booted
  refine ⟨result.atNext o eff.ready eff.pc h.covered, room, ?_, ?_, Pipes.afterStore o.booted h.covered eff,
    eff.noIssue o.booted room.hi, eff.held o h.covered room.hi⟩
  · rw [result.next o]
    exact Eq.trans (show reg t 4 = pushAddr (stage r k) from e.writes.1) addr
  · intro j ne
    rw [result.next o]
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4, Component.mem _ _, .rip]; simp; exact ne) rfl

theorem cldStep (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0xFC]) :
    Retained r k root (p + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 1) (cld_effect_step p) (cld_effect_exact p) h.pc part rfl rfl
  exact Fetched.keep step o (fun j =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.df, .rip]; simp) rfl)

theorem store64Step (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (src : BitVec 3)
    (part : Slice p (rex :: 0x89 :: am.modrm src :: am.tail))
    {dst : Word} (haddr : am.addr (stage r k) (p + BitVec.ofNat 64 (3 + am.tail.length)) = dst)
    (wr : Writable (r.state k).cpu.external dst 8) (hi : dst.toNat + 8 ≤ 0x1600000) :
    let v := reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)
    Reached r (k+1) root (p + BitVec.ofNat 64 (3 + am.tail.length)) ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external dst v)[x]?) ∧
    NoIssue r k ∧ Held r k (k+1) ∧
    (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) (fun y => dst.toNat ≤ y.toNat ∧ y.toNat < dst.toNat + 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let wr' : Writable (stage r k).external.ram dst 8 := by rw [stage_ram]; exact wr
  rw [← haddr] at wr'
  obtain ⟨t, st⟩ := store h (p + BitVec.ofNat 64 (3 + am.tail.length))
    (reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) wr'
    (mov_m64_r64_effect_step_data p rex hrex src am hv hx hb)
    (mov_m64_r64_effect_exact_data p rex hrex src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM64R64Effect])
  rw [haddr] at st
  have eff : EffectAt r k root t (p + BitVec.ofNat 64 (3 + am.tail.length)) dst
      (reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) := st.toWriteEdge
  have res : quietResult r k t := eff.processor o.booted
  have hAfter := Pipes.afterStore o.booted h.covered eff
  have hQuiet := eff.noIssue o.booted hi
  have hHeld := eff.held o h.covered hi
  have hFrame : ∀ y : Word, Protected y → ¬ (dst.toNat ≤ y.toNat ∧ y.toNat < dst.toNat + 8) →
      (r.state (k+1)).cpu.external[y]? = (r.state k).cpu.external[y]? := by
    intro y hy nP
    rcases hy with low | high
    · rw [hAfter y low]
      refine memStore_getElem?_of_ne _ _ _ _ fun j hj eq => ?_
      have ba := Pipes.small_add (a := dst) (i := j) (by omega)
      rw [eq] at ba; exact nP ⟨by omega, by omega⟩
    · exact hHeld.ram y high
  refine ⟨res.atNext o st.ready st.pc h.covered, hAfter, hQuiet, hHeld, fun j => by
    change (stage r (k+1)).GPR[j.toNat] = (stage r k).GPR[j.toNat]
    rw [res.next o]; exact st.regs j, ?_⟩
  refine ⟨Nat.le_succ _, fun j lo hiJ => by rw [show j = k by omega]; exact hQuiet, hHeld.fixed,
    fun j lo hiJ y ylo nP => by rw [show j = k by omega]; exact hFrame y (.inl (by omega)) nP,
    hFrame, ?_⟩
  intro y hy hlive
  rcases hy with low | high
  · rw [hAfter y low]; exact memStore_isSome _ _ _ _ hlive
  · rw [hHeld.ram y high]; exact hlive

theorem load64Step (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (dst : BitVec 3)
    (part : Slice p (rex :: 0x8B :: am.modrm dst :: am.tail))
    {src : Word} (haddr : am.addr (stage r k) (p + BitVec.ofNat 64 (3 + am.tail.length)) = src)
    (rd : Backed (r.state k).cpu.external src 8) :
    Changed r k root (p + BitVec.ofNat 64 (3 + am.tail.length))
      (gprNumber 0 (rexR rex.toBitVec) dst)
      (memLoad (r.state k).cpu.external src 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [← haddr] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + BitVec.ofNat 64 (3 + am.tail.length))
    (mov_r64_m64_effect_step_data p rex hrex dst am hv hx hb)
    (mov_r64_m64_effect_exact_data p rex hrex dst am hv hx hb)
    ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hval : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
      memLoad (r.state k).cpu.external (am.addr (stage r k) (p + BitVec.ofNat 64 (3 + am.tail.length))) 64 := by
    have w : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
        memLoad (stage r k).external (am.addr (stage r k) (p + BitVec.ofNat 64 (3 + am.tail.length))) 64 := e.writes
    rw [w, Backed.load (n := 64) b, stage_ram]
  exact Fetched.change step o hval (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .rip]; simp; exact ne) rfl)

theorem test64SelfStep (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (part : Slice p [rex, 0x85, modrm]) :
    Retained r k root (p + 3) ∧
    cc (stage r (k+1)) 5 =
      !((reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) &&&
         reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) == 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 3)
    (test_r64_r64_effect_step p rex modrm hrex hmod)
    (test_r64_r64_effect_exact p rex modrm hrex hmod) h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.flags, .rip]; simp) rfl), ?_⟩
  have hzf : (StatusFlags.ofRFLAGS (stage r (k+1)).RFLAGS).ZF =
      ((reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) &&&
        reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) == 0) := by
    rw [(Fetched.result step o).next o]
    exact e.flags.2.2.2.1
  change condHolds 5 (StatusFlags.ofRFLAGS (stage r (k+1)).RFLAGS) = _
  rw [condHolds_5, hzf]

theorem cmpMem64Imm8Step (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (imm : BitVec 8)
    (part : Slice p (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)))
    {src : Word} (haddr : am.addr (stage r k) (p + BitVec.ofNat 64 (4 + am.tail.length)) = src)
    (rd : Backed (r.state k).cpu.external src 8) :
    Retained r k root (p + BitVec.ofNat 64 (4 + am.tail.length)) ∧
    cc (stage r (k+1)) 5 =
      !(memLoad (r.state k).cpu.external src 64 == imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [← haddr] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + BitVec.ofNat 64 (4 + am.tail.length))
    (cmp_m64_imm8_effect_step_data p rex hrex am hv hx hb imm)
    (cmp_m64_imm8_effect_exact_data p rex hrex am hv hx hb imm)
    ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun j =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.flags, .rip]; simp) rfl), ?_⟩
  have hf : flags (stage r (k+1)) =
      cmpSpec (memLoad (r.state k).cpu.external (am.addr (stage r k) (p + BitVec.ofNat 64 (4 + am.tail.length))) 64)
        (imm.signExtend 64) := by
    rw [(Fetched.result step o).next o]
    have hfl : StatusFlags.ofRFLAGS t.RFLAGS =
        cmpSpec (memLoad (stage r k).external (am.addr (stage r k) (p + BitVec.ofNat 64 (4 + am.tail.length))) 64)
          (imm.signExtend 64) := exactFlags e.flags
    change StatusFlags.ofRFLAGS t.RFLAGS = _
    rw [hfl, Backed.load (n := 64) b, stage_ram]
  rw [cc, hf, cmpNe]
  generalize memLoad (r.state k).cpu.external (am.addr (stage r k) (p + BitVec.ofNat 64 (4 + am.tail.length))) 64 = v
  cases h : (v == imm.signExtend 64) <;> simp_all [BitVec.toNat_inj]

theorem shr64Imm8Step (o : Ordinary r) (h : Reached r k root p) (rex modrm imm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5)
    (part : Slice p [rex, 0xC1, modrm, imm]) :
    let d := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let c := shiftCount 64 imm.toBitVec
    let resVal := reg (stage r k) d >>> c
    Changed r k root (p + 4) d resVal ∧
    (c ≠ 0 → cc (stage r (k+1)) 5 = !(resVal == 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 4)
    (shr_r64_imm8_effect_step p rex modrm imm hrex hmod hreg)
    (shr_r64_imm8_effect_exact p rex modrm imm hrex hmod hreg) h.pc part rfl rfl
  have chg : Changed r k root (p + 4) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) >>> shiftCount 64 imm.toBitVec) :=
    Fetched.change step o e.writes (fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl)
  refine ⟨chg, fun hc => ?_⟩
  have hzf : (StatusFlags.ofRFLAGS (stage r (k+1)).RFLAGS).ZF =
      ((reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) >>> shiftCount 64 imm.toBitVec) == 0) := by
    rw [(Fetched.result step o).next o]
    have hf := e.flags.2.2.2.1
    simp only [shrFlags, hc, ↓reduceIte, FlagAllows] at hf
    exact hf
  change condHolds 5 (StatusFlags.ofRFLAGS (stage r (k+1)).RFLAGS) = _
  rw [condHolds_5, hzf]

theorem and64Imm32Step (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 4)
    (part : Slice p (rex :: 0x81 :: modrm :: immBytes 32 imm)) :
    let d := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p + 7) d (reg (stage r k) d &&& imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 7)
    (and_r64_imm32_effect_step p rex modrm imm hrex hmod hreg)
    (and_r64_imm32_effect_exact p rex modrm imm hrex hmod hreg) h.pc part rfl rfl
  exact Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl)

theorem andRaxImm32Step (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
    (part : Slice p (rex :: 0x25 :: immBytes 32 imm)) :
    Changed r k root (p + 6) 0 (reg (stage r k) 0 &&& imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 6)
    (and_rax_imm32_effect_step p rex imm hrex)
    (and_rax_imm32_effect_exact p rex imm hrex) h.pc part rfl rfl
  exact Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .flags, .rip]; simp; exact ne) rfl)

theorem or64Imm8Step (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 1)
    (part : Slice p (rex :: 0x83 :: modrm :: immBytes 8 imm)) :
    let d := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p + 4) d (reg (stage r k) d ||| imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 4)
    (or_r64_imm8_effect_step p rex modrm imm hrex hmod hreg)
    (or_r64_imm8_effect_exact p rex modrm imm hrex hmod hreg) h.pc part rfl rfl
  exact Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl)

theorem add64Imm8Step (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0)
    (part : Slice p (rex :: 0x83 :: modrm :: immBytes 8 imm)) :
    let d := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p + 4) d (reg (stage r k) d + imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, step, e⟩ := plain h (p + 4)
    (add_r64_imm8_effect_step p rex modrm imm hrex hmod hreg)
    (add_r64_imm8_effect_exact p rex modrm imm hrex hmod hreg) h.pc part rfl rfl
  exact Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl)

structure TrapKept (s t : Cpu) : Prop where
  ctrl : SameControls s t
  efer : t.IA32_EFER = s.IA32_EFER
  ds : t.DS = s.DS
  dr7 : t.DR7 = s.DR7
  aet : t.AET_EVENT_CTRL = s.AET_EVENT_CTRL
  star : t.IA32_STAR = s.IA32_STAR
  lstar : t.IA32_LSTAR = s.IA32_LSTAR
  fmask : t.IA32_FMASK = s.IA32_FMASK
  event : t.Current_Event = s.Current_Event
  active : t.Thread_Status = s.Thread_Status
  sti : t.Event_Blocked.STI_BLOCKING = s.Event_Blocked.STI_BLOCKING
  movss : t.Event_Blocked.MOVSS_BLOCKING = s.Event_Blocked.MOVSS_BLOCKING
  singleStep : t.Debug_Single_Step_Trap_Detected = s.Debug_Single_Step_Trap_Detected
  taskSwitch : t.Debug_Task_Switch_Trap_Detected = s.Debug_Task_Switch_Trap_Detected
  breakpoint : t.Debug_Breakpoint_Trap_Detected = s.Debug_Breakpoint_Trap_Detected
  busLock : t.Debug_Bus_Lock_Trap_Detected = s.Debug_Bus_Lock_Trap_Detected
  repeatClear : t.Repeat_String_Operation = s.Repeat_String_Operation
  msr : t.«MSRLIST::In_Process» = s.«MSRLIST::In_Process»

theorem TrapKept.trans {a b c : Cpu} (h : TrapKept a b) (g : TrapKept b c) : TrapKept a c :=
  ⟨⟨g.ctrl.xcr0.trans h.ctrl.xcr0, g.ctrl.cr0.trans h.ctrl.cr0, g.ctrl.cr4.trans h.ctrl.cr4,
    g.ctrl.pat.trans h.ctrl.pat, g.ctrl.mtrrDefType.trans h.ctrl.mtrrDefType,
    g.ctrl.mtrrFixed.trans h.ctrl.mtrrFixed, g.ctrl.mtrrBase.trans h.ctrl.mtrrBase,
    g.ctrl.mtrrMask.trans h.ctrl.mtrrMask, g.ctrl.smrrBase.trans h.ctrl.smrrBase,
    g.ctrl.smrrMask.trans h.ctrl.smrrMask, g.ctrl.smm.trans h.ctrl.smm⟩,
   g.efer.trans h.efer, g.ds.trans h.ds, g.dr7.trans h.dr7, g.aet.trans h.aet,
   g.star.trans h.star, g.lstar.trans h.lstar, g.fmask.trans h.fmask,
   g.event.trans h.event, g.active.trans h.active,
   g.sti.trans h.sti, g.movss.trans h.movss,
   g.singleStep.trans h.singleStep, g.taskSwitch.trans h.taskSwitch,
   g.breakpoint.trans h.breakpoint, g.busLock.trans h.busLock,
   g.repeatClear.trans h.repeatClear, g.msr.trans h.msr⟩

theorem TrapKept.ofFixed (h : fixedPart t = fixedPart s) : TrapKept s t :=
  ⟨SameControls.of_fixedPart h, congrArg (·.IA32_EFER) h, congrArg (·.DS) h,
   congrArg (·.DR7) h, congrArg (·.AET_EVENT_CTRL) h,
   congrArg (·.IA32_STAR) h, congrArg (·.IA32_LSTAR) h, congrArg (·.IA32_FMASK) h,
   congrArg (·.Current_Event) h, congrArg (·.Thread_Status) h,
   congrArg (·.Event_Blocked.STI_BLOCKING) h, congrArg (·.Event_Blocked.MOVSS_BLOCKING) h,
   congrArg (·.Debug_Single_Step_Trap_Detected) h, congrArg (·.Debug_Task_Switch_Trap_Detected) h,
   congrArg (·.Debug_Breakpoint_Trap_Detected) h, congrArg (·.Debug_Bus_Lock_Trap_Detected) h,
   congrArg (·.Repeat_String_Operation) h, congrArg (·.«MSRLIST::In_Process») h⟩

theorem TrapKept.withExternal (h : TrapKept s t) (e : Uart.Bus) :
    TrapKept s { t with external := e } :=
  ⟨⟨h.ctrl.xcr0, h.ctrl.cr0, h.ctrl.cr4, h.ctrl.pat, h.ctrl.mtrrDefType, h.ctrl.mtrrFixed,
    h.ctrl.mtrrBase, h.ctrl.mtrrMask, h.ctrl.smrrBase, h.ctrl.smrrMask, h.ctrl.smm⟩,
   h.efer, h.ds, h.dr7, h.aet, h.star, h.lstar, h.fmask,
   h.event, h.active, h.sti, h.movss, h.singleStep, h.taskSwitch,
   h.breakpoint, h.busLock, h.repeatClear, h.msr⟩

structure SysretHW (s : Cpu) : Prop where
  sce : s.IA32_EFER.SCE = 1#1
  la57 : s.CR4.extractLsb' 12 1 = 0#1
  cet : s.CR4.CET = 0

structure UserLanded (r : KernelRun) (k l : Nat) (root : Word) (P : Word → Prop) : Prop where
  order : k ≤ l
  quiet : ∀ j, k ≤ j → j < l → NoIssue r j
  tick : ∀ j, k ≤ j → j < l → ∀ x : Word, x.toNat < 0x1200000 → ¬ P x →
    (r.state (j+1)).cpu.external[x]? = (r.state j).cpu.external[x]?
  frame : ∀ x : Word, Protected x → ¬ P x →
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]?
  live : ∀ x : Word, Protected x → ((r.state k).cpu.external[x]?).isSome →
    ((r.state l).cpu.external[x]?).isSome
  cpl3 : (stage r l).CPL = 3
  cr3 : (stage r l).CR3 = root
  rip : (stage r l).RIP < 2^47
  flatCS : FlatCode64 (stage r l).CS
  covered : r.Covered l

end Trap
end JobChannel.HTTPS.Agent.Low
