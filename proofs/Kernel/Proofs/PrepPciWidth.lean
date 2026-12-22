import Kernel.Proofs.PrepPciCpuid
import Kernel.Proofs.PrepRam
import Kernel.Proofs.PrepPlanStep

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.Statement Kernel.Spec.GrubBoot Kernel.Spec.Execution
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive PaQuery where
  | top
  | width

namespace PaQuery

def ip : PaQuery → Addr
  | .top => 0x208acd
  | .width => 0x208adb

def leaf : PaQuery → BitVec 32
  | .top => 0x80000000
  | .width => 0x80000008

def Valid : PaQuery → Cpuid.Registers → Prop
  | .top,r => 0x80000008 ≤ r.1.toNat
  | .width,r => 46 ≤ (r.1.extractLsb' 0 8).toNat ∧ (r.1.extractLsb' 0 8).toNat ≤ 52

theorem encoding (q : PaQuery) : Encoded q.ip [0x0f,0xa2] :=
  cpuid_bytes _ (by cases q <;> decide)

theorem answer (q : PaQuery) {e : PlatformEnv} (env : EnvValid c6iMetalLayout e)
    (cpu : X86.State Ram) :
    ∃ r, cpuidResult e.staticBindings.processor cpu q.leaf (cpu.GPR[1].setWidth 32) = .ok r ∧
      q.Valid r := by
  cases q
  · exact top_leaf env _ _
  · exact width_leaf env _ _

theorem active (q : PaQuery) {s : GrubBoot.State} (pc : s.cpu.RIP = q.ip) :
    terminal s = false := by
  unfold terminal
  rw [pc]
  cases q <;> decide

structure Result (q : PaQuery) (a : Option AsyncSignal) (s t : GrubBoot.State) : Prop where
  pc : t.cpu.RIP = q.ip + 2#64
  regs : ∃ r, q.Valid r ∧ t.cpu.GPR = answerRegs s.cpu.GPR r
  flags : t.cpu.RFLAGS = s.cpu.RFLAGS
  ram : t.cpu.external = s.cpu.external
  pci : t.pci = s.pci
  fixed : fixedPart t.cpu = fixedPart (raiseCpuSignal a s.cpu)
  book : residue t.cpu = record 2 .pure (fun _ => false)
    {raiseCpuSignal a s.cpu with external := ()}

private theorem bytes [Kernel.Proofs.NetworkConfig] [Bindings] (q : PaQuery) (s : X86.State Ram) (pc : s.RIP = q.ip)
    (code : Immutable s.external) : BytesAt s s.RIP [0x0f,0xa2] := by
  have enc : Encoded s.RIP [0x0f,0xa2] := pc.symm ▸ q.encoding
  obtain ⟨⟨lo,_⟩,hi,eq⟩ := enc
  change s.RIP.toNat + 2 ≤ 0x20bd97 at hi
  intro i hi'
  change i < 2 at hi'
  have byte := congrArg (fun bs : List UInt8 => bs[i]?) eq
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simp [hi']),List.getElem_range,
    Option.map_some,List.getElem?_eq_getElem hi',Option.some.injEq] at byte
  have rd := peek_window (r := s.external) (a := s.RIP.toNat) (n := 2) (by omega) (by omega)
    (fun p x y => code p (.inl ⟨by omega,by omega⟩)) i hi'
  simp only [BitVec.ofNat_toNat] at rd
  rw [ofFile_fixed _ (by unfold Kernel.Spec.Guarantees.configurable Kernel.Spec.Guarantees.filterOffset; omega)] at rd
  exact ⟨by rw [addr_sum _ _ (by omega)]; omega,by rw [← byte]; exact rd⟩

theorem move_disabled [Kernel.Proofs.NetworkConfig] (q : PaQuery) {e : PlatformEnv} (env : EnvValid c6iMetalLayout e)
    (h : Hardware) (a : Option AsyncSignal) (s : GrubBoot.State)
    (pc : s.cpu.RIP = q.ip) (eax : s.cpu.GPR[0].setWidth 32 = q.leaf) :
    letI := GrubBoot.bindings e h s.pci s.index
    let cpu := raiseCpuSignal a s.cpu
    IRQ.Armed cpu →
      cpu.VMX_Operation_Mode = .Outside_VMX_Operation →
      (cpu.PLATFORM_INFO.CPUID_FAULTING_EN = 0 ∨ cpu.FEATURE_ENABLES.CPUID_GP_ON_CPL_GT_0 = 0) →
      cpu.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL = 0 →
      Immutable cpu.external →
      ∃ t, PrepPlan.Move e h a s t ∧ q.Result a s t := by
  letI := GrubBoot.bindings e h s.pci s.index
  let cpu := raiseCpuSignal a s.cpu
  dsimp only
  intro armed vmx fault limit code
  have same : cpu.RIP = s.cpu.RIP ∧ cpu.GPR = s.cpu.GPR ∧ cpu.RFLAGS = s.cpu.RFLAGS ∧
      cpu.external = s.cpu.external := by
    dsimp only [cpu]
    rcases a with _ | (_ | _) <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have ipEq := same.1.trans pc
  have low : cpu.RIP.toNat + 2 ≤ 2^30 := by rw [ipEq]; cases q <;> decide
  obtain ⟨r,ans,ok⟩ := q.answer env cpu
  have leafEq : cpu.GPR[0].setWidth 32 = q.leaf := by rw [same.2.1,eax]
  rw [← leafEq] at ans
  obtain ⟨t,step,book,fixed,rip,regs,flags,ram,log⟩ :=
    cpuid_step_disabled cpu armed vmx fault limit (q.bytes cpu ipEq code) low r ans
  have hist : t.traceEventsRev = s.cpu.traceEventsRev :=
    log.trans (PrepPlan.raised_trace a s.cpu)
  have port : NoPort s.cpu.traceEventsRev t.traceEventsRev := hist.symm ▸ NoPort.same
  refine ⟨_,PrepPlan.Move.noPort (q.active pc) step port.empty.1 port.empty.2,?_⟩
  exact ⟨rip.trans (congrArg (· + 2#64) (same.1.trans pc)),
    ⟨r,ok,regs.trans (congrArg (answerRegs · r) same.2.1)⟩,
    flags.trans same.2.2.1,ram.trans same.2.2.2,rfl,fixed,book⟩

theorem top_comparison {r : Cpuid.Registers} (ok : Valid .top r) :
    condHolds 2 (cmpSpec r.1 0x80000008) = false := by
  change 0x80000008 ≤ r.1.toNat at ok
  change decide (r.1 < 0x80000008) = false
  simp only [decide_eq_false_iff_not,BitVec.lt_def]
  exact Nat.not_lt.mpr ok

theorem width_comparison {r : Cpuid.Registers} (ok : Valid .width r) :
    condHolds 2 (cmpSpec ((r.1.extractLsb' 0 8).setWidth 32) 46) = false := by
  have lo : 46 ≤ (r.1.extractLsb' 0 8).toNat := ok.1
  change decide ((r.1.extractLsb' 0 8).setWidth 32 < 46) = false
  simp only [decide_eq_false_iff_not,BitVec.lt_def,BitVec.toNat_setWidth,BitVec.reduceToNat]
  have bound := (r.1.extractLsb' 0 8).isLt
  omega

end PaQuery
end Kernel.Proofs.Direct.PrepPci
