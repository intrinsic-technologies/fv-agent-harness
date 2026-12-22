import Harness.Proofs.SchedBase
import Harness.Proofs.SchedBytes
import Harness.Proofs.SchedFP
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
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
open SchedVendor

theorem activeChange [Bindings] (h : Active root s)
    (same : fixedPart t = fixedPart {s with
      CR3 := t.CR3, ZMM := t.ZMM,
      DS := t.DS, ES := t.ES, FS := t.FS, GS := t.GS, Repeat_String_Operation := false})
    (dc : t.DS.is_code.isSome) (dd : t.DS.is_64bit_mode_data_segment.isSome)
    (eq : t.CR3 = a) (ok : IsRoot a)
    (tables : LowTables (TableBytes c6iMetalLayout) a ceiling t.external.ram) :
    Active a t := by
  let m := {s with
    CR3 := t.CR3, ZMM := t.ZMM, DS := t.DS, ES := t.ES, FS := t.FS,
    GS := t.GS, Repeat_String_Operation := false, external := t.external}
  have c : SameControls s m := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨al,small,_⟩ := rootBits ok
  have ready : Active a m := by
    exact ⟨⟨h.cpu.cs,h.cpu.efer,h.cpu.cr4,h.cpu.debug,h.cpu.aet⟩,
      ⟨h.running.event,h.running.active,h.running.sti,h.running.movss,h.running.singleStep,
       h.running.taskSwitch,h.running.breakpoint,h.running.busLock,h.running.tf,h.running.rf,
       rfl,h.running.msr⟩,h.decoder.of_sameControls c,h.kernel,h.rpl,h.csCode,h.csData,h.stack,
      h.ssCode,h.ssData,dc,dd,eq,ok,al,by omega,h.cr0,h.cr4,h.pks,h.maxPA,
      smrrUnblocked_of_sameControls c h.smrr,writeBackMemoryType_of_sameControls c h.memoryType,
      h.lam.imp fun _ => reportsCPUFeature_of_sameControls c,
      h.lass.imp fun _ => reportsCPUFeature_of_sameControls c,h.lamSup,h.lassOff,tables⟩
  exact ready.of_fixedPart same tables

theorem special (o : Ordinary r) (bank : Bank r k) (covered : r.Covered k)
    (step : letI := binding r k
            X86.Machine.step (stage r k) = some (.next t))
    (ready : @Active (binding r k) root t) (pc : t.RIP = p)
    (silent : t.external.writesRev = (stage r k).external.writesRev)
    (live : ∀ x : Word, ((stage r k).external.ram[x]?).isSome → (t.external.ram[x]?).isSome)
    {A : Nat → Prop} (bd : ∀ y, A y → y < 0x1600000)
    (mem : ∀ x : Word, ¬A x.toNat → t.external.ram[x]? = (stage r k).external.ram[x]?)
    (ctrl : KeptControls (stage r k) t) :
    Walk r k (k+1) root p A ∧ quietResult r k t := by
  letI := binding r k
  have res : quietResult r k t := by
    have u : Uart.instruction (before r k).cpu (r.env.uartStatus (before r k).stepNum) =
        some (.next t) := step
    unfold quietResult Device.processor cpuStep
    change Uart.runCpu (before r k).cpu (r.env.uartStatus (before r k).stepNum) = _
    unfold Uart.runCpu
    rw [u]
    simp only [silent]
    rfl
  have hi (x : Word) (hx : remoteByte x) : ¬A x.toNat := by
    intro hit
    have := bd _ hit
    unfold remoteByte at hx
    omega
  have eq (x : Word) (hx : region x) (ne : ¬A x.toNat) :
      (M r (k+1))[x]? = (M r k)[x]? := by
    unfold M
    rcases hx with low|high
    · rw [Device.ordinary o.booted covered (congrArg Prod.fst res) low]
      change t.external.ram[x]? = _
      rw [mem _ ne,stage_ram]
    · rw [Device.outside o.booted covered (congrArg Prod.fst res) high.excluded]
      change t.external.ram[x]? = _
      rw [mem _ ne,stage_ram]
  refine ⟨⟨⟨res.atNext o ready pc covered,bank.move ?_ (fun x hx => eq x (.inr hx) (hi x hx))⟩,
    one ?_ eq (by
      rw [res.next o]
      exact ⟨⟨ctrl.1.xcr0,ctrl.1.cr0,ctrl.1.cr4,ctrl.1.pat,ctrl.1.mtrrDefType,ctrl.1.mtrrFixed,
        ctrl.1.mtrrBase,ctrl.1.mtrrMask,ctrl.1.smrrBase,ctrl.1.smrrMask,ctrl.1.smm⟩,ctrl.2⟩)⟩,res⟩
  · intro x low hx
    unfold M
    rw [Device.ordinary o.booted covered (congrArg Prod.fst res) low]
    exact live x (by rw [stage_ram]; exact hx)
  · constructor
    intro σ monitor action sync env empty count
    apply Device.quiet sync env _ empty
    · unfold prints
      rw [show Device.processor _ _ = _ from res]
      exact count
    · obtain ⟨b,link,cfg⟩ := actual o.booted r k
      have same : monitor.bus.cfg = Boot.card r.world.deviceMac :=
        (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
      intro ram found x hit
      unfold Device.memory at found
      rw [show Device.processor _ _ = _ from res] at found
      cases found
      rw [same] at hit
      have low := (Boot.siteBounds hit).1
      change (M r k)[x]? = t.external.ram[x]?
      rw [mem x (fun h => Nat.not_lt_of_ge low (bd _ h)),stage_ram]

structure ControlOK (s : Cpu) : Prop where
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  pcide : s.CR4.PCIDE = 0

structure SaveOK [Bindings] (s : Cpu) : Prop where
  em : s.CR0.extractLsb' 2 1 = 0
  ts : s.CR0.extractLsb' 3 1 = 0
  fxsr : Prelude.ReportsCPUFeature Bindings.processor s CPUID_FXSR_Encoding true
  mapping : SaveMapping (nullDataSegment s.DS) s.GPR[7] s.GPR[7] (transferInput s 4)
  transfer : ∃ t, (fpTransfer false s).run (transferInput s 4) = (.ok (), t)

structure RestoreOK [Bindings] (s : Cpu) : Prop where
  em : s.CR0.extractLsb' 2 1 = 0
  ts : s.CR0.extractLsb' 3 1 = 0
  mapping : RestoreMapping (nullDataSegment s.DS) s.GPR[7] (transferInput s 4)
  transfer : ∃ t, (fpTransfer true s).run (transferInput s 4) = (.ok (), t)

theorem cr3Step (o : Ordinary r) (h : Here r k root 0x2074ec)
    (ctl : ControlOK (stage r k)) (di : R r k 7 = a) (valid : IsRoot a) :
    PrivKeep r k a 0x2074ef := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have b := h.dest.ready
  obtain ⟨_,bd,mask⟩ := rootBits valid
  have arg : (stage r k).GPR[7] = a := di
  have step := wide_arch_write_cr3_step _ _ h.dest.pc b.toReady b.kernel ctl.vmx ctl.pcide
    b.maxPA b.lam (by rw [arg]; exact bd) (bytes2074ec.fetch h.dest.code).bytesAt (by change _ ≤ 2^32; decide)
  let t := afterWriteCr3 (stage r k)
  have cr : t.CR3 = a := by
    change BitVec.and (stage r k).GPR[7] (BitVec.not 0xfe7#64) = _
    rw [arg,mask]
  have ok : Active a t := activeChange b rfl b.dsCode b.dsData cr valid
    (by change LowTables _ _ _ (stage r k).external.ram; rw [stage_ram]; exact h.bank.tables _ valid)
  have pc : t.RIP = 0x2074ef := by
    simp [t,afterWriteCr3,finishStep,finishDecoded,transferInput,withNextIP,afterFetches,
      beforeFetch,resetStepFields,b.running.msr,h.dest.pc]
  obtain ⟨walk,res⟩ := special (A := noWrite) o h.bank h.dest.covered step ok pc rfl (fun _ hh => hh)
    (fun _ e => False.elim e) (fun _ _ => rfl) ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  refine ⟨walk,fun j => ?_⟩
  unfold R
  rw [res.next o]
  rfl

def ExecutedFX (r : KernelRun) (k : Nat) (restore : Bool) :=
  letI := binding r k
  ∃ u, (fpTransfer restore (stage r k)).run (transferInput (stage r k) 4) = (.ok (),u) ∧
    X86.Machine.step (stage r k) = some (.next (retEntry u)) ∧
    stage r (k+1) = {retEntry u with external := (stage r (k+1)).external} ∧
    ∀ x : Word, region x → (M r (k+1))[x]? = u.external.ram[x]?

theorem executedFX (o : Ordinary r) (covered : r.Covered k) (restore : Bool)
    (run : letI := binding r k
           (fpTransfer restore (stage r k)).run (transferInput (stage r k) 4) = (.ok (),t))
    (step : letI := binding r k
            X86.Machine.step (stage r k) = some (.next (retEntry t)))
    (res : quietResult r k (retEntry t)) : ExecutedFX r k restore := by
  refine ⟨t,run,step,res.next o,?_⟩
  rintro x (low|high)
  · exact Device.ordinary o.booted covered (congrArg Prod.fst res) low
  · exact Device.outside o.booted covered (congrArg Prod.fst res) high.excluded

theorem saveStep (o : Ordinary r) (h : Here r k root 0x2074b0)
    (hw : @SaveOK (binding r k) (stage r k)) (di : R r k 7 = proc slot) :
    Walk r k (k+1) root 0x2074b4 (area (proc slot) 416) ∧
    (∀ j, R r (k+1) j = R r k j) ∧ ExecutedFX r k false := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have b := h.dest.ready
  have arg : (stage r k).GPR[7] = proc slot := di
  have low : (proc slot).toNat + 416 ≤ 0x1600000 := by rw [procNat]; omega
  obtain ⟨u,run⟩ := hw.transfer
  obtain ⟨frame,step⟩ := ctx_save_fp_frame _ _ _ u h.dest.pc b.toReady hw.em hw.ts hw.fxsr
    (bytes2074b0.fetch h.dest.code).bytesAt (by change _ ≤ 2^32; decide) (by rw [arg]; unfold ceiling; omega)
    hw.mapping run
  let t := retEntry u
  have cpu := frame.cpu
  have tables : LowTables (TableBytes c6iMetalLayout) root ceiling t.external.ram := by
    apply b.tables.of_agree
    intro x hit
    apply frame.byte
    intro j lt eq
    have high : 0x1a00000 ≤ x.toNat := hit.1
    rw [arg] at eq
    rw [←eq,small_add (by omega)] at high
    omega
  have ok : Active root t := by
    apply activeChange b _ _ _ _ b.kernelRoot tables <;> unfold t <;> rw [cpu]
    · rfl
    · exact b.dsCode
    · exact b.dsData
    · exact b.cr3eq
  have pc : t.RIP = 0x2074b4 := by
    unfold t
    rw [cpu]
    simp [retEntry,finishStep,finishDecoded,transferInput,withNextIP,afterFetches,
      beforeFetch,resetStepFields,b.running.msr,h.dest.pc]
  obtain ⟨walk,res⟩ := special (A := area (proc slot) 416) o h.bank h.dest.covered step ok pc frame.quiet frame.live
    (by unfold area; intros; omega) (by
      intro x miss
      apply frame.byte
      intro j lt eq
      rw [arg] at eq
      rw [←eq,small_add (by omega)] at miss
      exact miss (by unfold area; omega))
    (by rw [cpu]; exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩)
  refine ⟨walk,(fun j => ?_),executedFX o h.dest.covered false run step res⟩
  unfold R
  rw [res.next o]
  change reg u j = _
  rw [cpu]
  rfl

theorem restoreStep (o : Ordinary r) (h : Here r k root 0x2074c0)
    (hw : @RestoreOK (binding r k) (stage r k)) (di : R r k 7 = proc slot) :
    PrivKeep r k root 0x2074c4 ∧ R r (k+1) 7 = proc slot ∧ ExecutedFX r k true := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have b := h.dest.ready
  obtain ⟨u,run⟩ := hw.transfer
  obtain ⟨frame,mem,step⟩ := ctx_restore_fp_frame _ _ u h.dest.pc b.toReady hw.em hw.ts
    (bytes2074c0.fetch h.dest.code).bytesAt (by change _ ≤ 2^32; decide) hw.mapping run
  let t := retEntry u
  have proj : restoreProjection (transferInput (stage r k) 4) u = transferInput (stage r k) 4 := frame
  have adj : u = {transferInput (stage r k) 4 with
      oracle := u.oracle,traceEventsRev := u.traceEventsRev,
      FP87 := u.FP87,FP87_Control := u.FP87_Control,FP87_Status := u.FP87_Status,
      FP87_Tag_Word := u.FP87_Tag_Word,FP87_FOP := u.FP87_FOP,FP87_FIP := u.FP87_FIP,
      FP87_FDP := u.FP87_FDP,FP87_FCS := u.FP87_FCS,FP87_FDS := u.FP87_FDS,
      MXCSR := u.MXCSR,ZMM := u.ZMM} := by
    conv => rhs; rw [←proj]
    rfl
  have ok : Active root t := by
    apply activeChange b _ _ _ _ b.kernelRoot (by change LowTables _ _ _ u.external.ram; rw [mem]; exact b.tables)
    all_goals unfold t; rw [adj]
    · rfl
    · exact b.dsCode
    · exact b.dsData
    · exact b.cr3eq
  have pc : t.RIP = 0x2074c4 := by
    unfold t
    rw [adj]
    simp [retEntry,finishStep,finishDecoded,transferInput,withNextIP,afterFetches,
      beforeFetch,resetStepFields,b.running.msr,h.dest.pc]
  obtain ⟨walk,res⟩ := special (A := noWrite) o h.bank h.dest.covered step ok pc (congrArg Uart.Bus.writesRev mem)
    (fun x hx => by change (u.external.ram[x]?).isSome; rw [mem]; exact hx)
    (fun _ e => False.elim e) (fun x _ => by change u.external.ram[x]? = _; rw [mem])
    (by rw [adj]; exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩)
  have regs (j) : R r (k+1) j = R r k j := by
    unfold R
    rw [res.next o]
    change reg u j = _
    rw [adj]
    rfl
  exact ⟨⟨walk,regs⟩,(regs 7).trans di,executedFX o h.dest.covered true run step res⟩

end Sched
end JobChannel.HTTPS.Agent.Low
