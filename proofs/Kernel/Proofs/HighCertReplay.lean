import Kernel.Proofs.HighCertPresent
import Kernel.Proofs.HighCertDma
import Kernel.Proofs.ConsoleRunStaging

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

def Target (p : Addr) := Writable p ∨ (2^32 ≤ p.toNat ∧ p.toNat < 2^38)
def Footprint (p : Addr) := Direct.Support p ∨ Support (fun _ => True) p

variable {D P : Addr → Prop} {J : Addr → UInt8 → Prop} {m : Ram}
variable {p pc : Addr} {b c : PlatformState} {t u : BusCpu} {e : PlatformEnv}
variable {w : InitialWorld} {op : Form} {x : View} {eff : Effect} {d : Write} {o : StepObs}

theorem Target.footprint (h : Target p) : Footprint p := by
  right
  rcases h with h | h
  · exact .inl ⟨h.readable,fun _ => trivial⟩
  · exact .inr h

theorem Support.footprint (h : Support D p) : Footprint p := by
  right
  rcases h with h | h
  · exact .inl ⟨h.1,fun _ => trivial⟩
  · exact .inr h

theorem Footprint.off_mmio (hw : valid w) (p : Addr) (h : Footprint p) : ¬ MmioMemory w p :=
  h.elim (outside_mmio hw p) (Support.outside hw)

theorem Footprint.off_staging (p : Addr) (h : Footprint p) : ¬ Console.Staging p := by
  rcases h with h | h
  · exact Console.Staging.off_region p (.inl h)
  intro bad
  have := bad.bounds
  unfold Support Readable Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput inRO Dma Modules at h
  omega

theorem Allowed.frame (h : Allowed m d) (r : Ram) :
    Frame (fun q => ¬ Target q) r (d.ram r) := by
  cases d with
  | none => exact .refl _
  | @store n p v =>
    obtain ⟨a,g⟩ := h
    intro q outside
    apply memStore_getElem?_of_ne
    rintro i hi rfl
    apply outside
    rcases g.mapping with high | ⟨_,low⟩
    · exact .inr (high.byte hi)
    · exact .inl (low.byte i hi)

def Uniform (e : PlatformEnv) (b : PlatformState) (t : BusCpu) : Prop :=
  BusStep e b t ∧ ∀ {m : Ram} (status : UInt8) {P : Addr → Prop},
    (∀ p, Footprint p → ¬ P p) → AgreeOutside P m b.cpu.external →
    letI : Bindings := bindAt e b
    ∃ u, Uart.instruction {b.cpu with external := m} status = some (.next u) ∧
      Replay P t u ⟨m,status,[],[]⟩

structure Issued (J : Addr → UInt8 → Prop) (e : PlatformEnv) (b : PlatformState)
    (t : BusCpu) (eff : Effect) : Prop where
  uniform : Uniform e b t
  allowed : Allowed b.cpu.external eff.write
  recorded : Journal J eff.write
  raw : Realizes (input e b) t eff

theorem Input.alternate [Bindings] {s : BusCpu} (h : Input s) (other : Uart.Bus)
    (fr : Frame Direct.Support s.external.ram other.ram) :
    Input {s with external := other} :=
  ⟨h.toCpuInput.alternate other fr,h.root,h.tables.frame (fr.mono fun _ hp => .inr (.inl hp))⟩

theorem replay {s : BusCpu} {other : Uart.Bus} (h : Realizes s t eff)
    (j : Realizes {s with external := other} u eff) (r : residue t = residue u)
    (hw : Allowed s.external.ram eff.write) (sep : ∀ p, Footprint p → ¬ P p)
    (same : AgreeOutside P other.ram s.external.ram)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) : Replay P t u other := by
  have wr := hw.log s.external
  have wr' := hw.log other
  have mem : Frame (fun p => ¬ P p) s.external.ram other.ram := same
  refine ⟨⟨h.full j r,?_,?_⟩,?_,?_⟩
  · rw [h.bus,j.bus,wr.2,wr'.2,out]
  · rw [h.bus,j.bus,Write.projection,Write.projection]
    exact fun p hp => (Write.pair (z := eff.write) mem p hp).symm
  · rw [j.bus,Write.projection]
    exact fun p hp => hw.frame _ p fun hit => sep p hit.footprint hp
  · rw [h.bus,j.bus,wr.1,wr'.1,log]

theorem Origin.issue (site : Origin D J x pc op)
    (cpu : letI : Bindings := bindAt e b; Input (input e b))
    (back : FlowCert.DmaBacked b.cpu.external)
    (vmx : b.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (ip : x.pc = pc) (same : Matches D x (view b)) (g : op.guard x) :
    ∃ t, Issued J e b t (op.eval x (sampleAt (input e b) op.bytes.length b.tsc)) := by
  letI : Bindings := bindAt e b
  obtain ⟨allowed,log,t,step,book,raw⟩ :=
    site.checked b.tsc rfl (input e b) cpu back vmx ip same g
  refine ⟨t,⟨step,?_⟩,allowed,log,raw⟩
  intro m status P sep eq
  let alt : Uart.Bus := ⟨m,status,[],[]⟩
  let s := {input e b with external := alt}
  have fr : Frame Footprint b.cpu.external m := fun p hp => eq p (sep p hp)
  have cpu' := cpu.alternate alt (fr.mono fun _ hp => .inl hp)
  have back' : FlowCert.DmaBacked m := by
    intro p hp
    rw [fr p (Target.footprint (.inl (.inr hp.bounds)))]
    exact back p hp
  have rel : Matches D (view b) (project s) := ⟨rfl,rfl,rfl,fr.mono fun _ => Support.footprint⟩
  obtain ⟨_,_,u,step',book',raw'⟩ :=
    site.checked b.tsc rfl s cpu' back' vmx ip (same.trans rel) g
  exact ⟨u,step',replay raw raw' (book.trans book'.symm) allowed sep eq rfl rfl⟩

theorem Uniform.noMmio (h : Uniform e b t) (hw : valid w) : CpuNoMmioReads w e b := by
  letI : Bindings := bindAt e b
  have step : Uart.instruction b.cpu (e.uartStatus b.stepNum) = some (.next t) := h.1
  refine ⟨{t with external := t.external.ram},t.external.writesRev.reverse,?_,?_⟩
  · unfold Uart.runCpu
    rw [step]
  · intro st other _ same
    obtain ⟨u,next,rel⟩ := h.2 st (Footprint.off_mmio hw) same
    refine ⟨{u with external := u.external.ram},?_,?_,rel.agree.ram,rel.untouched⟩
    · unfold Uart.runCpu
      rw [next,rel.agree.uart]
    · exact congrArg (fun z : BusCpu => {z with external := u.external.ram}) rel.agree.cpu

theorem Uniform.staging (h : Uniform e b t) (hw : valid w)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (step : Kernel.Proofs.Checked.Platform.step e b = .next c o) : Console.StagingStep e b c o := by
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (step.symm.trans h.1.retire)
  apply Console.StagingStep.ofReplay hw dma bar h.1
  intro y same
  have frame : AgreeOutside Console.Staging y.cpu.external b.cpu.external :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  obtain ⟨u,next,rel⟩ := h.2 (e.uartStatus y.stepNum) Footprint.off_staging frame
  refine ⟨u,?_,rel⟩
  unfold BusStep
  rw [← same.2.2.1,← same.2.2.2.2.1]
  exact next

namespace Issued
variable (issue : Issued J e b t eff)
include issue

theorem ram : t.external.ram = eff.write.ram b.cpu.external := by
  rw [issue.raw.bus,Write.projection]
  rfl

theorem frame : Frame (fun p => ¬ Target p) b.cpu.external t.external.ram := by
  rw [issue.ram]
  exact issue.allowed.frame _

theorem log : storesAt e b = eff.write.journal := by
  rw [issue.uniform.1.stores,issue.raw.bus,(issue.allowed.log _).1]
  change (eff.write.journal.reverse ++ []).reverse = _
  simp

theorem journal {p : Addr} {v : UInt8} (h : (p,v) ∈ storesAt e b) (hp : ¬ Workspace p) :
    J p v := issue.recorded p v (issue.log ▸ h) hp
end Issued

end Kernel.Proofs.Direct.HighCert
