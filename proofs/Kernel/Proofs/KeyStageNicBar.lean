import Kernel.Proofs.ConsoleRunStaging
import Kernel.Proofs.NicBarPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c y : PlatformState} {i : Nat} {o : StepObs} {t : BusCpu}

theorem NicExec.Quiet.staging (h : NicExec.Quiet w e sig i a c o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a c o) : Console.StagingStep e (raiseSignal (sig i) a) c o := by
  obtain ⟨_,issue⟩ := h.uniform
  have nic := (raised_fields (sig i) a).1
  exact Console.StagingStep.ofUniform hw (by rw [nic,dma]) (by rw [nic,bar]) issue edge

omit [Kernel.Proofs.NetworkConfig] in
theorem Console.Staging.offBar (p : Addr) (lo : 0xa8000000 ≤ p.toNat)
    (hi : p.toNat < 0xa8002000) : ¬ Console.Staging p := by
  intro hit
  have := hit.bounds
  omega

variable {pc next base : Addr} {r : BitVec 5} {off : Nat} {src : NicBar.Source}

theorem NicBar.At.stagingReplay (site : NicBar.At pc next r base off src)
    (ready : NicBar.Ready w e a) (clear : ¬ Resume.Pending a) (ip : a.cpu.RIP = pc)
    (reg : (view a).reg r = base) (bus : BusStep e a t)
    (same : StatesAgreeOutside Console.Staging a y) :
    ∃ u, BusStep e y u ∧ Replay Console.Staging t u (input e y).external := by
  letI : Bindings := bindAt e a
  let s := input e a
  let other := (input e y).external
  have pair : Frame (fun p => ¬ Console.Staging p) s.external.ram other.ram :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  have support : Frame Support s.external.ram other.ram :=
    pair.mono fun p hp => Console.Staging.off_region p (.inl hp)
  have tables : Frame BootPT.area s.external.ram other.ram :=
    support.mono fun _ hp => .inr (.inl hp)
  have backing : NicBar.Backed other.ram := by
    intro p lo hi
    rw [pair p (Console.Staging.offBar p lo hi)]
    exact ready.backed p lo hi
  have cpu := ready.cpu.cpuInput clear
  obtain ⟨v,issued,book,raw⟩ := site.raw (s := s) cpu ready.root ready.boot ready.slots
    ready.backed ip reg
  have eq : v = t := RunSecurity.bus_unique (show BusStep e a v from issued) bus
  subst v
  obtain ⟨u,issued',book',raw'⟩ := site.raw (cpu.alternate other support) ready.root
    (ready.boot.frame tables) (ready.slots.frame tables) backing ip reg
  have left := site.bus raw
  have right := site.bus raw'
  rw [src.alternate] at right
  rw [NicBar.effect_alternate] at raw'
  refine ⟨u,?_,⟨raw.full raw' (book.trans book'.symm),?_,?_⟩,?_,?_⟩
  · unfold BusStep
    rw [← same.2.2.1,← same.2.2.2.2.1]
    exact issued'
  · rw [left,right]
    rfl
  · rw [left,right]
    exact fun p hp => (pair.storeBoth (NicBar.ptr off) (src.value (project s)) p hp).symm
  · rw [right]
    have lo := site.word.lo
    have hi := site.word.hi
    refine Frame.afterWrite _ (NicBar.ptr off) (src.value (project s)) (Frame.refl _)
      (by omega) ?_
    intro p hit lower upper
    exact Console.Staging.offBar p (by omega) (by omega) hit
  · rw [left,right]
    rfl

theorem NicBar.Retirement.staging (h : NicBar.Retirement w e sig next off src i a c o) :
    Console.StagingStep e (raiseSignal (sig i) a) c o := by
  obtain ⟨_,_,_,site,ip,reg⟩ := h.site
  have ready := h.before.raise (sig i)
  obtain ⟨t,issued,rfl,rfl⟩ := h.bus
  refine Console.StagingStep.ofReplay ready.cpu.world ready.dma ready.bar issued.step
    (fun _ same => site.stagingReplay ready h.clear ?_ ?_ issued.step same)
  · exact (raised_fields (sig i) a).2.2.2.2.2.1.trans ip
  · rw [view_raise]
    exact reg

theorem NicBar.Checked.staging (h : NicBar.Checked w e sig i a c o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a c o) : Console.StagingStep e (raiseSignal (sig i) a) c o := by
  rcases h with pause | ⟨_,_,_,store⟩
  · exact pause.quiet.staging hw dma bar edge
  · exact store.staging

end Kernel.Proofs.Direct
