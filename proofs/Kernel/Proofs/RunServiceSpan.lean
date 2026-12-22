import Kernel.Proofs.RunServiceCpuFrameDma
import Kernel.Proofs.RunServiceHeld
import Kernel.Proofs.NicExecLive
import Kernel.Proofs.RunServiceTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {live : List RxCompletion} {c : RxCompletion}
  {o : StepObs} {m n : Ram} {t : BusCpu}

theorem Preserves.quiet (q : NicExec.Quiet w e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) : Preserves e sig k x y o := by
  obtain ⟨m,mem,frame⟩ := q.retired
  have data : CpuDma e sig k x :=
    ⟨m,mem,frame.mono fun _ hp => .inl (by rw [dma]; exact hp)⟩
  refine data.preserves q.tracked.quiet.2.2
    ⟨?_,m,mem,frame.mono fun _ hp => .inr (NicBar.ConfigBytes.bar x.nic.cfg hp)⟩
  rw [q.tracked.quiet.2.2]
  intro _ hit
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem Running.edge (a : Running e sig b k h live x)
    (step : Edge e sig k x y o) (p : Preserves e sig k x y o) :
    (∃ tail, Running e sig b (k+1) h (live ++ tail) y) ∧
      ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  have events := p.eventsAt step bus
  have guard := a.capture step bus p
  exact ⟨a.step bus (p.bus bus) events guard,fun _ used => a.hold used t (p.bus bus) events guard⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Running.through (a : Running e sig b k h live x)
    (path : Span e sig (Preserves e sig) k x j y) :
    (∃ tail, Running e sig b j h (live ++ tail) y) ∧
      ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external := by
  induction path with
  | zero => exact ⟨⟨[],by simpa using a⟩,fun _ _ => .refl _⟩
  | snoc _ step p ih =>
    obtain ⟨⟨old,inv⟩,frame⟩ := ih
    obtain ⟨⟨tail,after⟩,hold⟩ := inv.edge step p
    exact ⟨⟨old ++ tail,by rw [← List.append_assoc]; exact after⟩,
      fun d used => (frame d used).trans (hold d (List.mem_append.mpr (.inl used)))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.through (inv : Active e sig b h live k x)
    (path : Span e sig (Preserves e sig) k x j y) :
    Active e sig b h live j y ∧ ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external := by
  obtain ⟨prev,run⟩ := inv
  obtain ⟨⟨tail,next⟩,keep⟩ := run.through path
  exact ⟨⟨prev ++ tail,by rw [← List.append_assoc]; exact next⟩,
    fun _ used => keep _ (List.mem_append.mpr (.inl used))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.edge (inv : Active e sig b h live k x)
    (edge : Edge e sig k x y o) (safe : Preserves e sig k x y o) :
    Active e sig b h live (k+1) y ∧
    ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external :=
  inv.through ((Span.zero _ _).snoc edge safe)

theorem Running.follow (a : Running e sig b k h live x)
    (path : Span e sig (NicExec.Quiet w e sig) k x j y) :
    (∃ tail, Running e sig b j h (live ++ tail) y) ∧
      ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external := by
  apply a.through
  have proof := path.fold (fun i z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      Span e sig (Preserves e sig) k x i z)
    ⟨a.dma,.zero _ _⟩ fun _ _ _ _ prev step q =>
      ⟨by rw [step.timing.2.2.1,prev.1],prev.2.snoc step (.quiet q prev.1)⟩
  exact proof.2

omit [Kernel.Proofs.NetworkConfig] in
theorem Running.copy (a : Running e sig b k h (c :: live) x)
    (path : Span e sig (Preserves e sig) k x j y) :
    Descriptor y.cpu.external h c ∧ y.nic.dev.rxPoolHasId c.id = false ∧
      ∃ f : ByteArray, f.size = c.len ∧ Payload x.cpu.external c.id c.metadata.offset.toNat f ∧
        Payload y.cpu.external c.id c.metadata.offset.toNat f ∧
        (Whole x.cpu.external h → Origin e sig b k h f) := by
  obtain ⟨⟨tail,after⟩,frame⟩ := a.through path
  have kept := frame c List.mem_cons_self
  obtain ⟨desc,pkt⟩ := a.ring.current
  obtain ⟨f,len,bytes,src⟩ := pkt.data
  rw [a.ring.rank] at src
  refine ⟨after.ring.current.1,after.ring.no_reuse List.mem_cons_self,
    f,len,bytes,bytes.frame pkt.small (by rw [len]; exact pkt.fits) ?_,
    fun full => src (desc.whole.mp full)⟩
  exact kept.mono (fun _ buf => .inr buf)

end Kernel.Proofs.Direct.RunService
