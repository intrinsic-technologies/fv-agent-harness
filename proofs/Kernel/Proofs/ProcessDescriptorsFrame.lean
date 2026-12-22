import Kernel.Proofs.ServiceNoFileFrame
import Kernel.Proofs.ProcessChildrenFrame
import Kernel.Proofs.BlockFrameDispatch
import Kernel.Proofs.ProcessDescriptors
import Kernel.Proofs.BlockFrameHistory

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.FsRun (SameChannels KeepsPipe ChannelPath ChannelEdge)

structure Fixed (a : KernelArtifact) (s : TraceStates) (l : Nat) : Prop where
  bound : ∀ (i : Slot) (fd : Fin 32), Transport.original link s l i →
    Transport.endpoint i.val fd.val ≠ 0 →
    (∀ t, t < l → Call a s i t → ¬ Rebinds (s t) fd.val) → Bound s i l fd
  history : BlockFrame.History s l
  copy : ProcessFiles.Copyable (s l).cpu.external
  service : ServiceNoFile.Safe (s l).cpu.external

variable {a : KernelArtifact} {s : TraceStates} {i : Slot} {k l : Nat} {fd : Fin 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem original_prior (h : Transport.original link s l i)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3) (le : k ≤ l) : Transport.original link s k i := by
  obtain ⟨small,start,_,first,hist⟩ := h
  obtain ⟨u,hu,user⟩ := seen
  have early : start ≤ u := Nat.le_of_not_lt fun lt => first.2 u lt user
  exact ⟨small,start,by omega,first,fun j lo hi => hist j lo (by omega)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Bound.frame (h : Bound s i k fd) (le : k ≤ l)
    (keep : ∀ p, Transport.bootPipe link s k p → KeepsPipe s k l p)
    (same : SameChannels (s k).cpu.external (s l).cpu.external) : Bound s i l fd := by
  obtain ⟨p,write,idx,boot,o,oi,⟨num,refs⟩,kind,obj⟩ := h
  refine ⟨p,write,idx,FsRun.boot_after boot le (keep _ boot),o,oi,⟨?_,?_⟩,?_,?_⟩
  · rw [FsRun.fd_low,← same.fd,← FsRun.fd_low]
    exact num
  · rw [← same.refs o]
    exact refs
  · exact (same.kind o).symm.trans kind
  · rw [← same.obj o]
    exact obj

theorem Fixed.frame_span (h : Fixed a s k)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3) (le : k ≤ l)
    (inside : BlockFrame.Interior s k l)
    (keep : ∀ p, Transport.bootPipe link s k p → KeepsPipe s k l p)
    (same : SameChannels (s k).cpu.external (s l).cpu.external) : Fixed a s l := by
  refine ⟨?_,h.history.channels le inside keep same,h.copy.frame same,
    h.service.frame same⟩
  intro i fd orig nz hist
  exact (h.bound i fd (original_prior orig seen le) nz
    (fun t lt c => hist t (by omega) c)).frame le keep same

theorem Fixed.of_edges (h : Fixed a s k)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3) (le : k ≤ l)
    (inside : BlockFrame.Interior s k l) (path : ChannelPath s k l)
    (same : SameChannels (s k).cpu.external (s l).cpu.external) : Fixed a s l :=
  h.frame_span seen le inside (fun _ => path.keeps) same

theorem Fixed.frame_after (h : Fixed a s k)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3)
    (same : SameChannels (s k).cpu.external (s (k+1)).cpu.external) : Fixed a s (k+1) := by
  refine h.frame_span seen (by omega) (by intro t lo hi; omega) ?_ same
  intro p boot t lo hi
  rw [show t = k+1 by omega,← same.used ⟨p,boot.1⟩]
  obtain ⟨_,_,start,_,continuous⟩ := boot
  exact continuous k start (Nat.le_refl _)

theorem Fixed.of_span {e : PlatformEnv} {sig : SignalSchedule} {init b c : PlatformState}
    {P : Check} (h : Fixed a (traceWith e sig init) k)
    (seen : ∃ u ≤ k, (traceWith e sig init u).cpu.CPL = 3)
    (start : traceWith e sig init k = b) (cov : CoveredPrefix e sig init k)
    (span : Span e sig P k b l c)
    (edge : ∀ t a d o, P t a d o → ChannelEdge a d ∧ a.cpu.CPL = 0)
    (same : SameChannels b.cpu.external c.cpu.external) :
    Fixed a (traceWith e sig init) l := by
  obtain ⟨_,stop,checks⟩ := span.traced start cov
  have le := span.fold (fun j _ => k ≤ j) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le.step h)
  apply h.of_edges seen le
  · intro t lo hi
    rw [(edge t _ _ _ (checks t (by omega) hi)).2]
    decide
  · exact fun t lo hi => (edge t _ _ _ (checks t lo hi)).1
  · rw [start,stop]; exact same

theorem Fixed.of_spanC {e : PlatformEnv} {sig : SignalSchedule} {init b c : PlatformState}
    {P : Check} (h : Fixed a (traceWith e sig init) k)
    (seen : ∃ u ≤ k, (traceWith e sig init u).cpu.CPL = 3)
    (start : traceWith e sig init k = b) (cov : CoveredPrefix e sig init k)
    (span : Span e sig P k b l c)
    (edge : ∀ t a d o, P t a d o → ChannelEdge a d ∧ a.cpu.CPL = 0)
    (same : SameChannels b.cpu.external c.cpu.external)
    (_prior : ∀ i, Transport.live FsRun.lm c i → Transport.live FsRun.lm b i)
    (_roles : ProcessRun.Roles (traceWith e sig init) l) :
    Fixed a (traceWith e sig init) l :=
  h.of_span seen start cov span edge same

theorem Fixed.start (top : Transport.initialTopology link s k) (first : FirstUser s k) :
    Fixed a s k :=
  ⟨fun _ _ _ nz _ => bound_first top first nz,BlockFrame.History.start first,
    ProcessFiles.Copyable.initial top,ServiceNoFile.Safe.initial top⟩

end Kernel.Proofs.Direct.ProcessDescriptors
