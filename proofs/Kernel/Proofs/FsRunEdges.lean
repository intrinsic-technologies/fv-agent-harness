import Kernel.Proofs.FsRunHistory
import Kernel.Proofs.RegistryTransfer

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure ChannelEdge (b c : PlatformState) : Prop where
  skip : b.cpu.RIP ≠ lm.execCloexecPc
  used : ∀ p : Fin 4, ramReadU32 c.cpu.external (pipeAddr lm p.val) =
    ramReadU32 b.cpu.external (pipeAddr lm p.val)

variable {b c init : PlatformState} {s : TraceStates} {k l : Nat} {owner : Owners}
  {e : PlatformEnv} {sig : SignalSchedule} {P : Check}

theorem ChannelEdge.of_frame (skip : b.cpu.RIP ≠ lm.execCloexecPc)
    (fr : Frame Registry.fileBytes b.cpu.external c.cpu.external) : ChannelEdge b c := by
  refine ⟨skip,?_⟩
  intro p
  have area := Registry.pipe_inside ⟨p.val,by omega⟩
  exact LoaderSpan.word32 fr _ (fun j hj => area.byte j (by omega))

def ChannelPath (s : TraceStates) (k l : Nat) : Prop :=
  ∀ t, k ≤ t → t < l → ChannelEdge (s t) (s (t+1))

theorem ChannelPath.keeps (path : ChannelPath s k l) {p : Nat}
    (boot : bootPipe lm s k p) : KeepsPipe s k l p := by
  obtain ⟨small,_,lo,_,continuous⟩ := boot
  have active (j : Nat) (a : k ≤ j) (b : j ≤ l) :
      ramReadU32 (s j).cpu.external (pipeAddr lm p) = 1 := by
    induction j with
    | zero => exact continuous 0 (by omega) (by omega)
    | succ j ih =>
      by_cases eq : j+1 = k
      · rw [eq]; exact continuous k lo (Nat.le_refl _)
      · exact ((path j (by omega) (by omega)).used ⟨p,small⟩).trans (ih (by omega) (by omega))
  exact fun j a b => active j (by omega) b

theorem ChannelPath.skips (path : ChannelPath s k l) (i : Fin 16) : SkipsExec s k l i :=
  fun t lo hi _ hit => ((path t lo hi).skip hit).elim

theorem Channels.of_edges (h : Channels s k owner)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3) (le : k ≤ l) (path : ChannelPath s k l)
    (same : SameChannels (s k).cpu.external (s l).cpu.external)
    (prior : ∀ i, live lm (s l) i → live lm (s k) i)
    (identity : ∀ i, live lm (s l) i → original lm s k i → original lm s l i) :
    Channels s l owner :=
  h.frame_span seen le path.skips (fun _ => path.keeps) same prior identity

theorem Channels.of_span (h : Channels (traceWith e sig init) k owner)
    (seen : ∃ u ≤ k, (traceWith e sig init u).cpu.CPL = 3)
    (start : traceWith e sig init k = b) (cov : CoveredPrefix e sig init k)
    (span : Span e sig P k b l c)
    (edge : ∀ t a d o, P t a d o → ChannelEdge a d)
    (same : SameChannels b.cpu.external c.cpu.external)
    (prior : ∀ i, live lm c i → live lm b i)
    (roles : ProcessRun.Roles (traceWith e sig init) l) :
    Channels (traceWith e sig init) l owner := by
  obtain ⟨_,stop,checks⟩ := span.traced start cov
  have le := span.fold (fun j _ => k ≤ j) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le.step h)
  apply h.of_edges seen le
  · exact fun t lo hi => edge t _ _ _ (checks t lo hi)
  · rw [start,stop]; exact same
  · rw [start,stop]; exact prior
  · exact fun i alive old => (roles.boot i alive old.1).1

end Kernel.Proofs.Direct.FsRun
