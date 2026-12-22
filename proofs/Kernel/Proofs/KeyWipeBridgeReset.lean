import Kernel.Proofs.KeyWipeBridgeSource
import Kernel.Proofs.KeyStageNicDriver
import Kernel.Proofs.KeyColdJournalDriver
import Kernel.Proofs.RunGuardOffline

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open BootPair (ResetBranch ResetOrReportStep)
open RunGuardCold (ResetAt OfflineReturn)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y c : PlatformState} {i j k l : Nat} {o : StepObs} {P : Check}

def BeforeReset (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => Nmi.Tracked w e sig k x y o ∨ NicExec.InitCheck w e sig k x y o ∨
    ResetOrReportStep w e sig k x y o

theorem resetBranchPath (r : ResetBranch w e sig b l a i x j y) :
    Span e sig (BeforeReset w e sig) i x j y := by
  rcases r.exit with ⟨_,_,reads,_,_,_,admin,_⟩ | ⟨reads,_⟩
  · exact (reads.map (Q := BeforeReset w e sig) (fun _ _ _ _ _ h => .inr (.inr (.inl (.inl h))))).trans
      (admin.map fun _ _ _ _ _ h => .inr (.inr (.inl (.inr h))))
  · exact reads.map fun _ _ _ _ _ h => .inr (.inr (.inl (.inl h)))

theorem resetPath (h : ResetAt w e sig b j y) :
    Span e sig (BeforeReset w e sig) 0 b j y := by
  obtain ⟨_,_,_,_,_,ret,out,post,_⟩ := h.post.1
  have early := (ret.afterAt.base.path.map (Q := BeforeReset w e sig)
    (fun _ _ _ _ _ step => .inl step)).trans
    (out.boot.initSpan.map fun _ _ _ _ _ step => .inr (.inl step))
  apply early.trans
  rcases post.exit with ⟨ok,_⟩ | ⟨_,_,failed,_,shutdown,_⟩
  · exact resetBranchPath ok
  · exact (resetBranchPath failed).trans (shutdown.map fun _ _ _ _ _ s => .inr (.inr (.inr s)))

theorem BeforeReset.check (h : BeforeReset w e sig k x y o)
    (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : x.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig k x y o) : StagePath e sig k x y o ∧ Clean e sig k x y o := by
  rcases h with cold | init | (read | admin) | (stop | read)
  · exact ⟨cold.staging hw he dma bar edge,Clean.cold cold edge he⟩
  · exact ⟨init.staging hw dma bar edge,Clean.init init⟩
  · exact ⟨read.staging hw dma bar edge,Clean.read read⟩
  · exact ⟨admin.staging hw dma bar edge,Clean.admin admin⟩
  · exact ⟨stop.staging hw dma bar edge,Clean.stop stop⟩
  · exact ⟨read.staging hw dma bar edge,Clean.read read⟩

theorem extendStage (hb : Booted pin w e b) (pre : Span e sig (StagePrefix e sig) 0 b i a)
    (path : Span e sig P i a j y) (before : Registry.PC.Before (traceWith e sig b) j)
    (ring : ∀ t, i ≤ t → t < j → (traceWith e sig b t).cpu.CPL = 0)
    (check : ∀ {k u v out}, P k u v out → u.nic.cfg.dma = c6iMetalLayout.nicDma →
      u.nic.cfg.mmioBase = w.nicMmioBase → Edge e sig k u v out →
      StagePath e sig k u v out ∧ Clean e sig k u v out) :
    Span e sig (StagePrefix e sig) 0 b j y := by
  have atI := (pre.traced (b₀ := b) rfl covered_zero).2.1
  have cold := (Boundary.boot hb).cold
  have extend := path.fold (fun k x => traceWith e sig b k = x ∧ i ≤ k ∧
    (k ≤ j → Span e sig (StagePrefix e sig) 0 b k x)) ⟨atI,Nat.le_refl _,fun _ => pre⟩
  suffices h : traceWith e sig b j = y ∧ i ≤ j ∧
      (j ≤ j → Span e sig (StagePrefix e sig) 0 b j y) from h.2.2 (Nat.le_refl _)
  apply extend
  rintro k u v out ⟨atK,lo,past⟩ edge step
  subst u
  obtain ⟨atNext,_,_⟩ := next_trace (b₀ := b) (sig := sig) (k := k) edge
  refine ⟨atNext,Nat.le_succ_of_le lo,?_⟩
  intro hi
  have cfg := RunIngress.trace_cfg e sig b k
  obtain ⟨staged,clean⟩ := check step (by rw [cfg,cold.dma]) (by rw [cfg,cold.bar]) edge
  exact (past (Nat.le_of_lt hi)).snoc edge ⟨⟨staged,clean,ring k lo hi⟩,before k hi⟩

theorem resetStage (hb : Booted pin w e b) (h : ResetAt w e sig b i x) :
    Span e sig (StagePrefix e sig) 0 b i x := by
  have ticks := (h.early.traced (b₀ := b) rfl covered_zero).2.2
  exact extendStage hb (.zero _ _) (resetPath h) h.post.2.2.2.2.2.1
    (fun t lo hi => (ticks t lo hi).1) (fun step => step.check hb.1 hb.2.1)

theorem offlineStage (hb : Booted pin w e b) (h : OfflineReturn w e sig b i x j y) :
    Span e sig (StagePrefix e sig) 0 b j y := by
  have ticks := (h.path.traced h.reset.state h.reset.covered).2.2
  exact extendStage hb (resetStage hb h.reset) h.path h.before
    (fun t lo hi => (ticks t lo hi).1.ring)
    (fun step dma bar edge => ⟨step.1.staging hb.1 dma bar edge,Clean.report step.1⟩)

end Kernel.Proofs.Direct.KeyHandoff
