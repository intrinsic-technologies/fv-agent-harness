import Kernel.Proofs.ProcessRunKillVictimResources
import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.PrepCleanupOrphan
import Kernel.Proofs.RunGuardAnswerChannels
import Kernel.Proofs.UserFaultRolesTrapScan
import Kernel.Proofs.ProcessDescriptorsAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains NoAllocationOn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr} {t : Nat}

namespace AtVictim
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem commons {v : Fin 16} {jj q s r : Nat} {c z u f : PlatformState}
    (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j) (traceWith e sig b (j+1))
      (obsWith e sig b j))
    (release : Span e sig (FaultDispatch.AvoidTrap.Step
      (ReleaseP (UsedAt (SlotModel.ProcessRun.releasedRam (view d) v Kill.base))) w e sig) l d jj c)
    (sub : ∀ r, UsedAt c.cpu.external r →
      UsedAt (SlotModel.ProcessRun.releasedRam (view d) v Kill.base) r)
    (kept : Retains d.cpu.external c.cpu.external)
    (unmap : Span e sig (FaultDispatch.PrepCleanup.Tick w e sig) jj c q z)
    (scan : Span e sig (TrapScanStep w e sig) q z s u)
    (tail : Span e sig (SysTransition.History.Step w e sig) s u r f)
    (rt : FsRun.RuntimeTables w f.cpu.external) (tables : UserRun.TableFrame d f)
    (sel : SlotModel.Selected w e i f) (dev : Assembly.Device w e sig b r f)
    (fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l)
    (others : ∀ q : Fin 16, q ≠ v → ∀ f : Fin 32,
      ramReadU32 c.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f) =
        ramReadU32 d.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f))
    (dead : ¬ Transport.live KernelLinkMap.pinned f v) :
    Assembly.Commons w e sig b r f := by
  obtain ⟨_,_,tb,owner,history⟩ := h.service hb src log
  have sweep : Span e sig (RunGuardCold.AnswerChannels.Pass (UsedAt c.cpu.external)) l d jj c := by
    apply release.map
    intro _ _ _ _ _ hit
    obtain ⟨fr,skip,_⟩ := FaultDispatch.AvoidTrap.Step.release sub hit
    exact ⟨.inl (fr.mono fun _ hp => .inl hp),skip,
      NoAllocationOn.ofFrame (fr.mono fun _ hp => .inr hp)⟩
  have after : Span e sig RunGuardCold.AnswerChannels.Fixed jj c r f :=
    (unmap.map fun _ _ _ _ _ st =>
      ⟨.inl (st.frame.mono fun _ hp => .inl hp),st.kept.skip,st.files⟩).trans
    ((scan.map fun _ _ _ _ _ st => ⟨st.1.2.1,st.2,st.1.2.2.1⟩).trans
    (tail.map fun _ _ _ _ _ st =>
      ⟨.inl (st.request.2.mono fun _ hp => .inl (.inr hp)),st.skip,st.files⟩))
  have clocks := ((((release.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.1.1.priv.1).trans
    (unmap.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.kept.cleanup.priv.1)).trans
    (scan.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.1.1.priv.1)).trans
    (tail.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.request.kernel.priv.1))
  have fresh := RunGuardCold.AnswerChannels.channels history h.state h.covered (.zero _ _) sweep
    kept after rt
  exact ⟨fresh.roles,⟨owner,fresh.channels⟩,rt.files,rt.balanced,rt.ends,tb.trans tables,
    sel.memory,dev,ProcessDescriptors.Fixed.answerSweep fixed history.seen h.state h.covered
      (BlockFrame.Interior.span h.state h.covered clocks (fun hit => hit))
      (.zero _ _) sweep kept after rt others dead⟩

end AtVictim

end Kernel.Proofs.Direct.SlotModel.ProcessKill
