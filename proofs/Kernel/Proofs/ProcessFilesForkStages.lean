import Kernel.Proofs.ProcessFilesForkValue
import Kernel.Proofs.FamilyForkSuccessState
import Kernel.Proofs.FamilyForkTameIntervals

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees ProcessView ProcessView.Files
open SlotModel.ProcessRun (root_frame tailRam call_frame tailRuntime)
open SlotModel.ProcessRun.Family (StageReply ForkPoint tables_stage)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {x f d : PlatformState}
  {p c : Fin 16} {z : View} {rs : Regs}

theorem forkStageValue (before : Frame FsRun.TableBytes x.cpu.external f.cpu.external)
    (rt : FsRun.RuntimeTables w f.cpu.external) (pr : Direct.Present f.cpu.external)
    (empty : ∀ fd, (ramReadU16 f.cpu.external (Transport.fdAddr link c fd)).toNat = 0)
    (copy : Copyable x.cpu.external) (point : ForkPoint w e z d)
    (reply : StageReply rs p c (view f) z)
    (slot : 3 ≤ c.val) (state : Transport.procField link d c link.procStateOff = 1)
    (result : 0 < d.cpu.GPR[0].toInt)
    (pid : (Transport.procField link d c link.procPidOff).toNat = d.cpu.GPR[0].toNat) :
    ForkValue p x d ∧ Copyable d.cpu.external := by
  obtain ⟨y,v,a,u,bp,eq,post,st,pres⟩ := reply
  have tabFU : Frame FsRun.TableBytes f.cpu.external u.ram := by
    intro q hq
    obtain ⟨aw,out,ch,root⟩ := tables_stage (c := c) q hq
    rw [st.root.ram]
    refine (root_frame _ c _ q root).trans ((st.child.frame q ch).trans ((post.frame q out).trans ?_))
    rw [eq]
    exact call_frame _ _ q aw
  have rtU := rt.of_present tabFU (pres pr)
  have free (fd : Fin 32) : (ramReadU16 u.ram (Transport.fdAddr link c fd)).toNat = 0 := by
    have same := LoaderSpan.word32 tabFU _ (FsRun.TableBytes.fd c fd).byte
    rw [FsRun.fd_low,same,← FsRun.fd_low]
    exact empty fd
  have endFrame : Frame FsRun.TableBytes (tailRam u.ram bp p c) d.cpu.external := by
    rw [← st.done.ram]
    exact point.same.direct.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)
  have tail := tailRuntime (bp := bp) rtU (pres pr) st.diff st.small free
  have bal := (tail.of_present endFrame point.ready.toReady.present).balanced
  exact forkValueOfTail st.diff st.small st.bound bp (before.trans tabFU) endFrame
    copy bal slot state result pid

end Kernel.Proofs.Direct.ProcessFiles
