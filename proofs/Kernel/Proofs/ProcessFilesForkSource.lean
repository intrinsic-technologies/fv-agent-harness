import Kernel.Proofs.ProcessFilesForkPool
import Kernel.Proofs.ProcessFilesForkStages
import Kernel.Proofs.AssemblyPhysicalRoute
import Kernel.Proofs.AssemblyLiveReplay
import Kernel.Proofs.FamilyForkQueueSuccess

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessView ProcessView.Files
open Direct.ProcessRun (RoleBytes fieldAddr role_inside)
open SlotModel.ProcessRun (copyRam)
open SlotModel.ProcessRun.Family (ForkWithTrapWords StageReply ForkPoint ForkReply)
open SlotModel.SysTransition (ForkNM scratch_tables)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f d : PlatformState} {p c : Fin 16} {j h : Nat} {z : View} {rs : Regs}

theorem forkSourceTables {m n : Ram} (fr : Frame (ForkNM p) m n) :
    Frame FsRun.TableBytes m n :=
  fr.mono fun q hp => ⟨hp.records.input,hp.call p,scratch_tables q hp⟩

variable [Kernel.Proofs.NetworkConfig]

theorem forkChildEmpty (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (fa : ForkWithTrapWords w e sig b j p h x) (free : memLoad x.cpu.external (fieldAddr c 688) 32 = 0)
    (fr : Frame (ForkNM p) (traceWith e sig b j).cpu.external f.cpu.external)
    (fd : Fin 32) :
    (ramReadU16 f.cpu.external (Transport.fdAddr link c fd)).toNat = 0 := by
  have dormant := ent.prior.2.1.1.1.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
  have roles : Frame RoleBytes (traceWith e sig b j).cpu.external x.cpu.external :=
    fa.frame.guards.mono fun _ hp => .inr hp
  have state : memLoad (traceWith e sig b j).cpu.external (fieldAddr c 688) 32 = 0 :=
    (roles.load (n := 32) (role_inside c (off := 688) (by decide) (by decide))).symm.trans free
  have same := LoaderSpan.word32 (forkSourceTables fr) _ (FsRun.TableBytes.fd c fd).byte
  rw [FsRun.fd_low,same,← FsRun.fd_low]
  exact dormant c (.inl state) fd

theorem forkSuccessValue (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (fa : ForkWithTrapWords w e sig b j p h x) (free : memLoad x.cpu.external (fieldAddr c 688) 32 = 0)
    (fr : Frame (ForkNM p) (traceWith e sig b j).cpu.external f.cpu.external)
    (pr : Direct.Present f.cpu.external) (copy : Copyable (traceWith e sig b j).cpu.external)
    (point : ForkPoint w e z d) (reply : StageReply rs p c (view f) z)
    (slot : 3 ≤ c.val) (state : Transport.procField link d c link.procStateOff = 1)
    (result : 0 < d.cpu.GPR[0].toInt)
    (pid : (Transport.procField link d c link.procPidOff).toNat = d.cpu.GPR[0].toNat) :
    ForkValue p (traceWith e sig b j) d ∧ Copyable d.cpu.external := by
  have tables := forkSourceTables fr
  exact forkStageValue tables (ent.src.resources.tables.of_present tables pr) pr
    (forkChildEmpty ent fa free fr) copy point reply slot state result pid

theorem forkFailedValue (fr : Frame (ForkNM p) x.cpu.external f.cpu.external)
    (bad : ¬ Direct.UserImage.acceptable (copyRam f.cpu.external) p c)
    (point : ForkPoint w e z d) (reply : ForkReply rs p c (view f) z) :
    ForkValue p x d := by
  obtain ⟨same,neg⟩ := forkNoMem (x := view f) (p := p) (c := c) bad point reply
  exact ⟨surviveTables ((forkSourceTables fr).trans same),.inl neg⟩

end Kernel.Proofs.Direct.ProcessFiles
