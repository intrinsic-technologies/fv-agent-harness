import Kernel.Proofs.FamilyVmPhysMunmapRow
import Kernel.Proofs.FamilyVmMmapEarlyPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes
  PidStep slotNum current_load same_current OutsideCall AtSchedule raxCell rax_field Reply stateCell
  state_field rax_inside)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources PeerState PeerImage)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_inside field_nat field_load fieldAddr)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {s : Fin 16} {x u : View} {v : Addr} {k : Nat}

theorem preturnedBody {N n : Nat} (he : EnvValid c6iMetalLayout e) (sel : Selected w e s b)
    (r : Started s N x u) (mt0 : Matches u (view b)) (imgX : UserState.Image x.ram)
    (run : PRRun s n u (Unmap.Returned s u v)) (nbv : v ≠ KernelObjects.Dispatch.kBlock) :
    ∃ m, Resume.PlanCost e sig (PBrkTick w e sig) m k b (fun l d =>
      Span e sig (PBrkTick w e sig) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
        Kernel.Proofs.Direct.SlotModel.UserAlloc.Scheduled s u v (view d)) := by
  have imgU := imgX.frame r.protected
  have fin := prrunKept (k := k) (sig := sig) he sel mt0
    run
    (fun z c q mt ready => imageVia (q.effect.image imgU) (matchTables mt) ready)
  obtain ⟨m3,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
      Span e sig (PBrkTick w e sig) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
        Kernel.Proofs.Direct.SlotModel.UserAlloc.Scheduled s u v (view d))
    (fin.map (Q := PBrkTick w e sig) fun _ _ _ _ _ h => .inl h) (fun {l3 c3} post3 => by
      obtain ⟨log3,_,sel3,k3,d3,y2,ret,mt3⟩ := post3
      have kf := ret.effect.kept
      have rp := r.dispatch.reply ret
      have rep : Reply s (view c3) :=
        ⟨mt3.pc.trans rp.pc,by rw [mt3.regs]; exact rp.sp,by rw [mt3.regs]; exact rp.bx,
          by rw [mt3.regs]; exact rp.stride⟩
      have top : memLoad (view c3).ram 0x123ff48 64 = 0x2070b2 :=
        (mt3.mem.load ⟨by decide,by decide,fun q lo hi => by
          simp only [BitVec.reduceToNat] at lo hi
          exact stackInput (by omega) (by omega)⟩).trans (r.dispatch.stack kf)
      have ready : memLoad (view c3).ram (stateCell s) 32 = 1 := by
        have p1 := field_nat s (off := 688) (by decide)
        refine (mt3.mem.load ?_).trans (r.dispatch.state kf)
        rw [state_field]
        exact ⟨by omega,by omega,fun q lo hi => FsRun.Records.input (by unfold FsRun.Records; omega)⟩
      have v0 : (view c3).regs[0] = v := by
        rw [mt3.regs]
        exact ret.value
      have nb : (view c3).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
        rw [v0]
        exact nbv
      have reply := RunGuardCold.Fresh.VisitWrite.replyPlan (sig := sig) (l := l3) he rep top ready nb
        sel3.ready sel3.kernel
      refine ⟨14,(reply.history.map (Q := PBrkTick w e sig)
        fun _ _ _ _ _ h => .inr h).weaken ?_⟩
      rintro l' d ⟨rlog,_,_,_,rd,kcd,kp,dk,t,atS,tram,mtd⟩
      have path := rlog.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ h => (histVm (model := c3) h).step.1
      have tbl : Frame BootPT.area c3.cpu.external d.cpu.external := by
        have st : Frame BootPT.area (view c3).ram t.ram := by
          rw [tram]
          exact raxTables s _ _
        exact st.trans (matchTables mtd)
      have seld : Selected w e s d :=
        ⟨rd,kcd,sel3.system.transfer kp.regs,rd.image sel3.image tbl,kp.root.trans sel3.root,
          ReloadEvent.memory path sel3.ready rd kp sel3.memory,by rw [dk.debugctl]; exact sel3.off⟩
      rw [v0] at tram
      exact ⟨(log3.map fun _ _ _ _ _ h => .inl h).trans (rlog.map fun _ _ _ _ _ h => .inr h),
        seld,k3.trans kp,d3.trans dk,munmapScheduled ret atS mt3.mem tram mtd rd⟩)
  exact ⟨_,total⟩

end

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j n : Nat} {i : Fin 16} {ip : Addr}

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
