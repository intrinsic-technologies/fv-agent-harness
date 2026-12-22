import Kernel.Proofs.FamilyVmPhysBrk
import Kernel.Proofs.FamilyVmPhysGrowFinish
import Kernel.Proofs.FamilyVmPhysGrowAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes
  PidStep slotNum current_load same_current OutsideCall raxCell rax_field AtSchedule)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources PeerState PeerImage)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_inside field_nat field_load fieldAddr)
open Kernel.Proofs.Direct.UserAlloc (kept BrkBounds brkArea)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (cell procTF)
open SlotModel.UserAlloc.Brk (value grows)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Reply stateCell state_field)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n : Nat} {i : Fin 16} {ip : Addr} {s : Fin 16} {x u : View} {v : Addr}

structure BrkPostedP (s : Fin 16) (x : View) (v : Addr) (y : View) : Prop extends AtSchedule y where
  value : WordAt y.ram (raxCell s) v
  frame : Frame (fun p => kept s p ∧ offResult s p ∧ Inputs p) x.ram y.ram
  bounds : BrkBounds y.ram s

omit [Kernel.Proofs.NetworkConfig] in
theorem brkPostedOf {z t : View} {m : Ram} (h : Brk.Returned s u v z) (sched : AtSchedule t)
    (fr : Frame Inputs z.ram m) (eq : t.ram = memStore m (raxCell s) v) : BrkPostedP s u v t := by
  have store : Frame (offResult s) m t.ram := eq.symm ▸ storeResult s m v
  refine ⟨sched,?_,?_,?_⟩
  · rw [eq]
    exact WordAt.write _ _ _
  · exact (h.result.frame.mono fun _ h => h.1).trans
      ((fr.mono fun _ h => h.2.2).trans (store.mono fun _ h => h.2.1))
  · exact resultBrk store (h.result.bounds.frame (fr.mono fun _ h => brkAreaInput h))

def PBrkTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check := fun t a d o =>
  PLogR w e sig t a d o ∨ PHist w e sig t a d o

theorem pbrkBody (he : EnvValid c6iMetalLayout e) (sel : Selected w e s b)
    (r : Started s 18 x u) (mt0 : Matches u (view b)) (imgX : UserState.Image x.ram)
    (ar : Arena s x.ram) (bb : BrkBounds x.ram s) (ng : ¬ grows s (argView x)) :
    ∃ m, Resume.PlanCost e sig (PBrkTick w e sig) m k b (fun l d =>
      Span e sig (PBrkTick w e sig) k b l d ∧ k + 14 ≤ l ∧ Selected w e s d ∧ Kept b d ∧
        DataKept b d ∧ ∃ z, BrkPostedP s u (value s u) z ∧ Matches z (view d)) := by
  have ng' : ¬ grows s u := fun g => ng ((growsAt r).mp g)
  have bu := r.brk bb
  have imgU := imgX.frame r.protected
  have fin := prrunKept (k := k) (sig := sig) he sel mt0
    (Brk.pnonGrowingJ r.pc r.proc r.sp r.ret bu (r.arena ar) ng')
    (fun z c q mt ready => imageVia (q.result.image imgU) (matchTables mt) ready)
  obtain ⟨m3,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
      Span e sig (PBrkTick w e sig) k b l d ∧ k + 14 ≤ l ∧ Selected w e s d ∧ Kept b d ∧
        DataKept b d ∧ ∃ z, BrkPostedP s u (value s u) z ∧ Matches z (view d))
    (fin.map (Q := PBrkTick w e sig) fun _ _ _ _ _ h => .inl h) (fun {l3 c3} post3 => by
      obtain ⟨log3,len3,sel3,k3,d3,y2,ret,mt3⟩ := post3
      have fr := ret.result.frame
      have rep : Reply s (view c3) :=
        ⟨mt3.pc.trans ret.pc,by rw [mt3.regs]; exact ret.sp,
          by rw [mt3.regs]; exact ret.bx.trans r.dispatch.bx,
          by rw [mt3.regs]; exact ret.r15.trans r.dispatch.index⟩
      have top : memLoad (view c3).ram 0x123ff48 64 = 0x2070b2 :=
        (mt3.mem.load ⟨by decide,by decide,fun q lo hi => by
          simp only [BitVec.reduceToNat] at lo hi
          exact stackInput (by omega) (by omega)⟩).trans (r.dispatch.stack fr)
      have ready : memLoad (view c3).ram (stateCell s) 32 = 1 := by
        have p1 := field_nat s (off := 688) (by decide)
        refine (mt3.mem.load ?_).trans (r.dispatch.state fr)
        rw [state_field]
        exact ⟨by omega,by omega,fun q lo hi => FsRun.Records.input (by unfold FsRun.Records; omega)⟩
      have v0 : (view c3).regs[0] = value s u := by rw [mt3.regs]; exact ret.value
      have nb : (view c3).regs[0] ≠ KernelObjects.Dispatch.kBlock := by rw [v0]; exact valueNonblocking bu
      have reply := RunGuardCold.Fresh.VisitWrite.replyPlan (sig := sig) (l := l3) he rep top ready nb
        sel3.ready sel3.kernel
      refine ⟨14,(reply.history.map (Q := PBrkTick w e sig)
        fun _ _ _ _ _ h => .inr h).weaken ?_⟩
      rintro l' d ⟨rlog,rlen,_,_,rd,kcd,kp,dk,t,atS,tram,mtd⟩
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
        by omega,seld,k3.trans kp,d3.trans dk,t,brkPostedOf ret atS mt3.mem tram,mtd⟩)
  exact ⟨_,total⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
