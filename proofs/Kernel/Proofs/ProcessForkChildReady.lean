import Kernel.Proofs.ProcessForkIdentified
import Kernel.Proofs.FamilyVmMapLoggedVm

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall)
open SlotModel.ProcessRun.Family (forkResponse copyCapability forker_ne_zero copyIssueReads forkBirth
  forkSuccessReady)
open NetRun.DenialVisit
open ProcessView (pid)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p q : Fin 16} {j n t l : Nat} {ip : Addr}

theorem forkChildReady (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 22)
    (app : Applied (traceWith e sig b) j t)
    (positive : 0 < (traceWith e sig b t).cpu.GPR[0].toInt)
    (run : field (traceWith e sig b t) q lm.procStateOff = 1)
    (result : (pid (traceWith e sig b) t q).toNat = (traceWith e sig b t).cpu.GPR[0].toNat)
    (lt : t < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ForkChildReady w e sig b p q ip j t l := by
  have ax : regRax (traceWith e sig b j).cpu = 22 := BitVec.eq_of_toNat_eq nr
  obtain ⟨r,_,first,visit⟩ := atResult call.covered (forkVisitPlan ent call ax)
    (fun _ _ hit => hit.outcome.status) (Nat.lt_trans app.order lt) (.inl user)
  have eq := unique first app
  subst r
  rcases visit with ⟨_,no | full | ex⟩ | ⟨k,f,path,h,x,c,src,lo,mem,kept,data,z,point,out⟩
  · rw [no.result.2.2] at positive
    exact absurd positive (by decide)
  · rw [full.result.2.2] at positive
    exact absurd positive (by decide)
  · obtain ⟨_,_,_,_,_,_,_,_,_,ret,mt⟩ := ex
    have failed : (traceWith e sig b t).cpu.GPR[0] = 0xfffffffffffffff5 :=
      (congrArg (·[0]) mt.regs).trans ret.ax
    rw [failed] at positive
    exact absurd positive (by decide)
  rcases out.symm with ⟨bad,_,post⟩ | ⟨ok,span,post⟩
  · obtain ⟨v,eq,res⟩ := post
    rcases res.returned.2.2 with ⟨good,_⟩ | ⟨_,value⟩
    · rw [eq] at good
      exact (bad good).elim
    have failed : (traceWith e sig b t).cpu.GPR[0] = Direct.UserImage.noMem :=
      (congrArg (·[0]) point.same.direct.regs).trans value
    rw [failed] at positive
    exact absurd positive (by decide)
  have same := forkSelectedSlot (x := x) ent path point span post run result
  subst c
  obtain ⟨cv,actual,_⟩ := path.traced rfl call.covered
  have hw := ent.here.boot.1
  have cov := (span.traced actual cv).1
  obtain ⟨m,y,tail,tm,bound,_,sel,dma,_,dd,live,_,stages⟩ :=
    forkResponse call.env src span mem kept data point (post.reply ok) rfl cov (Nat.le_of_lt lt) user
  obtain ⟨u,a,pre,enter,head⟩ := src.entry.1
  obtain ⟨r,d0,scan,prep⟩ := src.route
  have pn := forker_ne_zero enter.origin.roles (.inl enter.origin.runnable) (copyCapability src)
  have all := span.trans (tail.map fun _ _ _ _ _ hit => hit.chosen hw _)
  have entry := (forkService ent).backedVisit.forgetBacking
  have dormant := entry.prior.2.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
  obtain ⟨ready,_⟩ := forkSuccessReady ent.here ent.src ent.log call dormant
    ⟨u,a,r,d0,pre,enter,head,scan,prep⟩ src.entry.2 src.frame pn src.free src.selected src.data
    src.mx src.copy src.resources ok src.words all (by omega) sel dma dd live (stages post)
  have birth := forkBirth call src ok live (copyIssueReads ent call src)
  have back : (traceWith e sig b t).cpu.GPR[0] = (memLoad f.cpu.external 0x20d1f4 32).setWidth 64 :=
    (forkChildResult point post).2.2.2
  rw [← back] at ready
  refine ⟨m,y,tm,bound,ready,birth,?_,?_,?_,?_⟩
  · have frame := tail.fold (fun _ a => Frame RoleBytes (traceWith e sig b t).cpu.external
        a.cpu.external) (Frame.refl _) fun _ _ _ _ old _ hit => old.trans (hit.roleFrame hw)
    change field (traceWith e sig b t) q lm.procPidOff = field (traceWith e sig b m) q lm.procPidOff
    rw [ready.actual]
    exact (role_eq frame q (off := 692) (by decide) (by decide)).symm
  · intro i hi
    rw [call.start.origin.regs]
    exact birth.words i hi
  · exact (field_load y q (off := 688) (by decide)).trans (congrArg UInt32.toBitVec birth.runnable)
  exact tail.fold (fun _ a => Frame Registry.fileBytes (traceWith e sig b t).cpu.external
      a.cpu.external) (Frame.refl _) fun _ _ _ _ old _ hit => old.trans
    (SlotModel.Selected.traceFrame hit.1.1.1 hit.2.2.2.2.2.2.1
      fun _ h => Direct.Inputs.stable hw (Registry.PC.Journal.kept_input (.inr h)))

end Kernel.Proofs.Direct.ProcessFiles
