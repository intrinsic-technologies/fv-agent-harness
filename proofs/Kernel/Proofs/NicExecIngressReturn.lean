import Kernel.Proofs.AssemblySliceEnd
import Kernel.Proofs.IngressRunSliceInterval
import Kernel.Proofs.IngressRunMacPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable Assembly Assembly.Slice
open RunGuardCold (FirstStop adminPath)
open SlotModel.SysTransition (IssuedCall PidVisit PidFresh)
open SlotModel.Schedule (successor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y z a : PlatformState} {k j l m n : Nat} {i : Fin 16} {entry sp ip : Addr}
  {o r : StepObs} {up : Bool}

theorem returnedVisit (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) (code : Program (traceWith e sig b k))
    (req : Request w e sig b up k (traceWith e sig b k) m j)
    (out : ReturnedAt w e sig b up j (callerPC (traceWith e sig b k)) entry sp l
      (traceWith e sig b l)) :
    Completed w e e sig b b l := by
  obtain ⟨p,chosen,_,_⟩ := fromStartup hb (adminStartup hb (adminPath hb sig)).toPrefix first
  obtain ⟨enabled,_,_,_,_,init⟩ := launchOfFirst chosen.2
  have direct := (UserRun.firstDispatch chosen.1 p init.out
    (Assembly.firstDevice (up := enabled) init.device) code.b0 code.b1 code.b2 code.b3 code.b4
    req.load.before req.pauses req.call.issued).2
  obtain ⟨u,t,setup,save,restore,_,_,change,back,cpl,active,_⟩ :=
    out.result.traced req.call.issued.covered
  have kernel : ∀ d, j+1 ≤ d → d < l → (traceWith e sig b d).cpu.CPL = 0 := by
    obtain ⟨_,_,_,_,_,early,late,_⟩ := out
    have tr := ((early.trans late).traced (b₀ := b) rfl req.call.issued.covered).2.2
    exact fun d lo hi => (tr d lo hi).kernel
  have visit := back.queued.pid
  have parked := (visit.parked req.call.prior chosen.1.cpu init.mode).held back.pending.held
  unfold SlotModel.SysTransition.pidValue at parked
  rw [visit.firstPid] at parked
  obtain ⟨pc,fl,rsp,_⟩ := back.pending.words.user (traceWith e sig b j).cpu
    (ip := callerPC (traceWith e sig b k)) req.call.issued.call.regs
  obtain ⟨before,after⟩ := req.indices
  exact ⟨k,m,j,up,entry,sp,first,code,req,direct,by omega,kernel,out,first,before,after,
    req.load.number,⟨u,t,by omega,save,restore,visit.queued.answer.pc,change.atRestore.pc⟩,
    parked,req.call.issued.call.entered,req.call.number,kernel,cpl,active,back.rip,back.rsp,
    back.rax,pc,fl,rsp,back.saved⟩

end Kernel.Proofs.Direct.RunIngress
