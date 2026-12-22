import Harness.Proofs.HighMainProtectedSpec
import Harness.Proofs.HighMainClock
import Harness.Proofs.HighMainPost
import Harness.Proofs.HighMainBootProtectedSpec
import Harness.Proofs.HighMainFrameProtectedSpec
import Harness.Proofs.HighMainCallsProtectedSpec
import Harness.Proofs.HighAdmitProtectedSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86Proofs Http.Cpu
open Launch.Machine (srcEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem protectedRequestClock (frame : ProtectedFrame) (clock : ProtectedClock) :
    ProtectedRequestClock := by
  intro root s key loop xs body here data status
  obtain ⟨w,hw,ww,pw⟩ := frame.saveTurns here
    (body.ctx.localPerm (n := 72) (len := 8) (by decide)).2
    (by have := body.ctx.base.high; have := body.ctx.address (d := 72) (by decide); omega)
  have cw := body.ctx.store (d := 72) hw ww (by decide)
  obtain ⟨x,atCall,wx,px⟩ := frame.saveBegan hw
    (cw.localPerm (n := 64) (len := 8) (by decide)).2
    (by have := cw.base.high; have := cw.address (d := 64) (by decide); omega)
  obtain ⟨same,req⟩ := savedRequest body data status hw ww atCall wx
  have stack := req.ctx.base.saved atCall (n := 6) (by decide)
  obtain ⟨y,a,call,run,resume⟩ := clock (i := 0x4a90) (j := 0x4a95)
    (.inr ⟨rfl,rfl⟩) stack req.ctx.base.high
  refine ⟨x,y,a,(pw.join px).join run,call,req.ctx.base.high,?_⟩
  intro env b v edge answer
  obtain ⟨u,back,ret⟩ := resume (env := env) edge answer
  have tick : Code.ClockTick env x u 0x4a95 v :=
    ⟨⟨a,b,back.path,call.request.pos,answer⟩,savedAt back.frame,back.answer,back.sp,back.delta⟩
  have high := req.ctx.stack
  have stable : Stable x u := .above back.delta (by omega)
  obtain ⟨t,tested,more,checked,pc⟩ := testedRequest (req.afterClock tick back.saved) tick.here
  rw [back.answer] at pc
  exact ⟨t,ret.join tested,(same.trans stable).trans more,checked,pc⟩

theorem protectedRequestPost (calls : ProtectedCalls) (admission : ProtectedAdmitWalk) :
    ProtectedRequestPost := by
  intro root s key loop xs supply req pc valid
  obtain ⟨a,enter,inv,ptr,len,keep⟩ := calls.checkCall (n := 0) (req.ctx.base.saved pc (by decide))
    (by have := req.ctx.base.high; omega)
  have call := checkInputs req inv ptr len keep
  obtain ⟨b,result,body⟩ := admission (call.site History.Machine.Admission.found)
    call.args call.invoked.frame.bank.top
  obtain ⟨t,back,kept,choice⟩ := chargeCheck req valid (call.returned result)
  have earlier := (enter.join body).join back
  have same := (checkStable (loop := loop) call result).trans kept
  split at choice
  · rename_i ok
    obtain ⟨u,⟨x,last,step,protectedBytes,mem⟩,invoke,acc,data,size,raw,out,regs⟩ :=
      calls.postCall (providerFrame choice) (by have := choice.ctx.base.high; omega)
    obtain ⟨more,posted⟩ := providerPosting choice supply invoke acc data size raw out regs
    refine ⟨u,same.trans more,?_⟩
    simp only [ite_eq_left ok]
    exact ⟨t,x,earlier.join last,same.trans (.ofMem mem),step,protectedBytes,posted⟩
  · rename_i bad
    refine ⟨t,same,?_⟩
    simp only [ite_eq_right bad]
    exact ⟨earlier,choice⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
