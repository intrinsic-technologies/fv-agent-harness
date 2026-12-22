import Harness.Proofs.HighMainLimits
import Harness.Proofs.HighMainStable
import Harness.Proofs.HighMainFrameSpec
import Harness.Proofs.HighMainCallsSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Code
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes}

theorem savedRequest {a t : Slot.CPU} (h : Body root s key loop xs.length)
    (data : Resident s.external (Port.requestData.base s) xs) (status : gpr s 13 = 1)
    (ha : At a 0x4a8c) (wa : PutBlock s a 0x4a8c (gpr s 5 + (-72#64)) (gpr s 10))
    (ht : At t 0x4a90) (wt : PutBlock a t 0x4a90 (gpr a 5 + (-64#64)) (gpr a 9)) :
    Stable s t ∧ Request root t key loop xs := by
  have ca := h.ctx.store (d := 72) ha wa (by decide)
  have ct := ca.store (d := 64) ht wt (by decide)
  have regs : gpr t = gpr s := wt.regs.trans wa.regs
  have lo := h.ctx.address (d := 72) (by decide)
  have hi := h.ctx.address (d := 64) (by decide)
  have mid : gpr a 5 = gpr s 5 := congrFun wa.regs 5
  have ch := wt.change
  rw [mid] at ch
  have bound := h.ctx.stack
  have changed : Binary.Change s t ((stackPtr s).toNat+8) ((stackPtr s).toNat+24) :=
    (wa.change.expand (by omega) (by omega)).then (ch.expand (by omega) (by omega))
  have freed := asDelta changed ht.mapped
  refine ⟨.above changed (by omega),ct,
    ⟨h.bound,?_,?_,?_,?_⟩,by rw [regs,h.query],?_,h.range,?_,?_,by rw [regs,status]⟩
  · have off := h.ctx.address (d := 52) (by decide)
    rw [budget,regs,freed.load _ _ (by omega) (by intro j ge lim; omega)]
    exact h.credit
  · rw [began,wt.regs,readBack wt (by decide) (by decide),wa.regs,h.time]
  · have eq := loadBefore ch (gpr s 5 + (-72#64)) 64 (by omega) (by omega)
    rw [turns,regs,eq,readBack wa (by decide) (by decide)]; exact h.turn
  · have off := h.ctx.address (d := 41) (by decide)
    rw [flag,regs,freed.load _ _ (by omega) (by intro j ge lim; omega)]
    exact h.unavailable
  · rw [dword,regs]; exact h.len
  · change Resident s.external (gpr s 15) xs at data
    rw [h.query] at data
    have len := h.range.2
    exact changed.resident data (by change 0x100de7db0 + _ ≤ _; omega) (by omega)
  · rw [dword,regs]; exact h.cap

theorem testedRequest (h : Request root s key loop xs) (here : At s 0x4a95) :
    ∃ t, ProtectedWalk s t ∧ Stable s t ∧ Request root t key loop xs ∧
    At t (if Main.checkTime key.isSome loop.began (gpr s 0).toNat then 0x4ab5 else 0x4bf6) := by
  obtain ⟨a,pa,_,ka⟩ := elapsedPath here
    (h.ctx.localPerm (n := 64) (len := 8) (by decide)).1
    (h.ctx.localPerm (n := 41) (len := 1) (by decide)).1 h.locals.unavailable
  have ra := h.path pa.forget ka (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h.locals.time,h.locals.unavailable] at pa
  simp only [Code.allowed]
  split at pa
  · rename_i good
    rw [ite_eq_left good]
    obtain ⟨t,pt,gt,_⟩ := (ProtectedPath.start pa.toAt).plain (op := op4aa8 pa.toAt.wide) 0x4ab5
      (pinned4aa8 pa.toAt.wide) pa.toAt.ip rfl rfl
    have kt : Keep a t [0] := by intro i _; rw [gt]
    exact ⟨t,pa.safe.join pt.safe,.ofMem (pt.mem.trans pa.mem),
      ra.path pt.forget kt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      pt.toAt⟩
  · rename_i fail
    rw [ite_eq_right fail]
    exact ⟨a,pa.safe,.ofMem pa.mem,ra,pa.toAt⟩

theorem requestClock (frame : Frame) (calls : Calls) : RequestClock := by
  intro root s key loop xs body here data status
  obtain ⟨w,hw,ww,pw⟩ := frame.saveTurns here
    (body.ctx.localPerm (n := 72) (len := 8) (by decide)).2
    (body.ctx.storeLow (d := 72) (by decide))
  have cw := body.ctx.store (d := 72) hw ww (by decide)
  obtain ⟨x,atCall,wx,px⟩ := frame.saveBegan hw
    (cw.localPerm (n := 64) (len := 8) (by decide)).2 (cw.storeLow (d := 64) (by decide))
  obtain ⟨same,req⟩ := savedRequest body data status hw ww atCall wx
  have stack := req.ctx.base.saved atCall (n := 6) (by decide)
  obtain ⟨y,a,call⟩ := calls.requestClockCall stack
  refine ⟨x,y,a,pw.join px,call,?_⟩
  intro env b v edge answer
  obtain ⟨u,back⟩ := call.resume (env := env) stack edge answer
  have tick : Code.ClockTick env x u 0x4a95 v :=
    ⟨⟨a,b,back.path,call.request.pos,answer⟩,savedAt back.frame,back.answer,back.sp,back.delta⟩
  have high := req.ctx.stack
  have stable : Stable x u := .above back.delta (by omega)
  obtain ⟨t,tested,more,checked,pc⟩ := testedRequest (req.afterClock tick back.saved) tick.here
  rw [back.answer] at pc
  exact ⟨t,back.cert.join tested.walk,(same.trans stable).trans more,checked,pc⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
