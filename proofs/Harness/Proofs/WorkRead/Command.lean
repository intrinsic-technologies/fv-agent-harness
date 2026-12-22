import Harness.Proofs.WorkRead.Driver
import Harness.Proofs.WorkRead.Loop

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.WorkRead
open _root_.JobChannel.Harness
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees.ProcessView (Call)
open ProcessResults (Live Entry Request Resume Route SavedSlots)
open ToolsShared (CPU)

variable {r : KernelRun} {k n i j m pc : Nat} {f : Frame} {a : Tools.Action}
  {live : Live} {s t origin : CPU} {es : List ResultIO.Event} {e : ResultIO.Event}

private theorem deniedCode {u : Nat}
    (sign : false = true ↔ 0 ≤ (r.state u).cpu.GPR[0].toInt) :
    (r.state u).cpu.GPR[0].toInt < 0 := by
  have bad : ¬ 0 ≤ (r.state u).cpu.GPR[0].toInt :=
    fun good => (by decide : false ≠ true) (sign.mpr good)
  omega

theorem Driver.close {ok : Bool} (d : Driver r k n i f a live origin)
    (now : live es j s) (slots : SavedSlots origin s) (held : Held r k i f a es)
    (prior : Closing r k n i a (eventRows es) m ok)
    (path : Segment s t) (close : AtClose a t pc) :
    Invocation r k n i a := by
  rcases d.session.route now path.route with stop | ⟨l,_,cur⟩
  · exact prior.cut d.tool stop.1 stop.2
  rcases d.call (op := .close 2) cur close.request
      (fun here issue => d.service.closing issue close.nr close.fd (d.record held here).2)
      with stop | ⟨h,closed,_,_,ack,rest⟩
  · exact prior.cut d.tool stop.1 stop.2
  apply prior.closed (x := (h,1)) (closed := closed) d.tool ack.receipt
  rcases rest with pending | ⟨u,w,resume,later⟩
  · exact pending.1
  · have kept := (slots.trans path.saved).trans (close.slots resume)
    exact (d.finished later kept (closeReply d.errors close resume)).trans (rows_snoc es ⟨h,u⟩)

theorem Driver.read (d : Driver r k n i f a live origin)
    (fuel : Nat) (left : k+n ≤ j+fuel)
    (now : live es j s) (slots : SavedSlots origin s) (held : Held r k i f a es)
    (prior : Opened r k n i a (eventRows es) m)
    (path : Segment s t) (read : AtRead a t) :
    Invocation r k n i a := by
  induction fuel using Nat.strongRecOn generalizing j es m s t with
  | ind fuel ih =>
    have beforeRead : Closing r k n i a (eventRows es) m true := prior.done
    rcases d.session.route now path.route with stop | ⟨l,le,cur⟩
    · exact beforeRead.cut d.tool stop.1 stop.2
    rcases d.call (op := .read 2 8192) cur read.request
        (fun here issue => d.service.reading issue read.nr read.fd read.size (d.record held here).1)
        with stop | ⟨h,ok,lo,_,ack,rest⟩
    · exact beforeRead.cut d.tool stop.1 stop.2
    rcases rest with pending | ⟨u,w,resume,later⟩
    · cases ok with
      | false =>
        have afterRead : Closing r k n i a (eventRows es ++ [(h,1)]) m false :=
          prior.error (x := (h,1)) ack.receipt
        exact afterRead.cut d.tool pending.1 pending.2
      | true =>
        have more : Opened r k n i a (eventRows es ++ [(h,1)]) (m+1) :=
          prior.more (x := (h,1)) ack.receipt
        have afterRead : Closing r k n i a (eventRows es ++ [(h,1)]) (m+1) true := more.done
        exact afterRead.cut d.tool pending.1 pending.2
    obtain ⟨file,sign,_⟩ := ack.returned u resume.hi resume.next
    have kept := (slots.trans path.saved).trans (read.slots resume)
    have next := held.read (e := ⟨h,u⟩) file
    cases ok with
    | false =>
      have neg : (ResultIO.Event.mk h u).code r < 0 :=
        deniedCode sign
      obtain ⟨v,offset,go,close⟩ := failed read resume neg
      refine d.close (m := m) (ok := false) later kept next ?_ go close
      rw [rows_snoc]
      exact prior.error (x := (h,1)) ack.receipt
    | true =>
      have more : Opened r k n i a (eventRows (es ++ [⟨h,u⟩])) (m+1) := by
        rw [rows_snoc]
        exact prior.more (x := (h,1)) ack.receipt
      rcases WorkRead.read read resume file (sign.mp rfl) with
        ⟨v,go,again⟩ | ⟨v,offset,go,close⟩
      · have after : h < u := resume.next.order
        have hi : u ≤ k+n := resume.hi
        exact ih (k+n-u) (by omega) (j := u) (by omega) later kept next more go again
      · exact d.close later kept next more.done go close

theorem Driver.start (d : Driver r k n i f a live s) (now : live [] j s) (entry : Entry s f a) :
    Invocation r k n i a := by
  obtain ⟨t,path,openSite⟩ := WorkRead.start d.trap entry d.tool
  rcases d.session.route now path.route with stop | ⟨l,_,cur⟩
  · exact beforeOpen stop.1 stop.2 a
  rcases d.call (op := .openFile 2 (Workspace.work a.first) {} 0) cur openSite.request
      (fun _ issue => d.service.opening issue openSite.nr openSite.path openSite.flags
        openSite.mode openSite.ctx.first) with stop | ⟨h,ok,_,issue,ack,rest⟩
  · exact beforeOpen stop.1 stop.2 a
  rcases rest with pending | ⟨u,w,resume,later⟩
  · cases ok with
    | false => exact denied (x := (h,1)) d.tool ack.receipt pending.1
    | true =>
      have pre : Opened r k n i a [(h,1)] 0 := opened ack.receipt
      have afterOpen : Closing r k n i a [(h,1)] 0 true := pre.done
      exact afterOpen.cut d.tool pending.1 pending.2
  have kept := path.saved.trans (openSite.slots resume)
  obtain ⟨file,sign,two⟩ := ack.returned u resume.hi resume.next
  cases ok with
  | false =>
    have neg : (ResultIO.Event.mk h u).code r < 0 :=
      deniedCode sign
    exact denied (x := (h,1)) d.tool ack.receipt (d.finished later kept (deniedReply d.errors openSite resume neg))
  | true =>
    have fd := two _ rfl rfl
    obtain ⟨v,go,first⟩ := WorkRead.first openSite resume fd
    have held := Held.start (e := ⟨h,u⟩) issue.accepted file fd
    exact d.read (m := 0) (k+n) (by omega) later kept held (opened (x := (h,1)) ack.receipt) go first

theorem calls (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered (k+n))
    (visits : DirectVisits r k n) (svc : Service r k n) (trap : OpenTrap)
    (errors : ErrorReplies) :
    Calls r k n := by
  intro i f a seen prepared tool
  rcases visits i f a seen prepared (by rw [tool]; decide) with stop | ⟨live,j,s,session,now,entry⟩
  · exact beforeOpen stop.1 stop.2 a
  · exact Driver.start ⟨kernel,cov,session,tool,svc,trap,errors⟩ now entry

end JobChannel.HTTPS.Agent.WorkRead
