import Harness.Proofs.ProcessTransportBioJournalSpec
import Harness.Proofs.ProcessTransportBioJournalCall
import Harness.Proofs.ProcessTransportCursorJournalNetwork

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start k n t used : Nat} {root u : Slot.CPU}
    {cfg : FilterConfig} {z y : Socket} {peer : Peer} {bs : Bytes}
    {env : Secure.Environment Slot.Mem}

private theorem journalReported (h : Report root u cfg y peer bs [] used)
    (same : SameOffer z y) (live : ¬ Dead root) : Completed env root u cfg z y bs [] := by
  refine ⟨h.out,h.writes,same,h.state.pending.online,h.state.socket,h.state.route,
    ⟨peer,h.state.link⟩,fun dead => (live dead).elim,?_,?_⟩
  · intro nonpos
    rcases h.result with ⟨_,code⟩ | ⟨_,_,⟨_,code⟩|⟨pos,full⟩⟩
    · exact .inl code
    · exact .inl code
    · omega
  rcases h.result with ⟨dead,error⟩ | ⟨_,tail,returned⟩
  · exact .inl ⟨dead,by rw [dword,error]; decide⟩
  · exact .inr (.inr ⟨tail,returned⟩)

private theorem journalStopped (h : Offered root bs)
    (state : Bio.Sending root cfg z peer (stackPtr root).toNat (gpr root 6) bs [] 0)
    (stop : Stopped root u) : Completed env root u cfg z z bs [] := by
  have room : Binary.floor ≤ (stackPtr root).toNat - 72 := by
    have := stackBound h.frame
    omega
  have same : SameTransport root u := .above stop.delta (Nat.le_trans (by decide) room)
  have writes := stop.writes h
  refine ⟨h.returned stop.ready stop.rip stop.sp stop.kept writes,
    writes.expand (by omega) (Nat.le_refl _),.refl _,state.pending.online,
    state.socket.preserve state.pending.reach.tracked.valid.1 same,
    state.route.preserve same,⟨peer,state.link.preserve same⟩,fun _ => ⟨stop.dead,rfl,same⟩,
    (fun _ => stop.status.symm),.inl ⟨stop.dead,?_⟩⟩
  rcases stop.status with e|e <;> rw [dword,e] <;> decide

theorem JournalLinked.sendBlock (link : JournalLinked start r k n t cfg z root)
    (p : Horizon r k t) (view : ViewAt r k t) (run : Simulates r k t)
    (online : z.phase = .online) (net : Recv.NetworkAt root cfg z peer)
    (h : Offered root bs) (target : JournalTarget (stackTop root)) (empty : z.q.pending = [])
    (push : JournalCallee start r k t cfg 0xceb 0xc9f)
    (poll : JournalCallee start r k t cfg 0x75d 0xcbb) :
    JournalCut r start t ∨ ∃ m v z', n < m ∧ JournalLinked start r k m t cfg z' v ∧
      NoSend r (k+n) (k+m) ∧ Completed (physicalEnv r k t) root v cfg (offer z bs) z' bs [] := by
  have st := h.start net.access net.sock net.peer net.route link.reach online empty
  have initial := link.model st.pending.reach
  obtain ⟨a,b,x,req⟩ := Bio.ask (n := 38) h.frame
  rcases initial.walkQuiet p run req.path (by rw [req.call.request.pos.ip]; decide) with
    done | ⟨i,le,here,q⟩
  · exact .inl done
  rcases here.clockQuiet p view (p.dispatches view) req.call with
    done | ⟨j,y,reading,lt,next,edge,resp,last⟩
  · exact .inl done
  have prior := q.join last
  by_cases dead : Dead root
  · obtain ⟨s,w,stop⟩ := req.dead h.frame net.access h.limit h.safe edge resp dead
    rcases next.walkQuiet p run w (by rw [stop.rip]; exact target) with
      done | ⟨m,ord,final,quiet⟩
    · exact .inl done
    · exact .inr ⟨m,s,_,by omega,final,prior.join quiet,journalStopped h st stop⟩
  obtain ⟨s,w,result⟩ := req.gate h.frame h.limit h.safe net.access edge resp
  have atEnd : JournalTarget s.RIP := by
    rcases result with late | d
    · rw [late.rip]; exact target
    · rw [d.point.rip]; decide
  rcases next.walkQuiet p run w atEnd with done | ⟨l,ord,after,quiet⟩
  · exact .inl done
  have path := prior.join quiet
  rcases result with late | d
  · have writes := late.writes h
    have state := h.preserve st late.delta
    have pending := state.pending.suffix
    rw [List.drop_zero] at pending
    exact .inr ⟨l,s,_,by omega,after,path,
      h.returned late.ready late.rip late.sp late.kept writes,
      writes.expand (by omega) (Nat.le_refl _),.refl _,state.pending.online,state.socket,
      state.route,⟨peer,state.link⟩,fun d => (dead d).elim,fun _ => .inr late.status,
      .inr (.inl ⟨rfl,pending,reading,late⟩)⟩
  have args := h.preserve st d.delta
  have below : (stackPtr s).toNat ≤ (stackPtr root).toNat := by have := d.dist; omega
  have len : (gpr s 6).toNat = bs.length := by rw [d.length,h.length]
  rcases args.journalThrough d.point below d.pointer len after p run push poll with
    done | ⟨m,v,z',peer',used,elapsed,resumed,gap,same,out⟩
  · exact .inl done
  obtain ⟨u,w,report⟩ := h.report d out
  rcases resumed.walkQuiet p run w (by rw [report.out.rip]; exact target) with
    done | ⟨e,duration,final,back⟩
  · exact .inl done
  · exact .inr ⟨e,u,z',by omega,final,(path.join gap).join back,journalReported report same dead⟩

theorem JournalSession.send (push : JournalPushOnline)
    (poll : ∀ {r : KernelRun} {k t : Nat} {cfg : FilterConfig},
      Horizon r k t → Simulates r k t → ViewAt r k t → Dispatches r k t →
        Poll.JournalOnlineCall r k t cfg) :
    JournalSendBlock := by
  intro start r k n t cfg z peer s bs session p view run h target empty
  rcases session.link.sendBlock p view run session.online session.network h target empty
      (JournalCallee.push push p run view)
      (JournalCallee.poll (poll p run view (p.dispatches view))) with
    done | ⟨m,v,y,lt,next,quiet,finish⟩
  · exact .inl done
  obtain ⟨q,remote⟩ := finish.remote
  exact .inr ⟨m,v,y,q,lt,⟨next,finish.online,finish.socket,remote,finish.route,
    session.network.access.keep finish.out.delta⟩,quiet,finish⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
