import Harness.Proofs.ProcessTransportAppReadRegularCall

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i n t : Nat} {cfg : FilterConfig} {z y : Socket} {peer : Peer}
    {root s d : Slot.CPU} {bs : Bytes}

abbrev Returned (r : KernelRun) (k n : Nat) (cfg : FilterConfig) (z : Socket)
    (root : Slot.CPU) (m : Nat) : Prop :=
  n < m ∧ ∃ y q v bs, Boundary r m v ∧ Reach cfg y ∧ y.phase = .online ∧
    Recv.NetworkAt v cfg y q ∧ y.prior = z.prior ∧ Result root v bs ∧ NoReset r k n m ∧
    PostHistory r k m

theorem Replay.finish (w : Replay r k t) (h : Visit r k i t cfg y peer s)
    (le : n ≤ i) (prior : y.prior = z.prior) (exit : Exit root s bs)
    (history : NoReset r k n i) (post : PostHistory r k i) :
    Throughout r k i t (Returned r k n cfg z root) := by
  obtain ⟨v,_,same,res,_,path⟩ := exit.finish
  apply (AppSend.lowPath w.run h.lo h.hi h.here (by rw [exit.point.rip]; decide)
    (by rw [exit.point.rip]; decide) path).bind
  rintro m l hi _ ⟨last,tail⟩
  have moved : i ≠ m := by
    intro eq
    subst m
    have bad := h.here.agree.regs.rip.trans last.agree.regs.rip.symm
    rw [exit.point.rip,res.rip] at bad
    exact (by decide : pcAt 0x1812 ≠ pcAt 0x2368) bad
  have done := h.keep w.run l hi last same
  exact .inr ⟨m,Nat.le_refl _,hi,.empty,by omega,y,peer,v,bs,last,done.reach,
    done.online,done.network,prior,res,history.join le (.low tail),post.low l tail⟩

theorem Replay.returned (w : Replay r k t) (h : Visit r k i t cfg y peer d)
    (le : n ≤ i) (prior : y.prior = z.prior) (req : Request root s 0x17c7)
    (res : Resumed s d (bank root)) (history : NoReset r k n i) (post : PostHistory r k i) :
    Throughout r k i t (Returned r k n cfg z root) := by
  rcases req.count res with ⟨u,path,exit,_⟩ | ⟨e,raw,path,good⟩
  · apply ServiceTrace.Through.bind (w.walk h (.ofPath path)
      (by rw [res.point.rip]; decide) (unchanged path.mem))
    rintro l il _ _ ⟨stop,failed⟩
    exact w.finish stop (Nat.le_trans le il) prior exit (history.join le (.low failed))
      (post.low il failed)
  apply ServiceTrace.Through.bind (w.walk h (.ofPath path)
    (by rw [res.point.rip]; decide) (unchanged path.mem))
  rintro l il _ _ ⟨next,counted⟩
  obtain ⟨x,push,edge⟩ := secondClock good.point
  apply ServiceTrace.Through.bind (w.timer next good.point push edge)
  rintro o lo _ _ ⟨f,after,pf,timer,timed⟩
  obtain ⟨u,mask,_,exit,_⟩ := good.masked pf timer
  apply ServiceTrace.Through.bind (w.walk after (.ofPath mask)
    (by rw [pf.rip]; decide) (unchanged mask.mem))
  rintro a oa _ _ ⟨stop,maskSteps⟩
  have tail := (counted.join timed).join maskSteps
  have ia := Nat.le_trans il (Nat.le_trans lo oa)
  exact w.finish stop (Nat.le_trans le ia) prior exit
    (history.join le (.low tail)) (post.low ia tail)

theorem regularWalk (clock : RegularClock) (calls : TlsTraceOnline) : RegularWalk := by
  intro r k n t cfg z peer root run kn nt here reach on net key point arg len space low high setup post
  change Throughout r k n t (Returned r k n cfg z root)
  have w : Replay r k t := ⟨run,key,clock,calls⟩
  have h : Visit r k n t cfg z peer root := ⟨kn,nt,here,reach,on,net⟩
  obtain ⟨s,first,same,state⟩ := start point arg len space
  apply ServiceTrace.Through.bind (w.walk h first (by rw [point.rip]; decide) same)
  rintro i ni _ _ ⟨live,prologue⟩
  rcases state with denied | verified
  · exact w.finish live ni rfl denied (.low prologue) (post.low ni prologue)
  obtain ⟨x,push,edge⟩ := firstClock verified.point
  apply ServiceTrace.Through.bind (w.timer live verified.point push edge)
  rintro j ij _ _ ⟨b,after,pb,timer,timed⟩
  obtain ⟨c,test,keep,check⟩ := verified.checked pb timer
  apply ServiceTrace.Through.bind (w.walk after test (by rw [pb.rip]; decide) keep)
  rintro l jl _ _ ⟨before,checked⟩
  have nl := Nat.le_trans ni (Nat.le_trans ij jl)
  have prefixPath := (prologue.join timed).join checked
  have history : NoReset r k n l := .low prefixPath
  have current := post.low nl prefixPath
  rcases check with late | req
  · exact w.finish before nl rfl late history current
  have installed := setup.advance nl history
  apply ServiceTrace.Through.bind (w.invoke before req low high installed current)
  rintro m lm _ _ ⟨y,q,d,next,prior,back,invoked,resumed⟩
  exact w.returned next (Nat.le_trans nl lm) prior req back (history.join nl invoked) resumed

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
