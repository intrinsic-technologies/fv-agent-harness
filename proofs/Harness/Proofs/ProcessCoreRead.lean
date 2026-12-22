import Harness.Proofs.ProcessCorePorts

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Gate JobChannel.CoreTransfer JobChannel.Controller.Writing
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller.Parsing
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open scoped JobChannel.Controller.Slot2
open Core (CPU)

variable {P : Prop} {r : KernelRun} {k n off ret turn : Nat} {ed : Edition}
  {s a caller origin : CPU} {q : Ports} {x : BitVec 64} {data d net : Bytes}
  {keys : List Bytes} {cfg : Harness.Config}

theorem available_input {c : Harness.Traffic.Channel} {all : Bytes}
    (supply : Core.Supply c all) : ∃ tail, Incoming tail c := by
  obtain ⟨tail,⟨buf,vacant,state⟩,_⟩ := supply
  refine ⟨tail,?_⟩
  rw [state]
  refine ⟨Harness.Isolation.initial_safe,vacant.bounded,?_⟩
  change c.received ++ buf.queue.data ++ tail = c.received ++ tail
  have empty : buf.queue.data = [] := by
    apply List.eq_nil_of_length_eq_zero
    simpa [Harness.Ring.queue,Harness.Ring.peek] using vacant.used
  rw [empty,List.append_nil]

theorem Missing.takeReply (h : Missing r k n P s q) (run : Replay r k n ed P)
    (path : CheckedTravel s a) (inv : Invocation (Built.image ed) caller a off ret [] .reply x data)
    (sp : stackPtr caller = driveSP) (old : Known caller keys)
    (range : replyAddr.toNat ≤ x.toNat ∧ x.toNat + data.length ≤ headerEnd)
    (source : Incoming net q.reply) (ahead : Inbox.ReadAhead net [] data)
    (fail : ∀ rs z, Controller.Session a .reply x a [] data rs z →
      (Harness.transfer data (rs.map Signal.outcome)).status = .failed →
      CoreTransfer.Returned a z.state 2 → ∃ t, Exit (Built.image ed) z.state t 2)
    (dead : Compiled.incoming (pcAt ret) = 0 := by kernel_rfl) :
    ∃ rs z q', Controller.Session a .reply x a [] data rs z ∧
      (Harness.transfer data (rs.map Signal.outcome)).status = .complete ∧
      Known z.state keys ∧ Missing r k n P z.state q' := by
  obtain ⟨rs,w,unused,c,e,more⟩ := h.reply run path inv sp
    ⟨Nat.le_trans (by decide) range.1,Nat.le_trans range.2 (by decide)⟩ dead
  have low : x.toNat + data.length ≤ (driveSP - 16).toNat := Nat.le_trans range.2 (by decide)
  obtain ⟨_,_,_,session,_,_⟩ := readSession inv sp rfl low source ahead e
  have fin := (inv.admits session).endState
  cases status : (Harness.transfer data (rs.map Signal.outcome)).status <;> rw [status] at fin
  · exact ⟨rs,_,_,session,status,replyKeys inv sp range session old,more⟩
  · obtain ⟨_,exit⟩ := fail rs _ session status fin.2
    exact (more.endAt run exit).elim
  · exact Bool.noConfusion (show true = false from fin.1)

theorem Missing.receiveReply (h : Missing r k n P s q) (run : Replay r k n ed P)
    (p : Awaiting (Built.image ed) ed cfg origin s keys turn d)
    (f : Text (Built.image ed) ed) (drv : Driver (Built.image ed) ed) :
    ∃ data t q', ParserEntry (Built.image ed) s t d data ∧ Known t keys ∧
      Missing r k n P t q' := by
  obtain ⟨input,source⟩ := available_input h.1.reply
  obtain ⟨bytes,ahead,five⟩ := Inbox.readAhead (input := input) List.nil_prefix 5
  obtain ⟨head,rfl⟩ := ReplyHead.ofBytes five
  obtain ⟨u,a,hd⟩ := readHeader f p.listening.point head.bytes head.length
  have inv := hd.invocation
  have path := (CheckedTravel.path hd.setup.encoded).join
    (CheckedTravel.step inv.start.rip inv.call.checked)
  have old := (Scratch.still hd.setup.mem).known p.context.known
  obtain ⟨_,m,q₁,session,ok,known,reads⟩ := h.takeReply run path inv
    (hd.same.trans p.listening.sp) old (by rw [head.length]; decide) source ahead (by
      intro rs z e err _
      obtain ⟨_,cursor,reading,rc,_⟩ := p.listening.failed drv.input hd e err
      exact p.reject drv cursor reading rc (.inr rfl))
  obtain ⟨b,pb,read,code,len,table⟩ := p.listening.checked drv.input hd session ok
  by_cases valid : head.accept
  · rw [ite_eq_left valid] at pb read
    obtain ⟨tail,next⟩ := available_input reads.1.reply
    obtain ⟨data,src,size⟩ := Inbox.readAhead (input := tail) List.nil_prefix head.size
    have fits : JobChannel.fits replyMax data.length := by rw [size]; exact valid.2
    obtain ⟨v,y,body⟩ := pull drv.input f p.listening read len valid size
    have path' := ((CheckedTravel.path pb.encoded).join (.path body.setup.encoded)).join
      (CheckedTravel.step body.call.start.rip body.call.call.checked)
    have ids := (Scratch.still (body.setup.mem.trans pb.mem)).known known
    have range : replyAddr.toNat ≤ replyAddr.toNat ∧ replyAddr.toNat + data.length ≤ headerEnd :=
      ⟨Nat.le_refl _,Nat.le_trans (Nat.add_le_add_left fits.2 _) (by decide)⟩
    obtain ⟨_,z,q₂,e,done_,kept,more⟩ := reads.takeReply run path' body.call
      (body.sp.trans read.sp) ids range next src (by
        intro rs z e _ ret
        obtain ⟨_,cursor,reading,rc,_,_⟩ :=
          body.restore drv.input p.listening read table e fits.2 ret (.inr rfl)
        exact p.reject drv cursor reading rc (.inr rfl))
    have agree := body.call.admits e
    have fin := agree.endState
    rw [done_] at fin
    obtain ⟨v',pv,reading,rc,count,loc⟩ :=
      body.restore drv.input p.listening read table e fits.2 fin.2 (.inl rfl)
    have resident := agree.bytes
    rw [agree.sent,List.nil_append,(Harness.transfer_prefix ..).2 done_] at resident
    obtain ⟨t,entryPath,change,entry⟩ := enterParser drv.input p.listening reading rc count loc fits
      (by rw [pv.mem]; exact resident)
    have same := (Scratch.still pv.mem).join (.stack change)
    exact ⟨data,t,q₂,entry,same.known kept,more.travel run (.path (pv.encoded.join entryPath))⟩
  · rw [ite_eq_right valid] at pb read
    obtain ⟨_,exit⟩ := p.reject drv pb read code (by split <;> simp)
    exact (reads.endAt run exit).elim

end JobChannel.HTTPS.Agent.ProcessCore
