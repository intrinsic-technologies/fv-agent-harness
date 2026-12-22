import Harness.Proofs.ProcessCoreRead

set_option autoImplicit false
set_option maxHeartbeats 1300000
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

variable {P : Prop} {r : KernelRun} {k n off ret count turn idx : Nat} {ed : Edition}
  {s a caller origin root : CPU} {q : Ports} {x : BitVec 64} {data input : Bytes}

theorem Missing.takeResult (h : Missing r k n P s q) (run : Replay r k n ed P)
    (offer : Offer (Built.image ed) s caller a off ret .result x data) (old : Saved caller origin)
    (range : resultAddr.toNat ≤ x.toNat ∧ x.toNat + data.length ≤ headerEnd)
    (source : Incoming input q.result) (ahead : Inbox.ReadAhead input [] data)
    (fail : ∀ {w : CPU}, At (Built.image ed) w ret driveSP → Saved w origin → gpr w 0 = 2 →
      ∃ t, Exit (Built.image ed) w t 2)
    (dead : Compiled.incoming (pcAt ret) = 0 := by kernel_rfl) :
    ∃ w q', Resumed (Built.image ed) caller w ret 0 ∧ Resident w.external x data ∧
      Missing r k n P w q' := by
  obtain ⟨rs,w,unused,c,e,more⟩ := h.result run offer.route offer.inv offer.atCall.depth
    ⟨Nat.le_trans (by decide) range.1,Nat.le_trans range.2 (by decide)⟩ dead
  have low : x.toNat + data.length ≤ (driveSP - 16).toNat := Nat.le_trans range.2 (by decide)
  obtain ⟨d,raw,_,session,_,_⟩ := readSession offer.inv offer.atCall.depth rfl low source ahead e
  have agree := offer.inv.admits session
  have fin := agree.endState
  cases status : (Harness.transfer data (rs.map Signal.outcome)).status <;> rw [status] at fin
  · have bytes := agree.bytes
    have sent := agree.sent
    change d = _ at sent
    rw [List.nil_append,(Harness.transfer_prefix ..).2 status] at sent
    subst d
    exact ⟨w,_,offer.resume session fin.2 (fun _ => range),bytes,more⟩
  · have back := offer.resume session fin.2 (fun _ => range)
    obtain ⟨t,exit⟩ := fail back.point (back.scratch.saved old) back.rc
    exact (more.endAt run exit).elim
  · exact Bool.noConfusion (show true = false from fin.1)

theorem Missing.resultPipe (h : Missing r k n P s q) (run : Replay r k n ed P)
    (p : ReadStart (Built.image ed) root s count turn idx) (f : Program (Built.image ed) ed)
    (text : utfCode.found (Built.image ed)) (old : Saved root origin) (call : Harness.Call) :
    ∃ frame t q', (Harness.Record.call call frame).good ∧ Missing r k n P t q' ∧
      At (Built.image ed) t 0x2da driveSP ∧ Current root t count turn idx ∧
      ToRender t idx (.call call frame) := by
  obtain ⟨results,source⟩ := available_input h.1.result
  obtain ⟨bytes,ahead,five⟩ := Inbox.readAhead (input := results) List.nil_prefix 5
  obtain ⟨hdr,rfl⟩ := ReplyHead.ofBytes five
  obtain ⟨u,a,offer,cur⟩ := resultOffer p f hdr
  obtain ⟨v,q₁,ret_,head,reads⟩ := h.takeResult run offer (cur.memory.saved old)
    (by rw [hdr.length]; decide) source ahead (fun p => failResultHeader p f)
  obtain ⟨tail,input⟩ := available_input reads.1.result
  obtain ⟨data,src,len⟩ := Inbox.readAhead (input := tail) List.nil_prefix hdr.size
  have second := resultPayload ret_.point f (cur.resume ret_) old ret_.rc head (fun _ => len)
  by_cases ok : acceptsResult hdr
  · rw [ite_eq_left ok] at second
    obtain ⟨b,y,payload,post,size⟩ := second
    have small : data.length ≤ Harness.resultMax := len ▸ ok.2
    have range : resultAddr.toNat ≤ resultAddr.toNat ∧ resultAddr.toNat + data.length ≤ headerEnd :=
      ⟨Nat.le_refl _,Nat.le_trans (Nat.add_le_add_left small _) (by decide)⟩
    obtain ⟨w,q₂,back,raw,more⟩ := reads.takeResult run payload
      (post.memory.saved old) range input src (fun p => failResultBody p f)
    have next := finishResult back.point f text (post.resume back) old back.rc
      ((back.kept 15 (by decide)).trans size) ⟨small,fun _ => raw⟩ call hdr.tag
    cases good : Harness.text data with
    | true =>
      rw [good] at next
      obtain ⟨t,point,go,current,args⟩ := next
      exact ⟨⟨hdr.tag,data⟩,t,q₂,⟨(resultFrame ok len).2,good⟩,more.travel run go,
        point,current,args⟩
    | false =>
      rw [good] at next
      obtain ⟨_,exit⟩ := next
      exact (more.endAt run exit).elim
  · rw [ite_eq_right ok] at second
    obtain ⟨_,exit⟩ := second
    exact (reads.endAt run exit).elim

end JobChannel.HTTPS.Agent.ProcessCore
