import Harness.Proofs.ProcessTransportProgress
import Harness.Proofs.ProcessTransportLeave

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {cfg : FilterConfig}
    {i j n : Nat} {vs : List Word} {f : ByteArray}

theorem TxFrame.high (q : TxFrame s t i n vs f) : 0x100060128 ≤ (stackPtr s).toNat := by
  have := q.sp
  have := q.frame.bank.free.low
  have : 0x100060128 ≤ Binary.floor := by decide
  omega

variable [StackModel σ] [Separate σ]

theorem TxProgress.success (r : TxProgress s t cfg)
    (q : TxFrame s t 0x722 n (pcAt j :: vs) f)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    ∃ v, CertWalk t v ∧ SendResult s v j vs cfg true := by
  obtain ⟨a,b,sa,pb,wb,kb,db,tx⟩ := txCounted q.here (q.access.counter (by decide))
    (q.access.counter (by decide)) (q.room.access 48 8 (by decide) (by decide) (by decide)).2
  obtain ⟨u,pu,ku,val⟩ := txSuccess pb
  have diff : Binary.Change t u txCounter.toNat (byteCounter.toNat+8) :=
    ((sa.change.expand (Nat.le_refl _) (by decide)).then
      (db.expand (by decide) (Nat.le_refl _))).then (.still pu.mem)
  have sp : stackPtr u = stackPtr t := (ku 4 (by decide)).trans (kb 4 (by decide))
  obtain ⟨v,pv,wv,kept,top,ans,mem⟩ := q.leave pu.toAt sp diff (by decide) limit safe
  have d := diff.then (.still mem)
  have stable := SendStable.low d (by decide) (by decide)
  refine ⟨v,.cons sa.cert (wb.join (pu.walk.join wv)),
    r.toSendStable.join stable,pv,top,kept,r.writes.join (.region d q.high (by decide)),
    q.access.keep d,r.route.keep d (by decide),ans.trans val,?_,?_⟩
  · exact (loadBefore d Global.state 32 (by decide) (by decide)).trans r.state
  · change memLoad v.external txCounter 64 = memLoad s.external txCounter 64 + 1
    rw [mem,pu.mem,tx]
    exact congrArg (fun x : Word => x + 1) r.tx

private theorem toFailure (p : At t i) (access : GlobalAccess t)
    (site : i = 0x709 ∨ i = 0x751) :
    ∃ a, At a 0x422 ∧ CertWalk t a ∧ stackPtr a = stackPtr t ∧
      Binary.Change t a denialCounter.toNat (denialCounter.toNat+8) := by
  rcases site with rfl | rfl
  · obtain ⟨a,pa,wa,ka,_,da,_⟩ := selectFailure p (access.counter (by decide))
    exact ⟨a,pa,wa,ka 4 (by decide),da⟩
  · obtain ⟨a,pa,_,ka⟩ := sendDeadline p
    exact ⟨a,pa.toAt,pa.walk,ka 4 (by decide),.still pa.mem⟩

theorem TxProgress.failure (r : TxProgress s t cfg)
    (q : TxFrame s t i n (pcAt j :: vs) f) (site : i = 0x709 ∨ i = 0x751)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    ∃ v, CertWalk t v ∧ SendResult s v j vs cfg false := by
  obtain ⟨a,pa,wa,spa,da⟩ := toFailure q.here q.access site
  have ga := q.access.keep da
  obtain ⟨b,c,u,sb,sc,pu,ku,val,dead,_⟩ := setFailure pa (ga.write (by decide)) (ga.write (by decide))
  have diff : Binary.Change t u errorWord.toNat (denialCounter.toNat+8) :=
    (((da.expand (by decide) (Nat.le_refl _)).then
      (sb.change.expand (Nat.le_refl _) (by decide))).then
      (sc.change.expand (by decide) (by decide))).then (.still pu.mem)
  have sp : stackPtr u = stackPtr t := (ku 4 (by decide)).trans spa
  obtain ⟨v,pv,wv,kept,top,ans,mem⟩ := q.leave pu.toAt sp diff (by decide) limit safe
  have dc := (sc.change.then (.still pu.mem)).then (.still mem)
  have same := ((SendStable.low da (by decide) (by decide)).join
    (.low sb.change (by decide) (by decide))).join (.low dc (by decide) (by decide))
  have writes : SendWrites t v (stackPtr s).toNat 152 :=
    ((SendWrites.region da q.high (by decide)).join
      (.region sb.change q.high (by decide))).join (.region dc q.high (by decide))
  have route := ((r.route.keep da (by decide)).afterError sb.change (by decide)).keep dc (by decide)
  refine ⟨v,wa.join (.cons sb.cert (.cons sc.cert (pu.walk.join wv))),
    r.toSendStable.join same,pv,top,kept,r.writes.join writes,
    q.access.keep (diff.then (.still mem)),route,ans.trans val,?_,?_⟩
  · rw [mem]; exact dead
  · change memLoad v.external txCounter 64 = memLoad s.external txCounter 64
    rw [Http.Cpu.loadAbove dc txCounter 64 (by decide) (by decide),
      Http.Cpu.loadAbove sb.change txCounter 64 (by decide) (by decide),
      loadBefore da txCounter 64 (by decide) (by decide)]
    exact r.tx

end JobChannel.HTTPS.Agent.ServiceElf.Transport
