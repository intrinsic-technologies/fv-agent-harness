import Harness.Proofs.ProcessTransportAppHandshakeStages
import Harness.Proofs.ProcessTransportAppHandshakeFlags

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Secure Secure.Setup
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.SpecBridge.ServiceSecurity (cStringAt_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {f : Flow} {n : Nat} {z : Socket} {s : Slot.CPU}

theorem Flow.negotiated (h : f.live n z s) (ready : f.ready z s) (p : Setup.State s 0x15d0) :
    Stage f n z s 0x15f4 [.negotiated] := by
  obtain ⟨a,u,call⟩ := negotiatedCall p
  rcases f.invoke h ready call with cut | ⟨m,y,v,lt,g,r,record,resume⟩
  · exact .inl cut
  obtain ⟨q,d⟩ := call.resume r
  rcases Flow.test g q (negotiatedTest q) with cut | ⟨l,b,le,live,state,e,regs,mem⟩
  · exact .inl cut
  by_cases zero : gpr v 0 = 0
  · rw [zero] at state
    exact .inr (.inl ⟨l,y,b,Nat.le_trans (Nat.le_of_lt lt) le,live,state,d.join e⟩)
  rw [beq_eq_false_iff_ne.mpr zero] at state
  obtain ⟨name,source,bound⟩ := r.result.2.2.1 rfl zero
  have src := (cStringAt_iff ..).mp source
  have data : ToolsArgs.CStringAt b (gpr b 0) name := by
    rw [regs]
    exact ⟨⟨fun i hi => (src.src.read i hi).of_external_eq mem,
      by rw [mem]; exact src.src.data⟩,src.clean⟩
  rcases f.compare live state data (by rw [regs]; exact bound) with
    cut | ⟨k,c,lk,checked,can,pc,dc,eq⟩
  · exact .inl cut
  rcases Flow.test checked pc (compareTest pc) with cut | ⟨i,w,ki,last,pw,dw,_,endMem⟩
  · exact .inl cut
  have mi := Nat.le_trans (Nat.le_trans le lk) ki
  have saved := ((d.join e).join dc).join dw
  by_cases ok : dword c 0 = 0
  · rw [ok] at pw
    have bytes := source.src
    rw [eq.mp ok] at bytes
    have observed := record ⟨zero,bytes⟩
    have start : f.ready y b := f.keep (resume ⟨zero,bytes⟩) (by intro x _; rw [mem])
    exact .inr (.inr ⟨i,y,w,Nat.le_trans (Nat.le_of_lt lt) mi,last,
      f.keep (can start) (by intro x _; rw [endMem]),pw,saved,
      f.append (Nat.le_of_lt lt) mi observed (f.empty mi)⟩)
  rw [beq_eq_false_iff_ne.mpr ok] at pw
  exact .inr (.inl ⟨i,y,w,Nat.le_trans (Nat.le_of_lt lt) mi,last,pw,saved⟩)

theorem Flow.confirm (h : f.live n z s) (ready : f.ready z s) (p : Setup.State s 0x1577) :
    Stage f n z s 0x15f4 [.handshake,.verify,.peer,.negotiated] := by
  have first := (Flow.handshake h ready p).thenDo (fun g can q => Flow.deadline g can q)
  have second := first.thenDo (fun g can q => Flow.verify g can q)
  have third := second.thenDo (fun g can q => Flow.peer g can q)
  exact third.thenDo (fun g can q => Flow.negotiated g can q)

theorem Flow.finish {r : KernelRun} {k : Nat}
    (h : f.live n z s) (ready : f.ready z s) (p : Setup.State s 0x1570) :
    f.cut ∨ ∃ m y v ok, n ≤ m ∧ f.live m y v ∧ Completed r k n m s v ok ∧
      (ok = true → f.seen n m [.handshake,.verify,.peer,.negotiated]) ∧
      (ok = true → f.ready y v) := by
  obtain ⟨b,pb,path,edge,put,same,sp,delta,yes,verified,started⟩ := AppHandshake.markConnected p
  have before : Continuing s b := ⟨sp,delta,verified,started⟩
  rcases f.move h path (by rw [p.rip]; decide) same (.connect p edge put before) with cut | ⟨l,le,live⟩
  · exact .inl cut
  rcases Flow.confirm live (f.keep ready same) pb with cut | ⟨m,y,v,lm,last,q,d⟩ | ⟨m,y,v,lm,next,can,q,d,record⟩
  · exact .inl cut
  · have total := before.join d.cont
    have flag := (d.flags.byte (.inr (.inl rfl))).trans yes
    exact .inr ⟨m,y,v,false,Nat.le_trans le lm,last,
      ⟨q.toPoint,total.sp,total.delta,q.bx,total.same,total.started,fun _ => flag,fun _ => flag⟩,
      fun bad => by contradiction,fun bad => by contradiction⟩
  obtain ⟨w,pw,tail,⟨a,step,setByte,rest⟩,stable,spw,change,answer,ok,connected,keep⟩ :=
    AppHandshake.approve q
  rcases f.move next tail (by rw [q.rip]; decide) stable (.approve q step setByte rest spw answer)
      with cut | ⟨i,mi,endAt⟩
  · exact .inl cut
  have total := before.join d.cont
  have flag := connected.trans ((d.flags.byte (.inr (.inl rfl))).trans yes)
  have all := f.append le lm (f.empty le) record
  refine .inr ⟨i,y,w,true,Nat.le_trans (Nat.le_trans le lm) mi,endAt,⟨pw,spw.trans total.sp,
    total.delta.join (total.sp ▸ change),answer,ok,keep.trans total.started,fun _ => flag,
    fun _ => flag⟩,?_,fun _ => f.keep can stable⟩
  intro _
  exact f.append (Nat.le_trans le lm) mi all (f.empty mi)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
