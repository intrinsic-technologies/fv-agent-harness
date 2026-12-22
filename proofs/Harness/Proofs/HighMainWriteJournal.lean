import Harness.Proofs.HighMainWrite
import Harness.Proofs.HighMainWriteObserved
import Harness.Proofs.HighMainRejectJournalSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

namespace Write

variable {r : KernelRun} {k n t : Nat} {s u root : Slot.CPU}
  {p : Code.Port} {batch xs : Bytes} {key : Option Bytes} {loop : Main.Loop}

private theorem ordinary (inputs : Inputs) (run : Run r k t)
    (bound : k+n ≤ t) (src : Boundary r (k+n) s)
    (walk : CertWalk s u) (target : JournalTarget u.RIP) :
    Receipt r k n (t-k) [] ∨
      ∃ i, n ≤ i ∧ k+i ≤ t ∧ Boundary r (k+i) u ∧ Receipt r k n i [] := by
  rcases inputs.walk run bound src walk target with
    ⟨quiet,calls⟩ | ⟨i,le,hi,site,quiet,calls,_,_⟩
  · exact .inl (Receipt.cut inputs.writes run src bound quiet calls)
  exact .inr ⟨i,le,hi,site,Receipt.path inputs.writes run src le hi quiet calls⟩

private theorem normal (inputs : Inputs) (cleanup : JournalCleanup)
    (run : Run r k t) (bound : k+n ≤ t) (src : Boundary r (k+n) s)
    (buf : WriteBuffer root s key loop batch)
    (port : p = .replyHead ∨ p = .replyData)
    (here : At s p.top) (ready : p.ready s)
    (lt : p.used s < (p.limit s).toNat) (area : Slot.Area (p.base s) (p.limit s).toNat)
    (size : xs.length + p.used s = (p.limit s).toNat)
    (data : Resident s.external (bump (p.base s) (p.used s)) xs) :
    (JournalQuiet r (k+n) t ∧ ∃ out, Pipes.sent r k (t-k) .reply = Pipes.sent r k n .reply ++ out ∧
      out <+: xs ∧ (p = .replyHead → out ≠ [] → HeaderArrival r k n t)) ∨
    ∃ m u, n < m ∧ k+m ≤ t ∧ Boundary r (k+m) u ∧ WriteBuffer root u key loop batch ∧
      Stable s u ∧ At u p.done ∧ Receipt r k n m xs ∧
      (p = .replyHead → HeaderArrival r k n (k+m)) := by
  have wr : p.fd = 1 := by rcases port with rfl | rfl <;> rfl
  let I := fun u => WriteBuffer root u key loop batch ∧ Stable s u
  have keep : ∀ {v a b u chunk}, I v →
      Code.Port.Result (physicalEnv r k t) p v a b u chunk → I u := by
    intro v a b u chunk inv result
    obtain ⟨next,stable⟩ := inv.1.next port result
    exact ⟨next,inv.2.trans stable⟩
  rcases observe inputs run bound src wr here ready lt area size data I ⟨buf,fun _ _ => rfl⟩ keep with
    ⟨out,log,pre,mark⟩ | ⟨m,u,out,later,hi,back,⟨buffer,stable⟩,log,pre,exit,mark⟩
  · exact .inl ⟨log.untilCut (by omega),out,log.sent,pre,
      fun head ne => extendArrival (mark head ne) (by omega)⟩
  rcases exit with abort | ⟨done,rfl⟩
  · have stop : At u 0x4bd3 := by rcases port with rfl | rfl <;> exact abort
    obtain ⟨quiet,sent⟩ := cleanup run hi back
      (buffer.output.ctx.cleanup (n := 1) stop buffer.output.status)
    exact .inl ⟨joinQuiet log.quiet quiet,out,sent.trans log.sent,pre,
      fun head _ => extendArrival (mark head) hi⟩
  exact .inr ⟨m,u,later,hi,back,buffer,stable,done,log,mark⟩

end Write

theorem replyWriteJournal (inputs : Write.Inputs) (setup : WriteSetup)
    (cleanup : JournalCleanup) : ReplyWriteJournal := by
  intro r k n t root s loop batch run bound src output here ptr size lim data nonempty
  let hdr := (_root_.JobChannel.Harness.Frame.reply batch).header
  have buf : WriteBuffer root s (Main.bootKey r k) loop batch := ⟨output,ptr,size,data⟩
  obtain ⟨v,walk,stable,header,top,zero,bytes⟩ := setup.header buf here lim
  rcases Write.ordinary inputs run bound src walk (by rw [top.ip]; decide) with
    cut | ⟨i,le,hi,first,before⟩
  · exact .inl ⟨cut.untilCut (by omega),[],cut.sent,List.nil_prefix,fun ne => (ne rfl).elim⟩
  rcases Write.normal inputs cleanup run hi first header (p := .replyHead) (xs := hdr)
      (.inl rfl) top True.intro (by rw [zero]; change 0 < 5; decide) header.headerArea
      (by rw [zero]; rfl) (by rw [zero,bump_zero]; exact bytes) with
    ⟨quiet,out,sent,pre,mark⟩ | ⟨j,w,later,after,filled,ready,kept,atBody,log,mark⟩
  · exact .inl ⟨Write.joinQuiet before.quiet quiet,out,by rw [sent,before.unchanged],
      pre.trans (List.prefix_append hdr batch),fun ne => Write.beforeArrival (mark rfl ne) before le⟩
  have arrived := Write.beforeArrival (mark rfl) before le
  have wrote := before.emptyLeft log
  obtain ⟨x,path,body,start⟩ := setup.body ready atBody
  rcases Write.ordinary inputs run after filled path.walk (by rw [path.ip]; decide) with
    cut | ⟨l,step,limit,second,middle⟩
  · have done := wrote.emptyRight cut
    exact .inl ⟨done.untilCut (by omega),hdr,done.sent,List.prefix_append hdr batch,
      fun _ => Write.extendArrival arrived after⟩
  have prior := wrote.emptyRight middle
  have positive : Code.Port.replyData.used x < (Code.Port.replyData.limit x).toNat := by
    rw [start]
    change 0 < (dword x 9).toNat
    rw [body.size]
    exact List.length_pos_iff.mpr nonempty
  have resident : Resident x.external
      (bump (Code.Port.replyData.base x) (Code.Port.replyData.used x)) batch := by
    rw [start,bump_zero]
    change Resident x.external (gpr x 8) batch
    rw [body.ptr]
    exact body.data
  rcases Write.normal inputs cleanup run limit second body (p := .replyData) (xs := batch)
      (.inr rfl) path.toAt body.output.cap positive (body.bodyArea lim)
      (by rw [start,Nat.add_zero]; exact body.size.symm) resident with
    ⟨quiet,out,sent,pre,_⟩ | ⟨m,u,last,endBound,back,final,same,done,bodyLog,_⟩
  · exact .inl ⟨Write.joinQuiet prior.quiet quiet,hdr ++ out,
      by rw [sent,prior.sent,List.append_assoc],Write.appendPrefix (bs := hdr) rfl pre,
      fun _ => Write.extendArrival arrived after⟩
  have result := prior.join bodyLog
  exact .inr ⟨m,u,by omega,endBound,back,
    ((stable.trans kept).trans (Stable.ofMem path.mem)).trans same,final.output,done,
    result.quiet,result.reads,result.sent,Write.extendArrival arrived (by omega)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
